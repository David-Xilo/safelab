/-!
SQLite through the hub's one shim, `c/sqlite.c` (plan D24, D25). A statement and a connection
are external objects only the shim can make: `rows` finalizes its statement in
`finally`, the store's owner closes it, and the finalizer frees whatever is left.
-/

namespace Hub.Sqlite

private opaque DbHandle : NonemptyType
private opaque StmtHandle : NonemptyType

def Db : Type := DbHandle.type
def Stmt : Type := StmtHandle.type

instance : Nonempty Db := DbHandle.property
instance : Nonempty Stmt := StmtHandle.property

inductive Param where
  | null
  | int (v : Int64)
  | text (v : String)

@[extern "hub_db_open"] private opaque dbOpen (path : @& String) (write : Bool) : IO Db
@[extern "hub_db_close"] private opaque dbClose (db : @& Db) : IO Unit
@[extern "hub_db_exec"] private opaque dbExec (db : @& Db) (sql : @& String) : IO Unit
@[extern "hub_db_changes"] private opaque dbChanges (db : @& Db) : IO Int64
@[extern "hub_db_prepare"] private opaque dbPrepare (db : @& Db) (sql : @& String) : IO Stmt
@[extern "hub_st_finalize"] private opaque stFinalize (st : @& Stmt) : IO Unit
@[extern "hub_st_bind_text"]
private opaque stBindText (st : @& Stmt) (i : UInt32) (v : @& String) : IO Unit
@[extern "hub_st_bind_int"]
private opaque stBindInt (st : @& Stmt) (i : UInt32) (v : Int64) : IO Unit
@[extern "hub_st_bind_null"] private opaque stBindNull (st : @& Stmt) (i : UInt32) : IO Unit
@[extern "hub_st_step"] private opaque stStep (st : @& Stmt) : IO Bool
@[extern "hub_st_null"] private opaque stNull (st : @& Stmt) (i : UInt32) : IO Bool
@[extern "hub_st_int"] private opaque stInt (st : @& Stmt) (i : UInt32) : IO Int64
@[extern "hub_st_bytes"] private opaque stBytes (st : @& Stmt) (i : UInt32) : IO ByteArray

/-- Read-only unless `write`, which also creates the file. A path that holds U+0000 is refused. -/
def Db.open (path : String) (write : Bool := false) : IO Db := dbOpen path write

def Db.close (db : Db) : IO Unit := dbClose db

/-- SQL that holds U+0000 is refused, never cut there. -/
def Db.exec (db : Db) (sql : String) : IO Unit := dbExec db sql

def Stmt.int (st : Stmt) (i : UInt32) : IO Int := do
  if ← stNull st i then throw (.userError s!"column {i} is NULL")
  return (← stInt st i).toInt

def Stmt.int? (st : Stmt) (i : UInt32) : IO (Option Int) := do
  if ← stNull st i then return none
  return some (← stInt st i).toInt

def Stmt.text? (st : Stmt) (i : UInt32) : IO (Option String) := do
  if ← stNull st i then return none
  match String.fromUTF8? (← stBytes st i) with
  | some text => return some text
  | none => throw (.userError s!"column {i} is not UTF-8")

def Stmt.text (st : Stmt) (i : UInt32) : IO String := do
  match ← st.text? i with
  | some text => return text
  | none => throw (.userError s!"column {i} is NULL")

def Param.ofInt (n : Int) : Param := .int (Int64.ofInt n)

def Param.ofNat (n : Nat) : Param := .ofInt n

def Param.text? : Option String → Param
  | some t => .text t
  | none => .null

def Param.int? : Option Int → Param
  | some n => .ofInt n
  | none => .null

private def bindParams (st : Stmt) (params : Array Param) : IO Unit := do
  for h : i in [:params.size] do
    let at' := (i + 1).toUInt32
    match params[i] with
    | .null => stBindNull st at'
    | .int v => stBindInt st at' v
    | .text v => stBindText st at' v

/-- Every row of `sql` with `params` bound to `?1`, `?2`, ... -/
def rows {α} (db : Db) (sql : String) (params : Array Param) (read : Stmt → IO α) :
    IO (Array α) := do
  let st ← dbPrepare db sql
  try
    bindParams st params
    let mut out := #[]
    while ← stStep st do
      out := out.push (← read st)
    return out
  finally
    stFinalize st

/-- The first row of `sql`, if any. -/
def row? {α} (db : Db) (sql : String) (params : Array Param) (read : Stmt → IO α) :
    IO (Option α) := do
  let st ← dbPrepare db sql
  try
    bindParams st params
    if ← stStep st then
      return some (← read st)
    return none
  finally
    stFinalize st

/-- A statement run for what it writes. -/
def execute (db : Db) (sql : String) (params : Array Param := #[]) : IO Unit :=
  discard <| rows db sql params fun _ => pure ()

/-- The rows the last write changed. -/
def changes (db : Db) : IO Int := do
  return (← dbChanges db).toInt

/-- `k` in one transaction, rolled back if it throws. `immediate` takes the write lock first: a
pass reads, then writes, and another process may write at the same time. -/
def Db.transaction {α} (db : Db) (k : IO α) (immediate : Bool := false) : IO α := do
  db.exec (if immediate then "BEGIN IMMEDIATE" else "BEGIN")
  try
    let out ← k
    db.exec "COMMIT"
    return out
  catch e =>
    try db.exec "ROLLBACK" catch _ => pure ()
    throw e

end Hub.Sqlite
