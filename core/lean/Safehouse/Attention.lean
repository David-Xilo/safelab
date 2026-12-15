module

public import Safehouse.Contract
public import Safehouse.Ocsf

/-!
The attention read: one page of things a module asks the user to look at, the request that
reads it, and the bounds on both (`contract/README.md`, "Bounded reads"). A field a reader
branches on is an `inductive`; a key this library does not know lands in `extra` and goes
back on the wire unchanged.
-/

@[expose] public section

namespace Safehouse.Attention

open Lean (Json FromJson ToJson toJson fromJson?)
open Safehouse.Ocsf (Severity)
open Safehouse.Redact (Redacted Redactor)

/-- An item's state, OCSF Detection Finding's numbers; `Input.moves` is how it changes. -/
inductive ItemStatus where
  | new | inProgress | suppressed | resolved
  deriving Repr, DecidableEq

def ItemStatus.id : ItemStatus → Nat
  | .new => 1 | .inProgress => 2 | .suppressed => 3 | .resolved => 4

def ItemStatus.ofId? : Nat → Option ItemStatus
  | 1 => some .new | 2 => some .inProgress | 3 => some .suppressed | 4 => some .resolved
  | _ => none

theorem ItemStatus.ofId_id (s : ItemStatus) : ofId? s.id = some s := by cases s <;> rfl

/-- Accepted or resolved: the two states `closedItemDays` counts from. -/
def ItemStatus.closed : ItemStatus → Bool
  | .suppressed | .resolved => true
  | .new | .inProgress => false

instance : ToJson ItemStatus := ⟨fun s => toJson s.id⟩
instance : FromJson ItemStatus where
  fromJson? j := do
    let n ← j.getNat?
    match ItemStatus.ofId? n with
    | some s => .ok s
    | none => .error "unknown status_id"

/-- A decision: a manifest command that moves an item, whichever module declares it. -/
inductive Verb where
  | accept | allow | fp | real | reopen | resolve | ack
  deriving Repr, DecidableEq

def Verb.name : Verb → String
  | .accept => "accept" | .allow => "allow" | .fp => "fp" | .real => "real"
  | .reopen => "reopen" | .resolve => "resolve" | .ack => "ack"

/-- A manifest command's name as a decision. `suppress`, `confirm` and `unallow` are the
contract's other words for `accept`, `real` and `reopen`; any other command moves no item. -/
def Verb.ofName? : String → Option Verb
  | "accept" | "suppress" => some .accept | "allow" => some .allow | "fp" => some .fp
  | "real" | "confirm" => some .real | "reopen" | "unallow" => some .reopen
  | "resolve" => some .resolve | "ack" => some .ack | _ => none

theorem Verb.ofName_name (v : Verb) : ofName? v.name = some v := by cases v <;> rfl

def ItemStatus.all : List ItemStatus := [.new, .inProgress, .suppressed, .resolved]

theorem ItemStatus.mem_all (s : ItemStatus) : s ∈ ItemStatus.all := by cases s <;> decide

/-- What moves an item: a decision, or an event about its fact. -/
inductive Input where
  | verb (v : Verb)
  /-- The fact behind the item is gone: a removed path, a departed member fact, 24 h quiet. -/
  | gone
  /-- A resolved fact is seen again. -/
  | seenAgain
  deriving Repr, DecidableEq

/-- The status a new item takes: the first event of a fact. -/
def ItemStatus.first : ItemStatus := .new

/-- The transition table: `moves i s t` holds when input `i` takes an item from `s` to `t`. A
transition the table does not list is refused. `real` goes to 1 where the module keeps the
finding for work and to 4 where it records it as done, so it has two targets. -/
def Input.moves : Input → ItemStatus → ItemStatus → Bool
  | .verb .ack, .new, .inProgress => true
  | .verb .accept, s, .suppressed | .verb .allow, s, .suppressed
  | .verb .fp, s, .suppressed => !s.closed
  | .verb .real, _, .new | .verb .real, _, .resolved => true
  | .verb .reopen, s, .new => s.closed
  | .verb .resolve, s, .resolved | .gone, s, .resolved => !s.closed
  | .seenAgain, .resolved, .new => true
  | _, _, _ => false

/-- Every status `i` may take an item in `s` to; empty when the table refuses `i` there. -/
def Input.targets (i : Input) (s : ItemStatus) : List ItemStatus :=
  ItemStatus.all.filter (i.moves s)

/-- The verbs that close an item. -/
def Verb.closes : Verb → Bool
  | .accept | .allow | .fp | .resolve => true
  | .real | .reopen | .ack => false

theorem Input.moves_in_status_set (i : Input) (s t : ItemStatus) (_ : i.moves s t = true) :
    t.id ∈ [1, 2, 3, 4] ∧ ItemStatus.ofId? t.id = some t := by
  cases t <;> decide

/-- A closing verb moves only an open item, and only to a closed status. -/
theorem Verb.closes_open_to_closed (v : Verb) (s t : ItemStatus) (h : v.closes = true)
    (hm : (Input.verb v).moves s t = true) : s.closed = false ∧ t.closed = true := by
  cases v <;> cases s <;> cases t <;> simp_all [Verb.closes, Input.moves, ItemStatus.closed]

/-- From a closed status, only `real`, `reopen` and a fact seen again give an open one. -/
theorem Input.closed_to_open (i : Input) (s t : ItemStatus) (hs : s.closed = true)
    (ht : t.closed = false) (hm : i.moves s t = true) :
    i = .verb .real ∨ i = .verb .reopen ∨ i = .seenAgain := by
  cases i with
  | verb v => cases v <;> cases s <;> cases t <;> simp_all [Input.moves, ItemStatus.closed]
  | gone => cases s <;> cases t <;> simp_all [Input.moves, ItemStatus.closed]
  | seenAgain => simp

theorem Verb.real_never_suppressed (s : ItemStatus) :
    (Input.verb .real).moves s .suppressed = false := by
  cases s <;> rfl

/-- `ack` moves only a new item. -/
theorem Verb.ack_only_new (s t : ItemStatus) (hm : (Input.verb .ack).moves s t = true) :
    s = .new ∧ t = .inProgress := by
  cases s <;> cases t <;> simp_all [Input.moves]

/-- The schema's cursor: printable ASCII without spaces, double quotes or backslashes, 1 to 200
characters, so a reader passes it back in a query or the environment unchanged. -/
def validCursor (cursor : String) : Bool :=
  let chars := cursor.toList
  !chars.isEmpty && chars.length ≤ 200 && chars.all fun c =>
    '!' ≤ c && c ≤ '~' && c != '"' && c != '\\'

def needCursor : Option String → Except String Unit
  | some c => if validCursor c then pure () else throw "cursor: not the contract's shape"
  | none => pure ()

def needTime (name : String) : Option String → Except String Unit
  | some t => if (Ocsf.millis? t).isSome then pure () else throw s!"{name}: not a contract time"
  | none => pure ()

/-- The tier a manifest declares for a command. -/
inductive Tier where
  | safe | confirm | typed | cli
  deriving Repr, DecidableEq

def Tier.all : List Tier := [.safe, .confirm, .typed, .cli]

theorem Tier.mem_all (x : Tier) : x ∈ Tier.all := by cases x <;> decide

def Tier.toWire : Tier → String
  | .safe => "safe" | .confirm => "confirm" | .typed => "typed" | .cli => "cli"

def Tier.ofWire? : String → Option Tier
  | "safe" => some .safe | "confirm" => some .confirm | "typed" => some .typed
  | "cli" => some .cli | _ => none

theorem Tier.ofWire_toWire (x : Tier) : ofWire? x.toWire = some x := by cases x <;> rfl

instance : ToJson Tier := ⟨fun x => toJson x.toWire⟩
instance : FromJson Tier := ⟨closedFromJson "tier" Tier.ofWire?⟩

/-- What an entity names. Closed: a reader branches on it to make a link. A `module` entity's
id is a module's repository name, the same word as an item's `module`. -/
inductive EntityKind where
  | process | event | session | kernelSession | finding | file | package | host | rule | module
  deriving Repr, DecidableEq

def EntityKind.all : List EntityKind :=
  [.process, .event, .session, .kernelSession, .finding, .file, .package, .host, .rule, .module]

theorem EntityKind.mem_all (x : EntityKind) : x ∈ EntityKind.all := by cases x <;> decide

def EntityKind.toWire : EntityKind → String
  | .process => "process" | .event => "event" | .session => "session"
  | .kernelSession => "kernel_session" | .finding => "finding" | .file => "file"
  | .package => "package" | .host => "host" | .rule => "rule" | .module => "module"

def EntityKind.ofWire? : String → Option EntityKind
  | "process" => some .process | "event" => some .event | "session" => some .session
  | "kernel_session" => some .kernelSession | "finding" => some .finding | "file" => some .file
  | "package" => some .package | "host" => some .host | "rule" => some .rule
  | "module" => some .module
  | _ => none

theorem EntityKind.ofWire_toWire (x : EntityKind) : ofWire? x.toWire = some x := by
  cases x <;> rfl

instance : ToJson EntityKind := ⟨fun x => toJson x.toWire⟩
instance : FromJson EntityKind := ⟨closedFromJson "entity kind" EntityKind.ofWire?⟩

/-- The command that answers an item. It names a manifest command and never carries what to
run: `argv` and `route` are refused, the one exception to "unknown keys are kept". -/
structure Action where
  command : String
  tier : Option Tier := none
  params : Option (List (String × String)) := none
  extra : Fields := []

def Action.codec : Codec Action where
  known := ["command", "tier", "params"]
  forbidden := ["argv", "route"]
  read f extra := do
    if (extra.lookup "argv").isSome || (extra.lookup "route").isSome then
      throw "an action never carries what to run"
    let params ← match f.lookup "params" with
      | some j => some <$> openMapFromJson j
      | none => pure none
    return { command := ← need f "command", tier := ← may f "tier", params, extra }
  write x := put "command" x.command ++ putMay "tier" x.tier
    ++ (match x.params with
        | some m => [("params", openMapToJson m)]
        | none => [])
  extra x := x.extra

instance : FromJson Action := ⟨Action.codec.decode⟩
instance : ToJson Action := ⟨Action.codec.encode⟩

/-- What an item concerns, for links in the console and for linking items. -/
structure Entity where
  kind : EntityKind
  id : String
  label : Option String := none
  extra : Fields := []

def Entity.codec : Codec Entity where
  known := ["kind", "id", "label"]
  read f extra := return {
    kind := ← need f "kind", id := ← need f "id", label := ← may f "label", extra }
  write x := put "kind" x.kind ++ put "id" x.id ++ putMay "label" x.label
  extra x := x.extra

instance : FromJson Entity := ⟨Entity.codec.decode⟩
instance : ToJson Entity := ⟨Entity.codec.encode⟩

/-- One thing a module asks the user to look at. `severity` is `none` when absent and
`some none` when written as null: both mean "review", unranked, and the document keeps
whichever it had. Parameterized by `T` so wire decoding uses `String` (`Item`) while outbound
items enforce `Redacted` on `title` and `next_step` (`RedactedItem`). -/
structure ItemOf (T : Type) where
  uid : String
  title : T
  module_ : String
  rule : Option String := none
  kind : Option String := none
  factKey : Option String := none
  severity : Option (Option Severity) := none
  status : Option ItemStatus := none
  labels : Option (Array String) := none
  action : Option Action := none
  firstSeen : Option String := none
  lastSeen : Option String := none
  closedAt : Option String := none
  count : Option Nat := none
  nextStep : Option T := none
  entities : Option (Array Entity) := none
  extra : Fields := []

/-- Wire-decoded attention item. -/
abbrev Item := ItemOf String

/-- Outbound attention item whose `title` and `nextStep` carry `Redacted` text. -/
abbrev RedactedItem := ItemOf Redacted

def ItemOf.known : List String :=
  ["uid", "title", "module", "rule", "kind", "fact_key", "severity_id", "status_id",
   "labels", "action", "first_seen", "last_seen", "closed_at", "count", "next_step", "entities"]

def ItemOf.mapText {α β : Type} (f : α → β) (x : ItemOf α) : ItemOf β :=
  { uid := x.uid, title := f x.title, module_ := x.module_, rule := x.rule, kind := x.kind,
    factKey := x.factKey, severity := x.severity, status := x.status, labels := x.labels,
    action := x.action, firstSeen := x.firstSeen, lastSeen := x.lastSeen,
    closedAt := x.closedAt, count := x.count, nextStep := x.nextStep.map f,
    entities := x.entities, extra := x.extra }

def ItemOf.write {T : Type} [ToJson T] (x : ItemOf T) : Fields :=
  put "uid" x.uid ++ put "title" x.title ++ put "module" x.module_
    ++ putMay "rule" x.rule ++ putMay "kind" x.kind ++ putMay "fact_key" x.factKey
    ++ putMay "severity_id" x.severity ++ putMay "status_id" x.status
    ++ putMay "labels" x.labels ++ putMay "action" x.action
    ++ putMay "first_seen" x.firstSeen ++ putMay "last_seen" x.lastSeen
    ++ putMay "closed_at" x.closedAt ++ putMay "count" x.count
    ++ putMay "next_step" x.nextStep ++ putMay "entities" x.entities

def ItemOf.encode {T : Type} [ToJson T] (x : ItemOf T) : Json :=
  let extras := x.extra.filter fun kv => !ItemOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def Item.redact (r : Redactor) (x : Item) : RedactedItem :=
  x.mapText (Redact.redact r)

def Item.codec : Codec Item where
  known := ItemOf.known
  read f extra := do
    let firstSeen ← may f "first_seen"
    let lastSeen ← may f "last_seen"
    let closedAt ← may f "closed_at"
    needTime "first_seen" firstSeen
    needTime "last_seen" lastSeen
    needTime "closed_at" closedAt
    return {
      uid := ← need f "uid", title := ← need f "title", module_ := ← need f "module",
      rule := ← may f "rule", kind := ← may f "kind", factKey := ← may f "fact_key",
      severity := ← may f "severity_id", status := ← may f "status_id",
      labels := ← may f "labels", action := ← may f "action",
      firstSeen, lastSeen, closedAt, count := ← may f "count",
      nextStep := ← may f "next_step", entities := ← may f "entities", extra }
  write := ItemOf.write
  extra x := x.extra

instance : FromJson Item := ⟨Item.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (ItemOf T) := ⟨ItemOf.encode⟩

theorem ItemOf.toJson_redacted_eq (x : RedactedItem) :
    toJson x = toJson (x.mapText Redacted.toString) := by
  simp only [toJson, ItemOf.encode, ItemOf.write, ItemOf.mapText, put]
  cases x.nextStep <;> simp [putMay, Redacted.toJson_eq]

/-- One page of items. `nextCursor` is `none` only on the last page. -/
structure PageOf (T : Type) where
  items : Array (ItemOf T)
  nextCursor : Option String
  coreTag : Option String := none
  extra : Fields := []

/-- Wire-decoded attention page. -/
abbrev Page := PageOf String

/-- Outbound attention page whose items carry `Redacted` `title` and `nextStep`. -/
abbrev RedactedPage := PageOf Redacted

def PageOf.known : List String := ["items", "next_cursor", "core_tag"]

def PageOf.mapText {α β : Type} (f : α → β) (p : PageOf α) : PageOf β :=
  { items := p.items.map (·.mapText f), nextCursor := p.nextCursor, coreTag := p.coreTag,
    extra := p.extra }

def PageOf.write {T : Type} [ToJson T] (x : PageOf T) : Fields :=
  [("items", Json.arr (x.items.map toJson))] ++ put "next_cursor" x.nextCursor
    ++ putMay "core_tag" x.coreTag

def PageOf.encode {T : Type} [ToJson T] (x : PageOf T) : Json :=
  let extras := x.extra.filter fun kv => !PageOf.known.contains kv.1
  Json.mkObj (extras ++ x.write)

def Page.redact (r : Redactor) (p : Page) : RedactedPage :=
  p.mapText (Redact.redact r)

def Page.codec : Codec Page where
  known := PageOf.known
  read f extra := do
    let nextCursor ← need f "next_cursor"
    needCursor nextCursor
    return { items := ← need f "items", nextCursor, coreTag := ← may f "core_tag", extra }
  write := PageOf.write
  extra x := x.extra

instance : FromJson Page := ⟨Page.codec.decode⟩
instance {T : Type} [ToJson T] : ToJson (PageOf T) := ⟨PageOf.encode⟩

theorem PageOf.toJson_redacted_eq (p : RedactedPage) :
    toJson p = toJson (p.mapText Redacted.toString) := by
  have hitems : p.items.map ItemOf.encode = (p.items.map (·.mapText Redacted.toString)).map ItemOf.encode := by
    rw [Array.map_map]
    apply Array.map_congr_left
    intro x _
    exact ItemOf.toJson_redacted_eq x
  simp only [toJson, PageOf.encode, PageOf.write, PageOf.mapText, hitems]

/-- What a reader asks of an attention read. A daemon takes it as query parameters; a read
command from `SAFEHOUSE_READ_CURSOR` and `SAFEHOUSE_READ_LIMIT`. -/
structure Request where
  cursor : Option String := none
  limit : Option Nat := none
  extra : Fields := []

def Request.codec : Codec Request where
  known := ["cursor", "limit"]
  read f extra := do
    let limit : Option Nat ← may f "limit"
    if let some n := limit then
      if n == 0 || n > attentionMaxLimit then
        throw s!"limit: want 1 to {attentionMaxLimit}"
    let cursor ← may f "cursor"
    needCursor cursor
    return { cursor, limit, extra }
  write x := putMay "cursor" x.cursor ++ putMay "limit" x.limit
  extra x := x.extra

instance : FromJson Request := ⟨Request.codec.decode⟩
instance : ToJson Request := ⟨Request.codec.encode⟩

/-- Refuses an encoded page over `pageMaxBytes`, which no schema can measure. `none` when it
fits. -/
def boundProblem (page : String) : Option String :=
  if pageMaxBytes < page.utf8ByteSize then
    some s!"attention page: {page.utf8ByteSize} bytes, over its bound of {pageMaxBytes}"
  else none

/-! ### The days a closed item stays -/

/-- `closedItemDays` in milliseconds. -/
def closedItemMillis : Nat := closedItemDays * 86400000

/-- The contract time the days count from: `closed_at`, else `last_seen`. -/
def ItemOf.closedSince {T : Type} (x : ItemOf T) : Option String :=
  x.closedAt.orElse fun _ => x.lastSeen

/-- Whether a closed item has left the page at `now`, in milliseconds since the epoch: its
status is 3 or 4 and more than `closedItemDays` have passed since `closedSince`. -/
def ItemOf.expired {T : Type} (x : ItemOf T) (now : Int) : Bool :=
  match x.status, x.closedSince.bind Ocsf.millis? with
  | some s, some since => s.closed && decide ((closedItemMillis : Int) < now - since)
  | _, _ => false

abbrev Item.closedSince (x : Item) : Option String := ItemOf.closedSince x
abbrev Item.expired (x : Item) (now : Int) : Bool := ItemOf.expired x now

/-- Only a closed item ever leaves. -/
theorem expired_only_if_closed {T : Type} (x : ItemOf T) (now : Int) (h : x.expired now = true) :
    ∃ s, x.status = some s ∧ s.closed = true := by
  unfold ItemOf.expired at h
  cases hs : x.status with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    cases ht : x.closedSince.bind Ocsf.millis? with
    | none => simp [hs, ht] at h
    | some t =>
      simp only [hs, ht, Bool.and_eq_true] at h
      exact h.1

/-- An item with no time stays: an item is never dropped on a guess. -/
theorem undated_stays {T : Type} (x : ItemOf T) (now : Int) (h : x.closedSince = none) :
    x.expired now = false := by
  unfold ItemOf.expired
  simp only [h, Option.bind_none]
  cases x.status <;> rfl

/-! ### Cutting a page

`cut` is the page a writer serves from the items its order puts next: as many as fit in the
budget, at most `limit`. A writer's cursor names where `rest` starts. -/

def cutAux {α : Type} (size : α → Nat) (budget limit : Nat) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    if limit = 0 ∨ budget < size x then ([], x :: xs)
    else
      let r := cutAux size (budget - size x) (limit - 1) xs
      (x :: r.1, r.2)

/-- The page and the rest. `size` is what one item costs on the page. `limit` is clamped to at
least 1 so a walk never stalls on `limit = 0`. -/
def cut {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) : List α × List α :=
  cutAux size budget (max 1 limit) items

private theorem cutAux_bound {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    ((cutAux size budget limit items).1.map size).sum ≤ budget := by
  induction items generalizing budget limit with
  | nil => simp [cutAux]
  | cons x xs ih =>
    unfold cutAux
    split
    · simp
    · rename_i h
      have := ih (budget - size x) (limit - 1)
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **A page never exceeds its bound.** -/
theorem Page.bound {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    ((cut size budget limit items).1.map size).sum ≤ budget :=
  cutAux_bound size budget (max 1 limit) items

private theorem cutAux_limit {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    (cutAux size budget limit items).1.length ≤ limit := by
  induction items generalizing budget limit with
  | nil => simp [cutAux]
  | cons x xs ih =>
    unfold cutAux
    split
    · simp
    · rename_i h
      have := ih (budget - size x) (limit - 1)
      simp only [List.length_cons]
      omega

/-- A page holds at most `max 1 limit` items. -/
theorem cut_limit {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    (cut size budget limit items).1.length ≤ max 1 limit :=
  cutAux_limit size budget (max 1 limit) items

private theorem cutAux_append {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    (cutAux size budget limit items).1 ++ (cutAux size budget limit items).2 = items := by
  induction items generalizing budget limit with
  | nil => simp [cutAux]
  | cons x xs ih =>
    unfold cutAux
    split
    · simp
    · simp [ih]

/-- The page and the rest are the items, in order: `cut` loses and repeats nothing. -/
theorem cut_append {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) :
    (cut size budget limit items).1 ++ (cut size budget limit items).2 = items :=
  cutAux_append size budget (max 1 limit) items

/-- An item that fits is on the page: the walk moves on, even if `limit = 0`. -/
theorem cut_moves {α : Type} (size : α → Nat) (budget limit : Nat) (x : α) (xs : List α)
    (_hLimit : 0 < limit := by omega) (hFits : size x ≤ budget) :
    (cut size budget limit (x :: xs)).1 ≠ [] := by
  unfold cut cutAux
  have h1 : ¬budget < size x := by omega
  simp [h1]

def walkFuelAux {α : Type} (size : α → Nat) (budget limit : Nat)
    (acc : List (List α)) : Nat → List α → List (List α)
  | 0, _ => acc.reverse
  | fuel + 1, items =>
    let r := cut size budget limit items
    match r.2 with
    | [] => (r.1 :: acc).reverse
    | _ :: tail =>
      if r.1.isEmpty then walkFuelAux size budget limit acc fuel tail
      else walkFuelAux size budget limit (r.1 :: acc) fuel r.2

/-- The pages of a whole walk, cutting the rest until none is left. Tail-recursive and
computes `cut` once per page. -/
def walkFuel {α : Type} (size : α → Nat) (budget limit : Nat) (fuel : Nat) (items : List α) :
    List (List α) :=
  walkFuelAux size budget limit [] fuel items

def walk {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α) : List (List α) :=
  walkFuel size budget limit items.length items

private theorem walkFuelAux_flatten {α : Type} (size : α → Nat) (budget limit : Nat)
    (hLimit : 0 < limit) (acc : List (List α)) (fuel : Nat) (items : List α)
    (hFuel : items.length ≤ fuel) (hFits : ∀ x ∈ items, size x ≤ budget) :
    (walkFuelAux size budget limit acc fuel items).flatten = acc.reverse.flatten ++ items := by
  induction fuel generalizing acc items with
  | zero =>
    have : items = [] := List.length_eq_zero_iff.mp (by omega)
    simp [walkFuelAux, this]
  | succ fuel ih =>
    have hAppend := cut_append size budget limit items
    unfold walkFuelAux
    dsimp only
    cases hRest : (cut size budget limit items).2 with
    | nil =>
      rw [hRest] at hAppend
      simp only [List.append_nil] at hAppend
      simp [List.reverse_cons, List.flatten_append, hAppend]
    | cons y ys =>
      have hPage : (cut size budget limit items).1 ≠ [] := by
        cases items with
        | nil => simp [cut, cutAux] at hRest
        | cons x xs => exact cut_moves size budget limit x xs hLimit (hFits x (by simp))
      have hNotEmpty : (cut size budget limit items).1.isEmpty = false := by
        cases h : (cut size budget limit items).1 with
        | nil => exact absurd h hPage
        | cons _ _ => rfl
      have hLen : (y :: ys).length ≤ fuel := by
        have hSum : (cut size budget limit items).1.length + (y :: ys).length = items.length := by
          rw [← List.length_append, ← hRest, hAppend]
        have : 0 < (cut size budget limit items).1.length := List.length_pos_iff.mpr hPage
        omega
      have hIn : ∀ x ∈ y :: ys, size x ≤ budget := fun x hx =>
        hFits x (by rw [← hAppend, hRest]; exact List.mem_append_right _ hx)
      simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
      rw [ih ((cut size budget limit items).1 :: acc) (y :: ys) hLen hIn]
      rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_assoc]
      rw [← hRest, hAppend]

/-- A whole walk is the items, in order, when each fits on a page. -/
theorem walk_flatten {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α)
    (hLimit : 0 < limit) (hFits : ∀ x ∈ items, size x ≤ budget) :
    (walk size budget limit items).flatten = items := by
  simpa [walk, walkFuel] using walkFuelAux_flatten size budget limit hLimit [] _ items (Nat.le_refl _) hFits

/-- **A walk by cursor never repeats an item.** -/
theorem walk_never_repeats {α : Type} (size : α → Nat) (budget limit : Nat) (items : List α)
    (hLimit : 0 < limit) (hFits : ∀ x ∈ items, size x ≤ budget) (hItems : items.Nodup) :
    (walk size budget limit items).flatten.Nodup := by
  rw [walk_flatten size budget limit items hLimit hFits]
  exact hItems

/-- The cursor of a page: the key of its last item, which the writer's order resumes after;
`none` only when nothing is left. If `r.1` is empty while `r.2` still has items (an oversized
head item was not filtered out), returns the key of that head item so the caller never emits a
premature `null` cursor that would mark remaining items gone. -/
def nextCursor {α : Type} (key : α → String) (r : List α × List α) : Option String :=
  match r.2 with
  | [] => none
  | y :: _ => some (match r.1.getLast? with | some last => key last | none => key y)

/-- Like `nextCursor`, but returns an explicit error instead of a skip cursor if `r.1` is empty
while `r.2` is non-empty (an oversized item prevented progress). -/
def nextCursor? {α : Type} (key : α → String) (r : List α × List α) : Except String (Option String) :=
  match r.2 with
  | [] => .ok none
  | _ :: _ =>
    match r.1.getLast? with
    | some last => .ok (some (key last))
    | none => .error "attention page: remaining item exceeds page budget"

/-- **`next_cursor` is null if and only if nothing is left**, unconditionally. -/
theorem nextCursor_none_iff_end {α : Type} (key : α → String) (r : List α × List α) :
    nextCursor key r = none ↔ r.2 = [] := by
  unfold nextCursor
  cases r.2 <;> simp

/-- **`next_cursor` is null only at the end**. -/
theorem cursor_none_iff_end {α : Type} (key : α → String) (size : α → Nat) (budget limit : Nat)
    (items : List α) (_hLimit : 0 < limit) (_hFits : ∀ x ∈ items, size x ≤ budget) :
    nextCursor key (cut size budget limit items) = none ↔ (cut size budget limit items).2 = [] :=
  nextCursor_none_iff_end key (cut size budget limit items)

/-- What an item costs on a page: its compact JSON and a comma. -/
def itemBytes {T : Type} [ToJson T] (x : ItemOf T) : Nat := (toJson x).compress.utf8ByteSize + 1

/-- Bytes a page holds around its items: `items` and `next_cursor` with a cursor of 200
characters, and `core_tag`. -/
def pageReserve : Nat := 512

/-- What the items of one page may cost. -/
def itemBudget : Nat := pageMaxBytes - pageReserve

theorem itemBudget_pos : 0 < itemBudget := by decide

/-- Whether an item fits on a page at all. A writer leaves out one that does not and counts
it, since a walk could not pass it. -/
def ItemOf.fits {T : Type} [ToJson T] (x : ItemOf T) : Bool := decide (itemBytes x ≤ itemBudget)

abbrev Item.fits (x : Item) : Bool := ItemOf.fits x

/-- The next page of a writer's items, and the rest. -/
def cutItems {T : Type} [ToJson T] (limit : Nat) (items : List (ItemOf T)) :
    List (ItemOf T) × List (ItemOf T) :=
  cut itemBytes itemBudget limit items

end Safehouse.Attention
