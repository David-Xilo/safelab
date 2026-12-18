module

public import Safehouse.Contract
public import Safehouse.Hash

/-!
`process_uid`: one name-based UUID for one run of one process, matching Rust's `id::process_uid`.
-/

@[expose] public section

namespace Safehouse.Id

/-- The name a process's uid is made from: a pid is reused, a boot id and a start time are
not, together. -/
def name (bootId : String) (pid : UInt32) (startTicks : UInt64) : String :=
  s!"{bootId}:{pid.toNat}:{startTicks.toNat}"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Two lowercase hex digits per byte, with a dash after bytes 4, 6, 8 and 10. -/
def format (bytes : List UInt8) : String :=
  let digits (i : Nat) (b : UInt8) : List Char :=
    let dash := if i == 4 || i == 6 || i == 8 || i == 10 then ['-'] else []
    dash ++ [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]
  String.ofList (bytes.zipIdx.flatMap fun (b, i) => digits i b)

/-- The first 16 bytes of a digest, as version 5 of the RFC variant. -/
def stamp (digest : List UInt8) : List UInt8 :=
  (digest.take 16).zipIdx.map fun (b, i) =>
    if i == 6 then (b &&& 0x0f) ||| 0x50
    else if i == 8 then (b &&& 0x3f) ||| 0x80
    else b

/-- The first case of `contract/ids/process-uid.json`, from the SHA-1 digest on: the path
but for the shim. -/
theorem format_stamp_case :
    format (stamp [144, 156, 71, 217, 34, 235, 141, 224, 162, 163, 0, 174, 76, 240, 48, 176,
      229, 254, 219, 160]) = "909c47d9-22eb-5de0-a2a3-00ae4cf030b0" := by decide

/-- The bytes of a UUID's text (lower or upper hex); a character that is no hex digit counts as 0. -/
def parse (uuid : String) : List UInt8 :=
  let nibble (c : Char) : Nat :=
    if c.isDigit then c.toNat - 48
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
    else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
    else 0
  let rec pairs : List Char → List UInt8
    | a :: b :: rest => (nibble a * 16 + nibble b).toUInt8 :: pairs rest
    | _ => []
  pairs (uuid.toList.filter (· != '-'))

theorem parse_upper_eq_lower :
    parse "909C47D9-22EB-5DE0-A2A3-00AE4CF030B0" = parse "909c47d9-22eb-5de0-a2a3-00ae4cf030b0" := by
  decide

/-- The stable identity of a process, a version 5 UUID over `processUidNamespace`. -/
def processUid (bootId : String) (pid : UInt32) (startTicks : UInt64) : String :=
  let ns := ByteArray.mk (parse processUidNamespace).toArray
  let digest := Hash.sha1 (ns ++ (name bootId pid startTicks).toUTF8)
  format (stamp digest.toList)

end Safehouse.Id
