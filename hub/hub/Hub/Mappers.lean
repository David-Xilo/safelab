import Hub.Modules

/-!
Each module's reads to members. What a member keeps is ids, times, severity and
a kind code; a title is read to pick the kind and goes no further.
-/

namespace Hub.Mappers

open Hub.Time

structure Dropped where
  key : UInt64
  uid : Option String

structure Read where
  members : Array Member := #[]
  dropped : Array Dropped := #[]
  complete : Bool := false
  next : Option String := none

private def dropped (item : Json) (uidAt : String) : Dropped :=
  { key := hash item.render, uid := item.text? uidAt }

private def ruleKey (key : Option String) : Option String :=
  key.bind fun k =>
    if k.utf8ByteSize ≤ 200 && k.toUTF8.toList.all (fun b => 32 ≤ b && b ≤ 126) then some k else none

private def attentionRated (item : Json) (status : Int) : Option Rated :=
  let rule := ruleKey (item.text? "/rule")
  let label :=
    match item.field "labels" with
    | .arr xs => xs.findSome? fun (v : Json) => v.asStr?.bind labelOf
    | _ => none
  let label := label.orElse fun _ =>
    if status == Ocsf.statusSuppressed then some Ocsf.labelBenign else none
  if rule.isSome || label.isSome then some { rule, label } else none

private def attentionItem (module : String) (item : Json) : Option Member := do
  if (← item.text? "/module") != module then none
  let time (key : String) : Option (Option String) :=
    match item.field key with
    | .null => some none
    | v => (utc v).map some
  let listed := ((item.field "entities").asArr?).getD #[]
  let entities ← listed.mapM fun e => do
    return ({ kind := ← e.text? "/kind", id := ← e.text? "/id" } : Entity)
  -- The mark is the hub's: a module's own entity of its kind is dropped (root row 67).
  let entities := Replay.without entities
  let first ← time "first_seen"
  let last ← time "last_seen"
  let entities := entities ++ (Replay.attention? module entities (item.field "labels") first last).toArray
  let status := (item.int? "/status_id").getD Ocsf.statusNew
  return {
    module
    uid := ← item.text? "/uid"
    severity := item.int? "/severity_id"
    status
    firstSeen := first
    lastSeen := last
    count := item.int? "/count"
    entities
    kind := Module.titleKind module ((item.text? "/title").getD "")
    rated := attentionRated item status }

def attention (module : String) (page : Json) : Except String Read := do
  let some items := (page.field "items").asArr?
    | throw "an attention page without items"
  let next := (page.field "next_cursor").asStr?
  let mut read : Read := { complete := (page.field "next_cursor").isNull, next }
  for item in items do
    match attentionItem module item with
    | some m => read := { read with members := read.members.push m }
    | none => read := { read with dropped := read.dropped.push (dropped item "/uid") }
  return read

private def findingLabel (f : Json) (status : Option Int) : Option String :=
  match f.strAt? "/metadata/labels/0" with
  | some word => labelOf word
  | none => if status == some Ocsf.statusSuppressed then some "benign" else none

private def rated (m : Module) (f : Json) : Rated :=
  let rule := ruleKey ((f.text? "/finding_info/analytic/uid").orElse fun _ => f.text? "/rule")
  let status := m.ratedStatus f
  let label :=
    match (if m.labelField then f.text? "/label" else none) with
    | some word => labelOf word
    | none => findingLabel f status
  { rule, label }

def findings (module : String) (doc : Json) : Except String Read := do
  if (doc.field "module").asStr? != some module then
    throw s!"{module}'s findings read names another module"
  let some list := (doc.field "findings").asArr?
    | throw "a findings read without findings"
  let some entry := Module.byName? module
    | throw s!"no findings mapper for {module}"
  let some (map, uidAt) := entry.mapper
    | throw s!"no findings mapper for {module}"
  let mut read : Read := { complete := (doc.get? "skipped_lines").isNone }
  for f in list do
    match map f with
    | some m =>
      let kind :=
        match entry.findingKind with
        | some named => named f
        | none =>
          ((f.text? "/finding_info/title").orElse fun _ => f.text? "/title").bind entry.fromTitle
      let rates := rated entry f
      let rates :=
        if rates.rule.isNone then { rates with rule := kind.map (s!"kind:{·}") } else rates
      read := { read with
        members := read.members.push { m with module, kind, rated := some rates } }
    | none => read := { read with dropped := read.dropped.push (dropped f uidAt) }
  return read

def hasFindingsMapper (module : String) : Bool :=
  match Module.byName? module with
  | some m => m.mapper.isSome
  | none => false

/-- What a findings read gives a module whose members come from its attention read: each finding's
rule and label, and each finding the replay's marker is on with its run and case. -/
structure Ratings where
  rated : Array (String × Rated)
  marks : Array (String × String × Replay.Case)

def ratings (module : String) (doc : Json) : Except String Ratings := do
  let read ← findings module doc
  return {
    rated := read.members.filterMap fun m => m.rated.map (m.uid, ·)
    marks := read.members.filterMap fun m => (Replay.held? m.entities).map (m.uid, ·) }

/-! ## The sniffer's alerts -/

structure Alert where
  member : Member
  changed : Ts

structure AlertPage where
  alerts : Array Alert := #[]
  dropped : Array Dropped := #[]
  next : Option String := none

private def snifferRated (a : Json) : Rated :=
  let shadow := ((a.ptr? "/unmapped/sniff/shadow").bind Json.asBool?) == some true
  let rule :=
    if shadow then none
    else if a.int? "/finding_info/analytic/type_id" == some Ocsf.analyticIntel then
      let list := (a.text? "/unmapped/sniff/intel_feed").orElse fun _ =>
        (a.text? "/finding_info/analytic/uid").bind fun uid => (uid.splitOn ":").head?
      ruleKey (list.map (s!"intel:{·}"))
    else
      ruleKey ((a.text? "/finding_info/analytic/uid").orElse fun _ =>
        a.text? "/finding_info/analytic/name")
  let routine :=
    match a.ptr? "/unmapped/sniff/routine" with
    | none | some .null => false
    | some _ => true
  let label :=
    match a.strAt? "/metadata/labels/0" with
    | some word => labelOf word
    | none =>
      if routine then some "routine" else findingLabel a (a.int? "/status_id")
  { rule, label }

private def snifferAlert (a : Json) : Option Alert := do
  let changed ← (a.field "time_dt").asStr?.bind Ts.parse?
  let info := a.field "finding_info"
  let seen (key : String) : Option String :=
    match info.field key with
    | .null => some changed.show
    | v => utc v
  let related := ((info.field "related_events").asArr?).getD #[]
  let entities ← related.mapM fun e => do
    return ({ kind := "event", id := ← e.text? "/uid" } : Entity)
  let rule := ((a.text? "/finding_info/analytic/name").orElse fun _ =>
    a.text? "/finding_info/title").getD ""
  let member : Member := {
    module := Module.sniffer
    uid := ← a.text? "/finding_info/uid"
    severity := some (← a.int? "/severity_id")
    status := ← a.int? "/status_id"
    firstSeen := some (← seen "first_seen_time_dt")
    lastSeen := some (← seen "last_seen_time_dt")
    count := some ((a.int? "/count").getD 1)
    entities
    kind := snifferKind (a.int? "/finding_info/analytic/type_id") rule
    rated := some (snifferRated a) }
  return { member, changed }

def snifferAlerts (page : Json) : Except String AlertPage := do
  let some items := (page.field "items").asArr?
    | throw "an alert page without items"
  let mut out : AlertPage := { next := (page.field "next_cursor").asStr? }
  for item in items do
    match snifferAlert item with
    | some a => out := { out with alerts := out.alerts.push a }
    | none => out := { out with dropped := out.dropped.push (dropped item "/finding_info/uid") }
  return out

end Hub.Mappers
