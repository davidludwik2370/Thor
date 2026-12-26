import P3GeneralProductValues

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

abbrev Places := List (Component × AccessPath)

-- The pack must agree at every position before filtering out the
-- scalar components. Matching only slice count or total size loses
-- the relation to the source result.
def placed (leaves : List Leaf) (vs : List Datum) : Option Places := do
  guard (valid (leaves.map (·.column)) vs)
  let all ← (leaves.zip vs).mapM fun (x,v) => do
    if !x.column.slice then return none
    return some (x.label,← location v)
  return all.filterMap id

def enter (d : Ports) (serial : Nat) (vs : List Datum) : Option (List Datum) := do
  guard (valid (d.inputs.map (·.column)) vs)
  (d.inputs.zip vs).mapM fun (x,v) => do
    if !x.column.slice then return v
    let [a] := d.summary.demands.filter (·.input == x.label) | none
    let .slice ty n ref := v | none
    let locked := x.column.type == .protectedSlice
    let slot := x.home d.callee serial
    if a.clause.kind.borrow then
      guard (!locked || a.clause.kind == .read)
      return .slice ty n (bindRef (Replay.asView ref) slot locked)
    guard (!locked && a.destination.isNone &&
      (a.clause.kind == .take || a.clause.kind == .consume))
    guard ((route ref).allocation.owner == some ref.ticket)
    return rebind slot false v

def inherited (d : Ports) (args : Places) (y : AccessPath) :=
  d.summary.demands.any fun demand =>
    demand.clause.kind == .take && demand.destination.isNone && demand.clause.test.isNone &&
    args.any fun (c,x) => c == demand.input &&
      (x.localSlot == y.localSlot || y.lineage.contains x.localSlot) &&
      x.epoch == y.epoch && x.allocation == y.allocation

-- Resolve against the named promise, not its position in the
-- annotation. Rebinding the result preserves the full origin trail.
def give (d : Ports) (serial : Nat) (args : Places) (p : Site) (x : Leaf) (v : Datum) :
    Replay.Code := Id.run do
  if !x.column.slice then return values [v]
  let .slice ty len ref := v | return malformed "missing slice"
  let [promise] := d.summary.returns.filter (·.result == x.label)
    | return malformed "missing or repeated result promise"
  let home := x.home d.callee serial
  match promise.origin with
  | .view choices =>
    let y := Replay.asView ref
    if args.any fun (c,a) => choices.contains c && Replay.fromInput a (route y) then
      return values [rebind home (x.column.type == .protectedSlice) (.slice ty len y)]
    return malformed "wrong result parent"
  | .owned =>
    if (route ref).allocation.owner != some ref.ticket || x.column.type == .protectedSlice then
      return malformed "missing return authority"
    if inherited d args (route ref) then
      return move ref p fun w =>
        match Replay.successor ref w with
        | some next => values [rebind home false (.slice ty len next)]
        | none => malformed "missing successor"
    return values [rebind home false v]

def deliver (d : Ports) (serial : Nat) (args : Places) (p : Site) (vs : List Datum) : Replay.Code :=
  if valid (d.outputs.map (·.column)) vs then
    .bind (Control.ordered ((d.outputs.zip vs).map fun (x,v) => give d serial args p x v)) fun published =>
      .finish (.ret p published)
  else malformed "result type or arity"

theorem inputArity {d n vs actual} (ok : enter d n vs = some actual) :
    d.inputs.length = vs.length ∧ vs.length = actual.length := by
  unfold enter at ok
  obtain ⟨_,pass,each⟩ := Option.bind_eq_some_iff.mp ok
  have count : valid (d.inputs.map (·.column)) vs := by simpa [guard,failure] using pass
  have len : d.inputs.length = vs.length := by simpa using (validArity count).1
  exact ⟨len,by simpa [len] using (Origins.position each).1⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
