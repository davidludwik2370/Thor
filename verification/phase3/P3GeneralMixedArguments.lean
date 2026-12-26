import P3GeneralMixedPlans

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Capture the child identity at the header load. Neither the current
-- heap nor a later version of the parent may supply a new ticket for
-- a stale local view. The allocation of the header array can change.
structure Snapshot where
  parent : Site
  index : Nat
  child : Window
  deriving DecidableEq

inductive Saved where
  | row (value : Snapshot)
  | result (value : AccessPath)
  deriving DecidableEq

abbrev Views := List (Site × Saved)

def capture (s : Caller.Cursor) (vs : Views) : Option Views := do
  match s.phase,s.todo with
  | .code,.row _ key parent i :: _ =>
    guard (vs.lookup key).isNone
    let w ← s.children.lookup (parent,i)
    guard w.owner.isSome
    return (key,.row ⟨parent,i,w⟩)::vs
  | _,_ => return vs

def referent (s : Caller.Cursor) (vs : Views) (key : Site) (suffix : Route) :
    Option AccessPath := do
  let w ← s.cells.lookup key
  match vs.lookup key with
  | none =>
    guard w.owner.isSome
    return Origins.direct key w suffix
  | some (.result a) =>
    guard (w.owner.isNone && a.epoch.isSome && w == a.allocation)
    return ⟨Origins.localAt key,a.path ++ suffix,w,a.epoch,a.localSlot::a.lineage⟩
  | some (.row v) =>
    guard (w.owner.isNone && v.child.owner.isSome &&
      w.base == v.child.base && w.size == v.child.size)
    return ⟨Origins.localAt key,.backing :: suffix,w,v.child.owner,[Origins.localAt v.parent]⟩

def borrow (a : AccessPath) : Option Datum := do
  let t ← a.epoch
  let w := Core.Fixed.borrow a.allocation
  let n := w.size / 8
  if h : w.size = (extent wordInt n).width then
    return .slice wordInt n ⟨⟨a.localSlot,a.path,⟨w,h⟩,fun _ => none⟩,t,a.lineage⟩
  else none

def offer (x : Actual) (a : AccessPath) : Option Datum :=
  if x.linear then do
    let t ← a.epoch
    guard (a.allocation.owner == some t)
    let w := a.allocation
    let n := w.size / 8
    if h : w.size = (extent wordInt n).width then
      return .slice wordInt n ⟨⟨a.localSlot,a.path,⟨w,h⟩,fun _ => none⟩,t,a.lineage⟩
    else none
  else borrow a

def argumentAt (s : Caller.Cursor) (vs : Views) (facts : Flags) : Operand → Option Datum
  | .slice x => (referent s vs x.use.key []).bind (offer x)
  | .literal b => some (.flag b)
  | .bound k => (facts.lookup k).map Datum.flag

def operands (s : Caller.Cursor) (vs : Views) (facts : Flags)
    (a : Invocation) : Option (List Datum) :=
  a.args.mapM (argumentAt s vs facts)

theorem snapshot {s vs key v suffix a}
    (held : (vs : Views).lookup key = some (.row v))
    (hit : referent s vs key suffix = some a) :
    a.epoch = v.child.owner ∧ a.allocation.base = v.child.base ∧
    a.allocation.size = v.child.size ∧ a.allocation.owner = none ∧
    a.localSlot = Origins.localAt key ∧ a.lineage = [Origins.localAt v.parent] := by
  obtain ⟨w,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [held] at hit
  obtain ⟨_,test,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simp [guard,failure] at test
  exact ⟨rfl,test.2.2.1,test.2.2.2,test.1,rfl,rfl⟩

theorem borrowed {a x} (hit : borrow a = some x) :
    ∃ path, location x = some path ∧
      path = {a with allocation := Core.Fixed.borrow a.allocation} ∧
      path.allocation.owner = none ∧ ∀ h, path.current h ↔ a.current h := by
  obtain ⟨t,ticket,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  cases hit
  exact ⟨_,rfl,by simp [route,ticket,Located.capture,Authority.restrict],rfl,
    fun h => by simp [route,AccessPath.current,ticket,Located.capture,Authority.restrict,Core.Fixed.borrow]⟩

-- Forwarding an owner preserves its ticket at entry. It is the actual
-- transfer inside the callee that issues the next one.
theorem offered {x a d} (hit : offer x a = some d) :
    ∃ b, location d = some b ∧ b.localSlot = a.localSlot ∧ b.lineage = a.lineage ∧
      b.epoch = a.epoch ∧ (∀ h, b.current h ↔ a.current h) ∧
      (if x.linear then b = a ∧ a.epoch.isSome ∧ a.allocation.owner = a.epoch
       else b.allocation = Core.Fixed.borrow a.allocation ∧ b.allocation.owner = none) := by
  unfold offer at hit
  split at hit
  · rename_i h
    obtain ⟨t,ticket,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,own,hit⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at hit
    split at hit <;> try contradiction
    cases hit
    have owned : a.allocation.owner = some t := by simpa [guard,failure] using own
    refine ⟨a,?_,rfl,rfl,rfl,fun _ => Iff.rfl,?_⟩
    · simp [location,route,Located.capture,Authority.restrict,← ticket]
    · simp [h,ticket,owned]
  · rename_i h
    obtain ⟨_,loc,rfl,owner,live⟩ := borrowed hit
    exact ⟨_,loc,rfl,rfl,rfl,live,by rw [ite_eq_right h]; exact ⟨rfl,owner⟩⟩

theorem returnedPath {s vs key v suffix a}
    (held : (vs : Views).lookup key = some (.result v))
    (hit : referent s vs key suffix = some a) :
    a.epoch = v.epoch ∧ a.allocation = v.allocation ∧ a.allocation.owner = none ∧
    a.localSlot = Origins.localAt key ∧ a.lineage = v.localSlot :: v.lineage ∧
    a.path = v.path ++ suffix ∧ ∀ h, a.current h ↔ v.current h := by
  obtain ⟨w,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp only [held] at hit
  obtain ⟨_,test,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  simp [guard,failure] at test
  have eq := test.2.2
  subst w
  exact ⟨rfl,rfl,test.1,rfl,rfl,rfl,fun _ => Iff.rfl⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
