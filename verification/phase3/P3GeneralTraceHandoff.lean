import P3GeneralTraceBorrow

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

-- An owned return may move the exact incoming allocation once.
-- Find the actual formal by its specialized slot, not just the
-- address. A copied header after return does not carry a new ticket
-- unless the corresponding transfer step actually ran.
def takeFrom (d : Profile) (n : Nat) (env : Env Datum) (a : AccessPath)
    (demand : Contracts.Demand) : Bool := Id.run do
  if demand.clause.kind != .take || demand.destination.isSome ||
      demand.clause.test.isSome then return false
  let key := slot (demand.input.binder,d.head.key.2) false n
  let some x := (env.lookup key).bind location | return false
  return (a.localSlot == key || a.lineage.contains key) &&
    x.allocation == a.allocation && x.epoch == a.epoch

def ownerReturn (d : Profile) (n : Nat) (env : Env Datum)
    (s : Contracts.Summary) (a : AccessPath) : Bool :=
  s.returns.any (fun v => v.origin == .owned) && s.demands.any (takeFrom d n env a)

def successor {t} (x : Held t) (w : Window) : Option (Held t) := do
  let ticket ← w.owner
  guard (w == Flow.successor (route x).allocation x.ticket)
  if exactSize : w.size = t.width then
    return ⟨{x.place with cell := ⟨w,exactSize⟩},ticket,x.through⟩
  else none

def deliverOwner (d : Profile) (n : Nat) (env : Env Datum)
    (s : Option Contracts.Summary) (p : Site) (t : Representation Ground) (len : Nat)
    (x : Held (extent t len)) : Code :=
    if s.any (fun contract => ownerReturn d n env contract (route x)) then
      move x p fun w =>
        match successor x w with
        | some y => .finish (.ret p [.slice t len y])
        | none => malformed "owner publication"
    else .finish (.ret p [.slice t len x])

def deliver (d : Profile) (n : Nat) (env : Env Datum)
    (s : Option Contracts.Summary) : Exit Datum → Code
  | .ret p [.slice t len x] =>
    if let some [r] := s.map Contracts.Summary.returns then
      if let .view choices := r.origin then
        let y := asView x
        if borrowed d n env choices (route y) then .finish (.ret p [.slice t len y])
        else malformed "unmatched view origin"
      else deliverOwner d n env s p t len x
    else .finish (.ret p [.slice t len x])
  | other => .finish other

theorem transferred {t} {x y : Held t} {w} (ok : successor x w = some y) :
    w = Flow.successor (route x).allocation x.ticket ∧
    (route y).allocation.base = (route x).allocation.base ∧
    (route y).epoch = some (x.ticket+1) ∧ (route y).epoch ≠ (route x).epoch ∧
    (route y).localSlot = (route x).localSlot ∧ (route y).lineage = (route x).lineage := by
  obtain ⟨ticket,own,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,failure] at same
  subst w
  cases own
  split at rest
  · cases rest
    exact ⟨rfl,rfl,rfl,by simp [route],rfl,rfl⟩
  · contradiction

theorem currentOnly {t} {x y : Held t} {w} (ok : successor x w = some y)
    (base : Production.origin (route x).allocation.base = (route x).allocation.base) (h : Heap) :
    let next := Flow.reissue h (route x).allocation.base x.ticket
    (route y).current next ∧ ¬(route x).current next := by
  obtain ⟨_,same,epoch,_⟩ := transferred ok
  dsimp only [AccessPath.current]
  rw [same,base,epoch]
  simp [Flow.reissue,route]

end Production.Standard.General.History.SourcePlace.Calls.Replay
