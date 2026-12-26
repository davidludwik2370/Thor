import P3GeneralLocalHeader
import P3GeneralBindOrigin
import P3GeneralRowDelivery

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime Resolved.Core
set_option autoImplicit false

-- A header copy has its own lifetime. To follow its reference we
-- need the receipt of the stored owner, including the address of
-- the store. A load through it yields a borrow, never another owner.
def descriptor (x : Held SliceHeader) : Transfer.Slot :=
  ⟨(route x).allocation,(route x).epoch⟩

def refer (x : Held SliceHeader) (r : Transfer.Receipt) (n : Nat)
    (size : r.bytes = n * 8) : Held (extent wordInt n) :=
  let path := x.place.route ++ [.backing]
  ⟨⟨x.place.home,path,⟨Transfer.view r,size⟩,x.place.authority⟩,
    r.ticket,x.place.home :: x.through⟩

def backing (h : Heap) (x : Held SliceHeader) (r : Transfer.Receipt) :
    Option Datum := do
  let raw ← (descriptor x).contents h
  let _ ← Transfer.receive h (route x).allocation.base raw r
  let n := r.bytes / 8
  if exactSize : r.bytes = n * 8 then return .slice wordInt n (refer x r n exactSize)
  else none

theorem crosses {h x r v} (got : backing h x r = some v) :
    r.atSlot = (route x).allocation.base ∧
    (route x).current h ∧ Authority.CanEnd h r.owner ∧
    ∃ a, location v = some a ∧ a.localSlot = (route x).localSlot ∧
      a.path = (route x).path ++ [.backing] ∧
      a.epoch = some r.ticket ∧ a.current h ∧ a.allocation.base = r.target ∧
      a.allocation.owner = none ∧
      (a.allocation.mutable ↔ x.place.authority a.path = none) := by
  obtain ⟨raw,read,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,claim,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨atSlot,_,_,owns,_⟩ := Transfer.exactClaim.mp claim
  have epoch : (route x).current h := by
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp read
    simp [guard,failure] at ok
    exact (congrArg Transfer.Slot.epoch ok.2).symm
  dsimp only at got
  split at got
  · rename_i size
    cases got
    refine ⟨atSlot,epoch,owns,_,rfl,rfl,rfl,rfl,?_,rfl,rfl,?_⟩
    · obtain ⟨ticket,stamp,held⟩ := owns.1.2.2.1
      cases stamp
      change h.shared.owners.lookup (Production.origin r.target) = some r.ticket
      have zero : Production.origin r.target = r.target := by
        have here : r.target.offset = 0 := owns.1.1
        simp [Production.origin,← here]
      rwa [zero]
    · simp [route,refer,Located.capture,Authority.restrict,Transfer.view,Transfer.Receipt.owner]
  · contradiction

theorem noRefresh {h x r} (invalid : ¬Authority.CanEnd h r.owner) :
    backing h x r = none := by
  cases found : backing h x r with
  | none => rfl
  | some _ => exact (invalid (crosses found).2.2.1).elim

end Production.Standard.General.History.SourcePlace.Calls
