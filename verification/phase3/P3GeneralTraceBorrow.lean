import P3GeneralTraceTree

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved
set_option autoImplicit false

-- A promise to return a view applies to an unprojected input too.
-- Keep the selected address and ticket, even for a zero-length view.
-- A fresh owner cannot originate from this rule.
def asView {t} (x : Held t) : Held t :=
  {x with place := {x.place with cell :=
    ⟨Core.Fixed.borrow x.place.cell.region,x.place.cell.size⟩}}

theorem sameRegion {t} (x : Held t) :
    (route (asView x)).allocation = Core.Fixed.borrow (route x).allocation ∧
    (route (asView x)).allocation.owner = none ∧
    (route (asView x)).epoch = (route x).epoch ∧
    (route (asView x)).localSlot = (route x).localSlot ∧
    (route (asView x)).lineage = (route x).lineage ∧
    (route (asView x)).path = (route x).path := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def fromInput (source result : AccessPath) : Bool :=
  let a := source.allocation
  let y := result.allocation
  let displacement := y.base.offset - a.base.offset
  (result.localSlot == source.localSlot || result.lineage.contains source.localSlot) &&
  source.epoch == result.epoch &&
  a.project displacement y.size y.mutable == some y

theorem subregion {source result} (ok : fromInput source result) :
    result.descends source.localSlot ∧ source.epoch = result.epoch ∧
    ∃ i n wr, source.allocation.project i n wr = some result.allocation := by
  simp [fromInput] at ok
  refine ⟨?_,ok.1.2,_,_,_,ok.2⟩
  simpa [AccessPath.descends,eq_comm] using ok.1.1

def sourceSlot (d : Profile) (n : Nat) (env : Env Datum) (c : Contracts.Component) :=
  (env.lookup (slot (c.binder,d.head.key.2) false n)).bind location

def borrowed (d : Profile) (n : Nat) (env : Env Datum)
    (choices : List Contracts.Component) (a : AccessPath) : Bool :=
  choices.any fun c => (sourceSlot d n env c).any fun b => fromInput b a

theorem identifiedView {d n env choices a} (ok : borrowed d n env choices a) :
    ∃ c ∈ choices, ∃ b, sourceSlot d n env c = some b ∧ a.descends b.localSlot ∧
      b.epoch = a.epoch ∧ ∃ i len wr, b.allocation.project i len wr = some a.allocation := by
  obtain ⟨c,mem,chosen⟩ := List.any_eq_true.mp ok
  cases src : sourceSlot d n env c with
  | none => rw [src] at chosen; contradiction
  | some b =>
    rw [src] at chosen
    exact ⟨c,mem,b,src,subregion chosen⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay
