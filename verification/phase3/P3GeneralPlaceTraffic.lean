import P3GeneralBoundPlace
import P3GeneralRecorded

namespace Production.Standard.General.History.SourcePlace
open PartC Lifetime
set_option autoImplicit false
variable {t : Representation Ground}

-- Control state, operands and continuation are identical. Only the
-- resolver knows which alias was used, even for read-only traffic.
def withHome (x : Held t) (s : Slot) : Held t :=
  {x with place := {x.place with home := s}}

theorem erased {S : Type} (x : Held t) (p : Site) (next : Value → S) (a b : Slot) :
    (withHome x a).place.fetch p next = (withHome x b).place.fetch p next := rfl

theorem noDecoder {S : Type} (x : Held t) (p : Site) (next : Value → S)
    {a b : Slot} (ne : a ≠ b) :
    ¬∃ decode : Flow.Instruction S → Slot,
      decode ((withHome x a).place.fetch p next) = a ∧
      decode ((withHome x b).place.fetch p next) = b := by
  rintro ⟨decode,left,right⟩
  exact ne (left.symm.trans ((congrArg decode (erased x p next a b)).trans right))

-- A selection fixes the origin before evaluation. Save that origin
-- alongside the instruction. The heap at execution can invalidate it.
structure Marked (S : Type) where
  via : AccessPath
  operation : Flow.Instruction S

def fetch {S : Type} (x : Held t) (p : Site) (next : Value → S) : Marked S :=
  ⟨route x,x.place.fetch p next⟩

def put {S : Type} (x : Held t) (p : Site) (v : Stored t) (next : S) : Marked S :=
  ⟨route x,x.place.put p v next⟩

def event (m : Flow.Machine) (h : Heap) (a : Marked m.Control) : Option Row :=
  match Flow.perform m h a.operation with
  | .inr step => some ⟨step.site,h,step.access,step.after.1,[a.via]⟩
  | _ => none

theorem currentAt (h : Heap) (x : Held t) {op : Option Vetting.Access} {p k}
    (touch : accessed op = some x.place.capture.region) :
    Recorded.identified ⟨p,h,op,k,[route x]⟩ ↔ (route x).current h := by
  simp [Recorded.identified,touch,route,AccessPath.current]

theorem readAt (m : Flow.Machine) (h : Heap) (x : Held t) (p : Site)
    (next : Value → m.Control) :
    ∃ r, event m h (fetch x p next) = some r ∧ r.site = some p ∧ r.after = h ∧
      r.routes = [route x] ∧
      ((Flow.passes h r.op ∧ Recorded.identified r) ↔
        (route x).current h ∧ x.place.cell.region.present h.shared) := by
  refine ⟨⟨some p,h,some (.read x.place.capture.region 0 t.width),h,[route x]⟩,rfl,rfl,rfl,rfl,?_⟩
  rw [currentAt h x rfl,Flow.passesIff]
  simp [Cell.readableExactly,(x.place.legality h).1,and_comm]
  <;> rfl

theorem writeAt (m : Flow.Machine) (h : Heap) (x : Held t) (p : Site)
    (v : Stored t) (next : m.Control) :
    ∃ r, event m h (put x p v next) = some r ∧ r.site = some p ∧
      r.routes = [route x] ∧
      ((Flow.passes h r.op ∧ Recorded.identified r) ↔
        (route x).current h ∧ x.place.accessible ∧
          Vetting.legal h (.write x.place.cell.region 0 t.width)) := by
  let k := (writeWindow m.pointerBytes h x.place.capture.region 0 v.contents.raw).getD h
  refine ⟨⟨some p,h,some (.write x.place.capture.region 0 v.contents.raw.bits.length),k,
    [route x]⟩,rfl,rfl,rfl,?_⟩
  rw [currentAt h x rfl,Flow.passesIff]
  simp [v.contents.size,(x.place.legality h).2,and_comm]

end Production.Standard.General.History.SourcePlace
