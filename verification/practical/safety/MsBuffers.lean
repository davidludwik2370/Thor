import MsGrowth

namespace Practical.Memory.Buffers
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

-- Reserve an unpublished identity, then fill it with the saved bytes
-- and all of their full-width pointer fields.
structure Pending where
  slot : Ref
  token : Nat
  world : Heap

def acquire (h : Heap) (key token : Nat) : Pending :=
  ⟨⟨key,h.next,0⟩,token,{h with next := h.next+1}⟩

def populate (p : Pending) (v : Value) : Window × Heap :=
  let s := p.world.shared
  (⟨p.slot,v.bits.length,true,some p.token⟩,
    {p.world with shared := {s with owners := (p.slot,p.token)::s.owners, objects := (p.slot,v)::s.objects}})

def issue (h : Heap) (key t : Nat) (v : Value) := populate (acquire h key t) v

theorem allocated (h key t v) : issue h key t v = claim h key t v := rfl

-- Test remaining lengths before pointer arithmetic.
def fits (a n len : Nat) := a ≤ len ∧ n ≤ len-a
instance (a n len) : Decidable (fits a n len) := by unfold fits; infer_instance

theorem fitsIff (a n len) : fits a n len ↔ a+n ≤ len := by unfold fits; omega

def range (h : Heap) (w : Window) (i n : Nat) : Option (Value × Nat) := do
  let v ← h.shared.objects.lookup ⟨w.base.object,w.base.generation,0⟩
  guard (fits w.base.offset w.size v.bits.length ∧ fits i n w.size)
  return (v,i+w.base.offset)

theorem bounds (h w i n) : range h w i n = readable h w i n := by
  simp [range,readable,origin,fitsIff,Nat.add_comm i]

def copy (width : Nat) (h : Heap) (w : Window) (i n : Nat) (ty : String) :=
  (range h w i n).map fun (v,j) => bytesAt width v j n ty

def clone (width : Nat) (h : Heap) (w : Window) (i n key : Nat) (ty : String) :=
  (copy width h w i n ty).map (issue h key 0)

theorem cloned {h w i n v j} (ok : readable h w i n = some (v,j))
    (width key ty) : clone width h w i n key ty =
      some (claim h key 0 (bytesAt width v j n ty)) := by
  simp [clone,copy,bounds,ok,allocated]

theorem distinct {h w i n width key ty cell} (fresh : Fresh h)
    (done : clone width h w i n key ty = some cell) :
    Fresh cell.2 ∧ ¬live h.shared cell.1.base ∧
    cell.2.shared.objects.lookup cell.1.base = copy width h w i n ty := by
  cases got : copy width h w i n ty with
  | none => simp [clone,got] at done
  | some v =>
    simp [clone,got,allocated] at done
    subst cell
    exact ⟨(claimFresh fresh key 0 v).1,(claimFresh fresh key 0 v).2,by simp [claim]⟩

-- Tickets are ghost bookkeeping at a handoff. The data stays put.
def handoff (h : Heap) (w : Window) : Window × Heap :=
  let t := w.owner.getD 0 + 1
  let rest := h.shared.owners.filter (fun x => x.1 != w.base)
  ({w with owner := some t},{h with shared := {h.shared with owners := (w.base,t)::rest}})

theorem moved (h w) :
    handoff h w = (successor w (w.owner.getD 0),reissue h w.base (w.owner.getD 0)) := rfl

theorem expired (h w) (s : Inspect.Slice) (same : origin s.ptr.window.base = w.base)
    (valid : s.ptr.epoch = some (w.owner.getD 0)) : ¬Inspect.ok (handoff h w).2 s := by
  rw [moved]
  change ¬Inspect.ok (reissue h w.base _) s
  rw [← same]
  exact Inspect.sold valid

end Practical.Memory.Buffers
