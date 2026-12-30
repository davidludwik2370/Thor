import FnEntries
import FnReader
import FnWhole
import MsImage

namespace Practical.Memory.Entry
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Lifetime Practical.Cleanup Program Practical.Calls Practical.CheckedFn
open Practical.Memory.Image
set_option autoImplicit false

-- One resolved ABI per specialization. The signature predicate is fixed by
-- the source. Layout validation and the set of borrows do not come from it.
structure Instance where
  heap : Heap
  data : Image.Image

def input (i : Instance) : Activation.Input := ⟨i.heap,args i.data⟩
abbrev Domain := Image.Image → Prop

def atHeap (shape : Domain) (h : Heap) (f : Activation.Code) :
    Coverage.Source machine Image.Image where
  rules := {p := plan h f.copy}
  valid a := shape a ∧ validate h a
  beginAt a := Activation.start ⟨h,args a⟩ f

structure Checked (shape : Domain) (f : Activation.Code) : Prop where
  witness : ∃ h a, Fresh h ∧ shape a ∧ validate h a
  all : ∀ i, Fresh i.heap → shape i.data → validate i.heap i.data →
    Activation.accepts (input i) false f

variable {shape : Domain} {f : Activation.Code} {i : Instance} {q : Config machine}

theorem covered (ok : Checked shape f) (fresh : Fresh i.heap)
    (typed : shape i.data) (valid : validate i.heap i.data) :
    Coverage.accept (atHeap shape i.heap f) := by
  refine ⟨⟨_,typed,valid⟩,?_⟩
  rintro a ⟨included,fits⟩
  have tested := Activation.checked (ok.all ⟨i.heap,a⟩ fresh included fits)
  apply Kernel.bounded (n := f.fuel)
  unfold Kernel.finite
  rw [show (atHeap shape i.heap f).rules =
    ({p := plan i.heap f.copy} : Kernel.Rules machine) from rfl, Entries.sameTest]
  exact tested

-- Quantify over every projection of a resolved value, independently of
-- what the particular body happens to inspect. Reads through aliases are
-- still permitted. Caller storage remains private to the caller.
theorem throughBody (ok : Checked shape f) (fresh : Fresh i.heap)
    (typed : shape i.data) (valid : validate i.heap i.data)
    (ran : Kernel.Prefix machine (Activation.start (input i) f) q) :
    Functions.PureBody (Coverage.body (atHeap shape i.heap f)) ∧
    (∀ e, Tried machine q e → Segment.permission (plan i.heap f.copy) i.heap q e) ∧
    ∀ v, Member i.data v → usable q.1 v ∧
     ∀ p j n, j+n ≤ v.window.size →
       (path p v).read q.1 j n ∧ ¬(path p v).release q.1 ∧
        ¬Vetting.legal q.1 (.write v.window j n) := by
  have domain := covered (i := i) ok fresh typed valid
  have safety := Coverage.prefixSafe (x := i.data) domain ⟨typed,valid⟩ ran
  obtain ⟨_,checked⟩ := Kernel.recorded (domain.2 i.data ⟨typed,valid⟩) ran
  have all := Coverage.whole domain
  refine ⟨all,?_,?_⟩
  · intro e hit
    have step := safety.2 e hit
    exact ⟨step.1,all.checked.1.2 _ _ _ ⟨i.data,⟨typed,valid⟩,rfl⟩ checked e hit,step.2.2⟩
  intro v inside
  have ready := keep fresh safety.1 (Image.live valid inside)
  exact ⟨ready,fun p _ _ range => readOnly ready p range⟩

-- This theorem uses the actual heap outside the callee, where unnamed
-- scratch storage has been discarded. No input allocation may have
-- acquired a different ticket, even if its byte contents match.
theorem throughReturn (ok : Checked shape f) (fresh : Fresh i.heap)
    (typed : shape i.data) (valid : validate i.heap i.data)
    (ran : Kernel.Prefix machine (Activation.start (input i) f) q)
    {j vs} (done : perform machine q.1 (machine.next q.2 j) = .inl (.returned vs)) :
    ∃ out, (Coverage.body (atHeap shape i.heap f)).publish q vs out ∧
    (∀ v, Member i.data v → usable out.caller v) ∧
    ∀ r : Ref, i.heap.next ≤ r.generation →
      (r ∈ out.caller.shared.objects.map Prod.fst ∨ r ∈ out.caller.shared.owners.map Prod.fst) →
        ∃ route, At out.caller out.results route r := by
  have domain := covered (i := i) ok fresh typed valid
  have entry : (atHeap shape i.heap f).valid i.data := ⟨typed,valid⟩
  obtain ⟨⟨out,sent⟩,frame⟩ := Coverage.normal domain entry ran done
  obtain ⟨_,history⟩ := Kernel.recorded (domain.2 _ entry) ran
  exact ⟨out,sent,fun _ inside =>
    keep fresh (frame _ history out sent).1.old (Image.live valid inside),
    fun _ new visible => Coverage.noScratch domain entry ran done sent new visible⟩

-- An independently checked positive instance on every selected subview,
-- for any input heap with current tickets and arbitrary loop length.
theorem reader (i : Instance) (fresh : Fresh i.heap)
    (prior : Reader.prior i.heap i.heap.shared.owners)
    (ok : validate i.heap i.data) {v} (selected : Member i.data v) (ticket : v.epoch.isSome) :
    Coverage.accept (Reader.reader i.heap) ∧
    Reader.admissible i.heap v := by
  have eligible : Reader.admissible i.heap v := ⟨ticket,(Image.live ok selected).2.2⟩
  exact ⟨Reader.universal fresh prior eligible,eligible⟩

end Practical.Memory.Entry
