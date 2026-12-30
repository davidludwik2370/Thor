import FnCoverage
import CallDispatch

namespace Practical.CheckedFn.Entries
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Calls
set_option autoImplicit false

-- The byte-slice adapter is parametric in the caller heap and is
-- intentionally non-linear in its arguments. Aliases need not be distinct.
def eligible (head : Linking.Head Ground) (h : Heap) (args : List Handle) :=
  head.inputs.length = args.length ∧
    (head.inputs.zip args).all (fun (a,v) => Dispatch.inputOK a v) ∧
    args.zipIdx.all (fun (v,i) => Loans.available h (path (.local i) v))

def sourceAt (head : Linking.Head Ground) (h : Heap) (f : Activation.Code) :
    Coverage.Source machine (List Handle) where
  rules := {p := plan h f.copy}
  valid := eligible head h
  beginAt args := Activation.start ⟨h,args⟩ f

def check (head : Linking.Head Ground) (f : Activation.Code) (x : Activation.Input) :=
  Activation.accepts x false f && Dispatch.shape head x f

-- Quantify over *arguments*, not a checker-supplied sample. The domain
-- is independent of the choice of fuel, inspected bit and publication.
structure All (head : Linking.Head Ground) (f : Activation.Code) : Prop where
  entry : ∃ h args, Fresh h ∧ eligible head h args
  covered : ∀ h args, Fresh h → eligible head h args → check head f ⟨h,args⟩

variable {head : Linking.Head Ground} {h : Heap} {args : List Handle} {f : Activation.Code}

theorem sameTest {m : Machine} (p : Review.Plan m) (h : Heap) (n : Nat) :
    Kernel.walk {p} h (fun _ _ => false) n = Review.check p h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q ds
    rw [Kernel.walk,ih,Review.check]
    simp [Kernel.visit,Bool.and_assoc]

theorem atHeap (ok : All head f) (fresh : Fresh h) (admissible : eligible head h args) :
    Coverage.accept (sourceAt head h f) := by
  refine ⟨⟨_,admissible⟩,?_⟩
  intro vs allowed
  have checked := Activation.checked (Bool.and_eq_true_iff.mp (ok.covered h vs fresh allowed)).1
  apply Kernel.bounded (n := f.fuel)
  unfold Kernel.finite
  rw [show (sourceAt head h f).rules = ({p := plan h f.copy} : Kernel.Rules machine) from rfl,
    sameTest]
  exact checked

theorem universal (ok : All head f) (fresh : Fresh h) (valid : eligible head h args) :
    Functions.PureBody (Coverage.body (sourceAt head h f)) ∧
    ∀ v i, (v,i) ∈ args.zipIdx → (path (.local i) v).current h ∧ v.window.present h.shared :=
  ⟨Coverage.whole (atHeap ok fresh valid),
   fun _ _ pos => Loans.live.mp (List.all_eq_true.mp valid.2.2 _ pos)⟩

theorem outputs (ok : All head f) (fresh : Fresh h) (valid : eligible head h args)
    {q} (ran : Kernel.Prefix machine (Activation.start ⟨h,args⟩ f) q)
    {i vs} (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    Dispatch.outputs head vs := by
  have accepted := atHeap ok fresh valid
  obtain ⟨_,trace⟩ := Kernel.recorded (accepted.2 args valid) ran
  have shape := (Bool.and_eq_true_iff.mp (ok.covered h args fresh valid)).2
  exact Scan.result (Bool.and_eq_true_iff.mp shape).2 trace done

-- A call with a retired header requires evidence about all subsequent
-- choices. Even a read through a different parameter counts.
theorem stale {x : Activation.Input} {ban} (ok : Activation.accepts x ban f)
    {v j} (atArg : (v,j) ∈ x.args.zipIdx)
    (expired : ¬((path (.local j) v).current x.heap ∧ v.window.present x.heap.shared))
    {q} (ran : Kernel.Prefix machine (Activation.start x f) q) {e} (hit : Tried machine q e)
    {w} (op : accessed e.access = some w) :
    f.inspected ∧ ¬sameAllocation w.base v.window.base := by
  obtain ⟨seen,never⟩ := (Activation.valid ok atArg).2.resolve_left expired
  have bound : Kernel.finite (m := machine) {p := Activation.review x f}
      (Activation.start x f) f.fuel := by
    unfold Kernel.finite
    rw [sameTest]
    exact Activation.checked ok
  obtain ⟨_,trace⟩ := Kernel.recorded (Kernel.bounded bound) ran
  exact ⟨seen,never _ _ trace e hit w op⟩

end Practical.CheckedFn.Entries
