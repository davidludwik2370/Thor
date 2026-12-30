import MsStackChecks

namespace Practical.Memory.DepthChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication Practical.Calls
open Cases Practical.Memory.Stack Practical.CheckedFn
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
open Practical.Memory.StackChecks

-- Use an observation to show the recursive program really runs.
-- No observed path is used to justify the universal prefix theorem.
theorem witness {f b r} (chosen : ∃ i, program.block f.key f.pc i = b)
    (ran : Witness.run (policy f b) (fun _ => 0) 24 (start f b) = some r) :
    Finish program f b r.log r.last r.vs := by
  obtain ⟨recorded,done⟩ := Witness.observed ran
  refine ⟨chosen,?_,⟨0,done⟩⟩
  suffices ∀ {q xs t}, Safety.Recorded (policy f b).labels q xs t →
      Segment.Raw (policy f b) q xs t from this recorded
  intro q xs t a
  induction a with
  | nil => exact .nil
  | cons tried _ _ ih => exact .cons tried ih

def run (f : Stack.Frame) (b : Block) :=
  Witness.run (policy f b) (fun _ => 0) 24 (start f b)

theorem leaf {f b} (chosen : ∃ i, program.block f.key f.pc i = b)
    (stop : b.target = none)
    (test : (run f b).any (fun r => decide ((policy f b).output r.last r.vs = some reply))) :
    ∃ xs, Returns program f xs reply := by
  cases ran : run f b with
  | none => simp [ran] at test
  | some r =>
    simp only [ran,Option.any_some,decide_eq_true_eq] at test
    exact ⟨_,.leave (witness chosen ran) stop test⟩

-- A chain records actual invocations to both specializations in any order.
inductive Chain : List Nat → Stack.Frame → Prop where
  | bottom {f xs} : Returns program f xs reply → Chain [] f
  | call {f a q xs x k rest path j} :
      Pause program f a q xs x k → k = key j → Chain path (entry k x) →
      Returns program (back f a q (balance f xs) reply) rest reply → Chain (j::path) f

theorem terminates {path f} (ran : Chain path f) : ∃ xs, Returns program f xs reply := by
  induction ran with
  | bottom done => exact ⟨_,done⟩
  | call paused _ _ returned ih =>
    obtain ⟨_,calls⟩ := ih
    exact ⟨_,.invoke paused calls returned⟩

theorem anyDepth (path : List Nat) (valid : ∀ j ∈ path, j = 1 ∨ j = 2) (i : Nat) :
    Chain path (initial i) := by
  induction path generalizing i with
  | nil =>
    obtain ⟨_,hit⟩ := leaf (f := initial i) (b := base) ⟨0,rfl⟩ rfl (by
      change (run (initial 1) base).any (fun r => decide ((plan empty false).output r.last r.vs = some reply)) = true
      decide +kernel)
    exact .bottom hit
  | cons j js ih =>
    have cont := ih (fun k h => valid k (List.mem_cons_of_mem _ h)) j
    have logged : (run (initial 1) (recurse use)).isSome = true := by decide +kernel
    let r := (run (initial 1) (recurse use)).get logged
    have ran : run (initial i) (recurse use) = some r := rfl
    have pause : Pause program (initial i) (site use) r.last r.log actual (key j) :=
      ⟨⟨_,_,witness ⟨1,rfl⟩ ran,rfl⟩,rfl,(Example.reaches _ (valid j (by simp))).1⟩
    obtain ⟨_,done⟩ := leaf (f := resumed i) (b := ⟨forward,none,false⟩) ⟨0,rfl⟩ rfl (by
      change (run (resumed 1) ⟨forward,none,false⟩).any (fun r => decide ((plan empty false).output r.last r.vs = some reply)) = true
      decide +kernel)
    exact .call pause rfl cont done

end Practical.Memory.DepthChecks
