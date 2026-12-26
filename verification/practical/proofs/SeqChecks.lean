import SeqPlaces

namespace Practical.Seq.Checks
set_option autoImplicit false

def step (n : Nat) (fail := false) : Op Nat Nat Nat Nat := fun s =>
  (s+1,[n], if fail then .inl n else .inr s)
def run (ops : List (Op Nat Nat Nat Nat)) := loop ops 0 0 [] []

theorem trace :
    run [step 3, step 3] = ⟨2, [(0,[3]),(1,[3])],.inr [0,1]⟩ ∧
    run [step 3, step 4 true, step 5] = ⟨2, [(0,[3]),(1,[4])],.inl 4⟩ ∧
    run [step 3, step 4] ≠ run [step 3, step 3, step 4] ∧
    run [step 3, step 4] ≠ run [step 4, step 3] ∧
    run [step 3, step 4] ≠ run [step 3] := by decide

def patch (p v i : Nat) := if i = p ∨ i = p+1 then some v else none

theorem stores :
    transfer patch (fun s => (s+1,7)) (fun _ _ => 0) 0 0 = 7 ∧
    commit (fun _ => 0) [patch 1 7] 0 ≠ 7 ∧
    commit (fun _ => 0) [patch 0 7, patch 1 8] 1 = 8 ∧
    commit (fun _ => 0) [patch 1 8, patch 0 7] 1 ≠ 8 ∧
    commit (fun _ => 0) [patch 0 7, patch 1 8] 0 = 7 := by decide

def invoke (k : Nat) (_ : List Nat) (s : Nat) : Nat × List Nat × Sum Nat Nat :=
  (s,[k],.inr k)
def tick : Op Nat Nat Nat Bool := fun s => (s+1,[5],.inr false)

theorem call :
    dispatch (fun s => (s,[0],s)) [step 2] invoke 3 = (4,[0,2,3],.inr 3) ∧
    dispatch (fun s => (s,[0],s)) [step 2] invoke 3 ≠ (4,[0,2,4],.inr 4) ∧
    dispatch (fun s => (s,[0],s)) [step 2 true] invoke 3 = (4,[0,2],.inl 2) ∧
    short true tick tick 0 = (1,[5],.inr false) ∧
    short true tick tick 0 ≠ short false tick tick 0 := by decide

end Practical.Seq.Checks
