import P3IterationProofs

namespace Production.Standard.Calls.Iteration
open PartC Flow Production.Standard.Calls.Decision
set_option autoImplicit false
set_option maxHeartbeats 1800000

-- The private source counter starts at zero. After every actual visit
-- its successor is still a nonnegative signed machine index.
theorem successor (x n : BitVec 64) (started : 0 ≤ x.toInt) (reached : x.slt n = true) :
    0 ≤ (x+1).toInt ∧ (x+1).toInt ≤ n.toInt := by
  rw [increment x n reached, BitVec.slt_iff_toInt_lt] at *
  omega

-- State both projections of one check. Neither a new element binding
-- nor a dereference has happened on this path. Wide indices need no
-- machine steps. In the other case the trap is the next transition.
theorem observations (fs : Package) (f : Frame) (saved : List Frame) (outer : List Scope)
    (cursor ty : Site) (bits : Nat) (x : BitVec 64) (h : Heap)
    (more : List Step) (read : f.cells.lookup cursor = some (.number x)) :
    let fromCheck := atCode f saved outer (gate cursor ty bits ++ more) []
    let next := if x.toInt < (2^bits : Nat) then atCode f saved outer more []
                else checked f saved outer ty more false
    Steps (motion (machine fs)) (h,fromCheck) [] (h,next) ∧
      (∀ before, Vetting.Reach (memory (machine fs)) (h,fromCheck) before →
        ∃ extra, Vetting.Reach (memory (machine fs)) (h,next) (before ++ extra)) ∧
      (¬ x.toInt < (2^bits : Nat) → next? fs next = some (.stop (.trapped ty overflow))) := by
  intro fromCheck next
  have walk : Quiet fs fromCheck next := by
    by_cases fit : bits < 63
    · have path := beforeBinding outer fs f saved more cursor ty bits fit x read
      unfold next
      split
      · rename_i yes
        rw [decide_eq_true yes] at path
        exact .transit path (proceed outer fs f saved ty more)
      · rename_i no
        rw [decide_eq_false no] at path
        exact path
    · have yes := wide bits (by omega) x
      unfold next fromCheck
      rw [ite_eq_left yes,gate,ite_eq_right fit]
      exact .same _
  refine ⟨walk.runtime h,walk.reachable h,?_⟩
  intro no
  unfold next
  rw [ite_eq_right no]
  exact halted outer fs f saved ty more

end Production.Standard.Calls.Iteration
