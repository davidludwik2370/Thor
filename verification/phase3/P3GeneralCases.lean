import P3GeneralReuse

namespace Production.Standard.General.Tests
open PartC Vetting
set_option autoImplicit false

-- Add a hidden clock bit to *any* program. It changes the state type,
-- entry predicate and transition relation, without changing what vet
-- is allowed to report or the program's observable behavior.
def clock (s : Source) : Source where
  State := s.State × Bool
  heap q := s.heap q.1
  initial q := s.initial q.1 ∧ q.2 = false
  step q site act r := s.step q.1 site act r.1 ∧ r.2 = !q.2

theorem erase {s q path} (seen : Vetting.Reach (clock s) q path) :
    Vetting.Reach s q.1 path := by
  induction seen with
  | start yes => exact .start yes.1
  | next _ step legal ih => exact .next ih step.1 legal

theorem insert {s q path} (seen : Vetting.Reach s q path) :
    ∃ flag, Vetting.Reach (clock s) (q,flag) path := by
  induction seen with
  | start yes => exact ⟨false,.start ⟨yes,rfl⟩⟩
  | next _ step legal ih =>
    obtain ⟨flag,prev⟩ := ih
    exact ⟨!flag,.next prev ⟨step,rfl⟩ legal⟩

theorem clocks (s : Source) : Accesses s (clock s) := by
  constructor
  · exact ⟨fun ⟨q,yes⟩ => ⟨(q,false),yes,rfl⟩,fun ⟨x,yes⟩ => ⟨x.1,yes.1⟩⟩
  · intro path pos heap op
    constructor
    · rintro ⟨q,r,reach,atHeap,step⟩
      obtain ⟨flag,seen⟩ := insert reach
      exact ⟨(q,flag),(r,!flag),seen,atHeap,step,rfl⟩
    · rintro ⟨q,r,reach,atHeap,step⟩
      exact ⟨q.1,r.1,erase reach,atHeap,step.1⟩

theorem reusable (b : Behavior) {tools a x c opt}
    (ok : Primary.Duty tools a x c opt (.valid b)) :
    Primary.Duty tools a x c opt (.valid {b with memory := clock b.memory}) :=
  (Related.valid ⟨rfl,clocks _⟩).duty ok

-- Control-only changes are harmless. Discarding a single attempted
-- operation at the same entry is observable, even if execution blocks.
def edge (pos : Site) (a : Access) : Source :=
  {Reference.emptyMain with step := fun _ p op _ => p = some pos ∧ op = some a}

theorem notErased (pos : Site) (a : Access) : ¬Accesses Reference.emptyMain (edge pos a) := by
  intro same
  have seen : attempted (edge pos a) [] (some pos) ⟨Literal.initial,1⟩ a :=
    ⟨(),(),.start trivial,rfl,rfl,rfl⟩
  obtain ⟨_,_,_,_,no⟩ := (same.operations _ _ _ _).mpr seen
  exact no

theorem wrongLocation (p q : Site) (diff : p ≠ q) :
    ¬Accesses (edge p (.indirect none)) (edge q (.indirect none)) := by
  intro same
  have seen : attempted (edge p (.indirect none)) [] (some p) ⟨Literal.initial,1⟩ (.indirect none) :=
    ⟨(),(),.start trivial,rfl,rfl,rfl⟩
  obtain ⟨_,_,_,_,step⟩ := (same.operations _ _ _ _).mp seen
  exact diff (Option.some.inj step.1)

example (opts : Options) (why : Cause) :
    ¬Corresponds (some (opts,.invalid why [])) (some (opts,.invalid why [why])) := by
  intro matchResult
  cases matchResult with | decided _ h => cases h

example (opts : Options) (b : Behavior) : ¬Corresponds (some (opts,.valid b)) none := by
  intro missing
  cases missing

example (b : Behavior) (old : b.host []) :
    ¬ Equivalent b {b with host := fun _ => False} := by
  intro same
  have different := congrArg Behavior.host same.meaning
  exact (congrFun different []).mp old

end Production.Standard.General.Tests
