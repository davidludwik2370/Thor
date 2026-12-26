import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000

def ow_moving : Files := [("main.thor",include_str "fixtures/owncall-moving/main.thor")]
def ow_from_input : Files := [("main.thor",include_str "fixtures/owncall-from_input/main.thor")]
def ow_pure : Files := [("main.thor",include_str "fixtures/owncall-pure/main.thor")]
def ow_branch : Files := [("main.thor",include_str "fixtures/owncall-branch/main.thor")]
def ow_forward : Files := [("main.thor",include_str "fixtures/owncall-forward/main.thor")]
def ow_pforward : Files := [("main.thor",include_str "fixtures/owncall-pforward/main.thor")]
def ow_named : Files := [("main.thor",include_str "fixtures/owncall-named/main.thor")]
def ow_mut : Files := [("main.thor",include_str "fixtures/owncall-mut/main.thor")]
def ow_explicit : Files := [("main.thor",include_str "fixtures/owncall-explicit/main.thor")]
def ow_conditional : Files := [("main.thor",include_str "fixtures/owncall-conditional/main.thor")]
def ow_terminal : Files := [("main.thor",include_str "fixtures/owncall-terminal/main.thor")]
def ow_pack : Files := [("main.thor",include_str "fixtures/owncall-pack/main.thor")]
def ow_implicit : Files := [("main.thor",include_str "fixtures/owncall-implicit/main.thor")]
def ow_drop : Files := [("main.thor",include_str "fixtures/owncall-drop/main.thor")]
def ow_again : Files := [("main.thor",include_str "fixtures/owncall-again/main.thor")]
def ow_from_scoped : Files := [("main.thor",include_str "fixtures/owncall-from_scoped/main.thor")]
def ow_literal : Files := [("main.thor",include_str "fixtures/owncall-literal/main.thor")]
def ow_maker : Files := [("main.thor",include_str "fixtures/owncall-maker/main.thor")]
def ow_skip : Files := [("main.thor",include_str "fixtures/owncall-skip/main.thor")]
def ow_locked : Files := [("main.thor",include_str "fixtures/owncall-locked/main.thor")]
def ow_pick : Files := [("main.thor",include_str "fixtures/owncall-pick/main.thor")]
def ow_before : Files := [("main.thor",include_str "fixtures/owncall-before/main.thor")]
def ow_after : Files := [("main.thor",include_str "fixtures/owncall-after/main.thor")]
def ow_later : Files := [("main.thor",include_str "fixtures/owncall-later/main.thor")]
def ow_debt : Files := [("main.thor",include_str "fixtures/owncall-debt/main.thor")]
def ow_cycle : Files := [("main.thor",include_str "fixtures/owncall-cycle/main.thor")]
def ow_both : Files := [("main.thor",include_str "fixtures/owncall-both/main.thor")]

theorem ownedDirect :
    Obligations ow_terminal (printed ["[0, 0, 0]"]) ∧
    Obligations ow_literal (printed ["[3, 2, 1]"]) ∧
    Obligations ow_implicit (printed ["[0, 0, 0]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedClone :
    Obligations ow_from_input (printed ["[10, 4] [2, 3, 4]"]) ∧
    Obligations ow_mut (printed ["[10, 4] [2, 3, 4]"]) ∧
    Obligations ow_explicit (printed ["[10, 4] [2, 3, 4]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedForward :
    Obligations ow_pure (printed ["[10, 4] [2, 3, 4]"]) ∧
    Obligations ow_pforward (printed ["[10, 4] [2, 3, 4]"]) ∧
    Obligations ow_forward (printed ["[10, 4] [2, 3, 4]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedRecursive :
    Obligations ow_cycle (printed ["[10, 4] [2, 3, 4]"]) ∧
    Obligations ow_again (printed ["[10, 4] [2, 3, 4]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedEarly :
    Obligations ow_branch (printed ["[9, 3, 4] [2, 3, 4]"]) ∧
    Obligations ow_before (printed ["[7] []"]) ∧
    Obligations ow_moving (printed ["7","[4, 8]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedChoice :
    Obligations ow_conditional (printed ["[9, 3, 4] [2, 3, 4]"]) ∧
    Obligations ow_after (printed ["[7] []"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedThroughLocal :
    Obligations ow_maker (printed ["[0, 0, 0]"]) ∧
    Obligations ow_named (printed ["[9, 11, 4] [2, 3, 4]"]) ∧
    Obligations ow_debt (printed ["[9, 11, 4] [2, 3, 4]"]) ∧
    Obligations ow_both (printed ["[9, 11, 4] [2, 3, 4]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedBatch :
    Obligations ow_pack (printed ["[4, 0] 4 [1, 9]"]) ∧
    Obligations ow_locked (printed ["[0, 0] [0]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedDiscard :
    Obligations ow_skip (printed ["1","2","3","[7] [0, 0]"]) ∧
    Obligations ow_pick (printed ["[4] [0, 0]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem ownedOrder :
    Obligations ow_later (printed ["[42, 5] 6 [42, 5]"]) ∧
    Obligations ow_from_scoped (printed ["[18, 0] [17, 0]"]) ∧
    Obligations ow_drop (printed ["0","1","2"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
