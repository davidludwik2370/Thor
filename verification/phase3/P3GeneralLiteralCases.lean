import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000

def sl_shared : Files := [("main.thor",include_str "fixtures/slicelit-shared/main.thor")]
def sl_order : Files := [("main.thor",include_str "fixtures/slicelit-order/main.thor")]
def sl_storage : Files := [("main.thor",include_str "fixtures/slicelit-storage/main.thor")]
def sl_static : Files := [("main.thor",include_str "fixtures/slicelit-static/main.thor")]
def sl_alias : Files := [("main.thor",include_str "fixtures/slicelit-alias/main.thor")]
def sl_dynamic : Files := [("main.thor",include_str "fixtures/slicelit-dynamic/main.thor")]
def sl_empty : Files := [("main.thor",include_str "fixtures/slicelit-empty/main.thor")]
def sl_context : Files := [("main.thor",include_str "fixtures/slicelit-context/main.thor")]
def sl_typed : Files := [("main.thor",include_str "fixtures/slicelit-typed/main.thor")]
def sl_recursive : Files := [("main.thor",include_str "fixtures/slicelit-recursive/main.thor")]
def sl_delayed : Files := [("main.thor",include_str "fixtures/slicelit-delayed/main.thor")]
def sl_loop : Files := [("main.thor",include_str "fixtures/slicelit-loop/main.thor")]
def sl_instance : Files := [("main.thor",include_str "fixtures/slicelit-instance/main.thor")]
def sl_returned : Files := [("main.thor",include_str "fixtures/slicelit-returned/main.thor")]
def sl_own : Files := [("main.thor",include_str "fixtures/slicelit-own/main.thor")]
def sl_repay : Files := [("main.thor",include_str "fixtures/slicelit-repay/main.thor")]
def sl_sub : Files := [("main.thor",include_str "fixtures/slicelit-sub/main.thor")]

theorem literalSharing :
    Obligations sl_shared (printed ["[8, 42, 5]",
      "[8, 4, 5]"]) ∧
    Obligations sl_order (printed ["1",
      "2",
      "3",
      "[11, 12, 13]"]) ∧
    Obligations sl_context (printed ["[15, 7]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem literalLocal :
    Obligations sl_storage (printed ["[2, 2, 3]",
      "[2, 2, 3]"]) ∧
    Obligations sl_delayed (printed ["1",
      "1",
      "9",
      "18"]) ∧
    Obligations sl_loop (printed ["10",
      "1",
      "2"]) ∧
    Obligations sl_dynamic (printed ["[0, 1]",
      "[1, 2]",
      "[2, 3]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem literalStatic :
    Obligations sl_static (printed ["[1, 2, 3]",
      "[1, 2, 3]"]) ∧
    Obligations sl_typed (printed ["[11, 7]"]) ∧
    Obligations sl_alias (printed ["6",
      "[2, 3]"]) ∧
    Obligations sl_empty (printed ["0",
      "0"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem literalIdentity :
    Obligations sl_recursive (printed ["4",
      "10",
      "70"]) ∧
    Obligations sl_instance (printed ["[1, 2]",
      "[3, 4]",
      "[1, 2]"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem literalReturns :
    Obligations sl_returned (printed ["7"]) ∧
    Obligations sl_own (printed ["[0, 8]"]) ∧
    Obligations sl_repay (printed ["[0, 27]"]) ∧
    Obligations sl_sub (printed ["[8, 9]",
      "8"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

def sm_length : Files := [("main.thor",include_str "fixtures/seqmake-length/main.thor")]
def sm_lengths : Files := [("main.thor",include_str "fixtures/seqmake-lengths/main.thor")]
def sm_zeros : Files := [("main.thor",include_str "fixtures/seqmake-zeros/main.thor")]
def sm_repeated : Files := [("main.thor",include_str "fixtures/seqmake-repeated/main.thor")]
def sm_branch : Files := [("main.thor",include_str "fixtures/seqmake-branch/main.thor")]

theorem sizedLength :
    Obligations sm_length (printed ["2","[0, 0]","[4, 5]"]) ∧
    Obligations sm_lengths (printed ["[2, 3, 4]"]) ∧
    Obligations sm_zeros (printed ["0","3"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

theorem sizedOrder :
    Obligations sm_repeated (printed ["[1, 0]","[0, 2, 0]","[0, 0, 3, 0]"]) ∧
    Obligations sm_branch (printed ["2","2"]) := by
  refine ⟨fromFiles (n := 4000) ?_ ?_ ?_,
    fromFiles (n := 4000) ?_ ?_ ?_⟩ <;> decide +kernel

-- Checked execution stops at the make itself. The deferred delete has
-- no ticket and is never registered. Do not run a trapping native case.
def sm_negative : Files := [("main.thor","package main\nmain :: proc() {\n    a ~:= make([]int, -1)\n    _ = a\n}\n")]

theorem sizedTrap :
    Obligations sm_negative
      ⟨[],.trapped ("/p/main.thor",40,55) "Invalid slice length for make",Literal.initial⟩ := by
  apply fromFiles (n := 1200) <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
