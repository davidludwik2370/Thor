import P3GeneralPackCases
import P3PackageCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 125000000

def sf_shallow : Files := [("main.thor",include_str "fixtures/slicefield-shallow/main.thor")]
def sf_frozen : Files := [("main.thor",include_str "fixtures/slicefield-frozen/main.thor")]
def sf_replace : Files := [("main.thor",include_str "fixtures/slicefield-replace/main.thor")]
def sf_nested : Files := [("main.thor",include_str "fixtures/slicefield-nested/main.thor")]
def sf_assoc : Files := [("main.thor",include_str "fixtures/slicefield-assoc/main.thor")]
def sf_reslot : Files := [("main.thor",include_str "fixtures/slicefield-reslot/main.thor")]
def sf_rebuilt : Files := [("main.thor",include_str "fixtures/slicefield-rebuilt/main.thor")]
def sf_snapshot : Files := [("main.thor",include_str "fixtures/slicefield-snapshot/main.thor")]
def sf_rebind : Files := [("main.thor",include_str "fixtures/slicefield-rebind/main.thor")]
def sf_arrsealed : Files := [("main.thor",include_str "fixtures/slicefield-arrsealed/main.thor")]
def sf_trace : Files := [("main.thor",include_str "fixtures/slicefield-trace/main.thor")]

theorem fieldHeaders :
    Obligations sf_shallow (printed ["Row{count = 1, items = [23, 7]}","Row{count = 7, items = [23, 7]}","[5, 23, 7]"]) ∧
    Obligations sf_assoc (printed ["Bag{ok = false, data = [3, 5], pinned = true}","Bag{ok = false, data = [], pinned = false}"]) ∧
    Obligations sf_nested (printed ["Pair{first = Row{count = 1, items = [6, 7]}, second = Row{count = 2, items = [8, 14]}}","Pair{first = Row{count = 12, items = [6, 7]}, second = Row{count = 2, items = [8, 14]}}"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem fieldCopies :
    Obligations sf_frozen (printed ["Row{count = 7, items = [9, 7]}","1"]) ∧
    Obligations sf_rebuilt (printed ["Row{count = 7, items = [3, 4]}"]) ∧
    Obligations sf_arrsealed (printed ["Row{count = 9, items = [3, 7]}","[Row{count = 1, items = [3, 7]}, Row{count = 2, items = [7]}]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem fieldWrites :
    Obligations sf_replace (printed ["Row{count = 7, items = [12, 9]}","[5, 6, 7]","[12, 9]"]) ∧
    Obligations sf_reslot (printed ["Pair{left = Row{count = 4, items = [222, 12]}, right = Row{count = 2, items = [222, 12]}}","Pair{left = Row{count = 1, items = [9, 10]}, right = Row{count = 2, items = [222, 12]}}"]) ∧
    Obligations sf_rebind (printed ["[11, 44]","[33, 22]","Row{count = 101, items = [33, 22]}","Row{count = 102, items = [11, 44]}"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem fieldReturns :
    Obligations sf_snapshot (printed ["Row{count = 31, items = [42, 2]}","Row{count = 17, items = [42, 2]}"]) ∧
    Obligations sf_trace (printed ["Row{count = 2, items = [2, 88]}","[1, 2, 88]"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- Replace actual expressions in the accepted sources. Failure here
-- means no successful reading. The command tests also check the cause
-- and both source spans in the compiler's diagnostic.
def fieldChange (files : Files) (before after : String) : Files :=
  files.map fun (name,text) => (name,Packages.Tests.substitute text before after)

theorem protectedCopies :
    (openMain (fieldChange sf_frozen "a[1] = 9" "cp.items[0] = 9")).isSome = false ∧
    (openMain (fieldChange sf_reslot "cp.left.items[0] = 222" "cp.right.items[0] = 222")).isSome = false ∧
    (openMain (fieldChange sf_arrsealed "a[1] = 7" "cp.items[1] = 7")).isSome = false ∧
    (openMain (fieldChange sf_rebuilt "cp.count = 7" "cp.items[1] = 7")).isSome = false ∧
    (openMain (fieldChange (fieldChange sf_replace "b := [2]int{8,9}" "old := cp\n b := [2]int{8,9}") "cp.items[0] = 12" "old.items[0] = 12")).isSome = false := by
  decide +kernel

-- Treating the header as a deep clone or overwriting the wrong
-- sibling changes the answer even though all programs still form.
theorem fieldObservations :
    execution sf_shallow = some (printed ["Row{count = 1, items = [23, 7]}","Row{count = 7, items = [23, 7]}","[5, 23, 7]"]) ∧
    execution sf_shallow ≠ some (printed ["Row{count = 1, items = [6, 7]}","Row{count = 7, items = [23, 7]}","[5, 23, 7]"]) ∧
    execution sf_rebind = some (printed ["[11, 44]","[33, 22]","Row{count = 101, items = [33, 22]}","Row{count = 102, items = [11, 44]}"]) ∧
    execution sf_rebind ≠ some (printed ["[11, 12]","[33, 22]","Row{count = 101, items = [33, 22]}","Row{count = 102, items = [11, 44]}"]) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
