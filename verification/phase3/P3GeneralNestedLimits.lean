import P3GeneralNestedCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000



def nestedRejected (fs : Files) (before after : String) : Bool :=
  let changed := fieldChange fs before after
  changed != fs && (openMain changed).isNone

theorem nestedStatic :
    nestedRejected nk_locked "fmt.println(rows[-1][-1])" "rows[0] = rows[2]; fmt.println(rows[0][0])" ∧
    nestedRejected nk_locked "fmt.println(rows[-1][-1])" "rows[0][0] = 5; fmt.println(rows[0][0])" ∧
    nestedRejected nk_literal "fmt.println(len(rows))" "locked :> rows; locked[0][0] = 5; fmt.println(len(rows))" ∧
    nestedRejected nk_literal "rows := [][]int{{1, 2}, {}, {2, 3}}" "rows := [][]int{{true}, {}, {2, 3}}" ∧
    nestedRejected nk_replace "rows[0] = rows[1]" "rows[0] = rows[1][0]" ∧
    nestedRejected nk_replace "rows[0] = rows[1]" "rows[0] = rows" ∧
    nestedRejected nk_triple "grid[-1][0][0] += 2" "grid[-1] = grid[0][1]" ∧
    nestedRejected nk_empty "fmt.println(len(rows))" "fmt.println(rows[false])" ∧
    nestedRejected nk_alloc "rows[0] = make([]int, 3)" "rows[0] = make([]bool, 3)" ∧
    nestedRejected nk_write "rows := [][]int{{1, 2}, {3, 4}}" "rows :> [][]int{{1, 2}, {3, 4}}" ∧
    nestedRejected nk_byref "rows := make([][]int, 2)" "rows :> make([][]int, 2)" ∧
    nestedRejected nk_scoped "rows ~:= make([][]int, 2)" "rows ~:= make([][]int, true)" := by
  decide +kernel

-- Distinguish an unavailable source rule from a reached bad access.
def rowFault (fs : Files) : Option (List Site) :=
  (openMain fs).bind fun m => Flow.violation 1800 (start m) []

theorem rowUnsound {fs : Files} (bad : (rowFault fs).isSome) :
    ∃ m : Main, openMain fs = some m ∧
      (∃ path, Vetting.Failure (Flow.memory m.project.machine) path) ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine) := by
  obtain ⟨trace,seen⟩ := Option.isSome_iff_exists.mp bad
  obtain ⟨m,built,path⟩ := Option.bind_eq_some_iff.mp seen
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered path
  exact ⟨m,built,⟨trace,failAt⟩,fun ok => Vetting.incompatible ok failAt⟩

-- Expired outer vs inner, duplicate cleanup of aliased elements,
-- stale saved headers, non-owning full cuts, reuse of a replaced slot.
theorem nestedLifetimes :
    (rowFault (fieldChange nk_detached "row[0] = 9" "rows[0][0] = 9")).isSome ∧
    (rowFault (fieldChange nk_detached "row[0] = 9" "delete(row); row[0] = 9")).isSome ∧
    (rowFault (fieldChange nk_moved "delete(rows[0])" "delete(rows[0]); delete(rows[1])")).isSome ∧
    (rowFault (fieldChange nk_moved "fmt.println(len(rows[0]))" "fmt.println(saved[0])")).isSome ∧
    (rowFault (fieldChange nk_alloc "rows[0][0] = 5" "delete(rows[0]); rows[0][0] = 5")).isSome ∧
    (rowFault (fieldChange nk_alloc "rows[0][0] = 5" "copy := rows[0][:]; delete(copy); rows[0][0] = 5")).isSome ∧
    (rowFault (fieldChange nk_alloc "rows[0][0] = 5" "copy := rows[0]; delete(rows[0]); rows[0] = make([]int, 2); copy[0] = 5")).isSome := by
  decide +kernel

theorem nestedTraceLimits :
    Compare.fresh nk_mutate ≠ some (printed ["1","3"]) ∧
    Compare.fresh nk_replace ≠ some (printed ["9","9"]) ∧
    Compare.fresh nk_capture ≠ some (printed ["4","3","2","1","3"]) ∧
    Compare.fresh nk_place ≠ some (printed ["1","0","3"]) ∧
    Compare.fresh nk_scoped ≠ some (printed ["2","2"]) ∧
    Compare.fresh nk_triple ≠ some (printed ["2","7"]) := by
  decide +kernel

theorem runDirectiveLimits :
    let hash := Calls.Node.mk "#" ("p",4,5) []
    let run := Calls.Node.mk "run" ("p",5,8) []
    let group := fun xs => Calls.Node.mk "(" ("p",3,9) xs
    Ownership.hasRunDirective 5 [group [hash,run]] ∧
    !Ownership.hasRunDirective 5 [group [run]] ∧
    !Ownership.hasRunDirective 5 [group [hash],run] ∧
    !Ownership.hasRunDirective 5 [group [hash,.mk "run" ("p",6,9) []]] := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
