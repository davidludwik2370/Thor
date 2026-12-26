import P3GeneralSpreadCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000



def spreadRejected (fs : Files) (before after : String) : Bool :=
  let changed := fieldChange fs before after
  changed != fs && (openMain changed).isNone

theorem spreadStatic :
    spreadRejected sp_flat "..row" "..len(row)" ∧
    spreadRejected sp_map "..m" "..m[1]" ∧
    spreadRejected sp_map "map[int]int{..m for _ in 0..<3}" "[..m for _ in 0..<3]" ∧
    spreadRejected sp_set "set[int]{..tags for _ in 1..=2}" "[..tags for _ in 1..=2]" ∧
    spreadRejected sp_set "set[int]{..tags" "map[int]int{..tags" ∧
    spreadRejected sp_unique "set[int]{..row" "map[int]int{..row" ∧
    spreadRejected sp_flat "len(row)>0" "len(row)" ∧
    spreadRejected sp_locked "fmt.println(flat)" "rows[0][0] = 3; fmt.println(flat)" ∧
    spreadRejected sp_flat "..row" "..nonexistent" := by
  decide +kernel

theorem spreadUnresolved :
    spreadRejected sp_simple "flat :: [i for i in 1..=3]" "n := 3; flat :: [i for i in 1..=n]" ∧
    spreadRejected sp_ordinary "b :: 6" "b :: k+1" ∧
    spreadRejected sp_late "last :: 3" "last :: len(flat)" ∧
    spreadRejected sp_simple "1..=3" "1..=true" ∧
    spreadRejected sp_shadow "limit :: 3" "limit :: limit" ∧
    spreadRejected sp_simple "flat :: [i" "j := 2; flat :: [j" := by
  decide +kernel

def earlierFlatten : Files := [("main.thor",include_str "fixtures/flatten/main.thor")]

theorem spreadEarlier :
    Obligations earlierFlatten (printed ["[2, 3, 2, 3]","2","20","0"]) ∧
    Compare.matchesBoth earlierFlatten := by
  refine ⟨fromFiles (n := 3200) ?_ ?_ ?_,?_⟩ <;> decide +kernel

def expiredRow : Files := fieldChange sp_flat
  "rows := [][]int{{1,2},{},{2,3}}"
  "rows := make([][]int, 1); rows[0] = make([]int, 1); saved := rows[0]; delete(saved)"

-- Reading the length of a detached header succeeds. Copying the row
-- for the result is the first operation that needs its payload.
theorem spreadLifetime :
    ∃ m : Main, openMain expiredRow = some m ∧
      (∃ path, Vetting.Failure (Flow.memory m.project.machine) path) ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine) := by
  have bad : (openMain expiredRow).bind (fun m => Flow.violation 1800 (start m) []) =
      some [("/p/main.thor",61,77),("/p/main.thor",89,103),("/p/main.thor",79,86),
        ("/p/main.thor",114,121),("/p/main.thor",123,136),("/p/main.thor",149,186),
        ("/p/main.thor",150,155)] := by decide +kernel
  obtain ⟨m,built,path⟩ := Option.bind_eq_some_iff.mp bad
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered path
  exact ⟨m,built,⟨_,failAt⟩,fun ok => Vetting.incompatible ok failAt⟩

theorem spreadSkipsRead :
    (Compare.fresh (fieldChange expiredRow ">0" "<0")).isSome := by
  decide +kernel

theorem spreadTraces :
    Compare.fresh sp_snapshot ≠ some (printed ["[3, 3, 3, 3, 3, 3]","3"]) ∧
    Compare.fresh sp_mutate ≠ some (printed ["[2, 3, 1, 3]"]) ∧
    Compare.fresh sp_guard ≠ some (printed ["0","0","0"]) ∧
    Compare.fresh sp_once ≠ some (printed ["0","1","2","10","12","[1, 2, 2, 3]"]) ∧
    Compare.fresh sp_merge ≠ some (printed ["7","3"]) ∧
    Compare.fresh sp_dynamic ≠ some (printed ["3","2"]) ∧
    Compare.fresh sp_reserve ≠ some (printed ["[0, 5, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0]"]) := by
  decide +kernel

-- A slice cut of the loop binding and the corresponding indexed cut
-- select the same subrange. Retain this valid program even while the
-- production type query tries to cut a constant placeholder.
def sp_cut : Files := fieldChange sp_base "..rows[i][-1:] for row,i" "..row[-1:] for row"
def sp_full : Files := fieldChange sp_cut "row[-1:]" "row[:]"
def sp_lower : Files := fieldChange sp_cut "row[-1:]" "row[0:1]"

theorem spreadCuts :
    Obligations sp_cut (printed ["[2, 3]"]) ∧
    Obligations sp_full (printed ["[1, 2, 2, 3]"]) ∧
    Obligations sp_lower (printed ["[1, 2]"]) := by
  refine ⟨fromFiles (n := 2100) ?_ ?_ ?_,fromFiles (n := 2100) ?_ ?_ ?_,
    fromFiles (n := 2100) ?_ ?_ ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
