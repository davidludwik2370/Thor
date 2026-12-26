import P3GeneralPackCases
import P3GatherProofs

namespace Production.Standard.General.Resolved.Core
open PartC Calls.Gather
set_option autoImplicit false

-- The image used at completion has unique keys, and every key's lookup
-- before serialization agrees with searching for its final emitted value.
theorem imageResult {items rows} (hit : items.mapM (tableRow .pairs) = some rows) :
    let entries := appendRows (some .pairs) [] rows
    storageImage (some .pairs) items = some (image (some .pairs) entries) ∧
    entries.Pairwise (fun a b => a.1 ≠ b.1) ∧
    ∀ k, entries.lookup k = latest k none rows := by
  refine ⟨by simp [storageImage,hit],noDuplicates rfl (by simp) _,?_⟩
  exact lookupLast rfl [] rows

end Production.Standard.General.Resolved.Core

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def gather_map : Files := [("main.thor",include_str "fixtures/gather-map/main.thor")]
def table_order : Files := [("main.thor",include_str "fixtures/table-order/main.thor")]
def table_views : Files := [("main.thor",include_str "fixtures/table-views/main.thor")]
def table_empty : Files := [("main.thor",include_str "fixtures/table-empty/main.thor")]
def table_keys : Files := [("main.thor",include_str "fixtures/table-keys/main.thor")]
def keyed : Files := [("main.thor",include_str "fixtures/keyed/main.thor")]

theorem keyEffects :
    Obligations gather_map (printed ["25"]) ∧
    Obligations table_order (printed ["4","10","4","12","1","13","2 12 0 true false"]) ∧
    Obligations table_views (printed ["1 2 true true true 8"]) := by
  refine ⟨fromFiles (n := 2200) ?_ ?_ ?_,fromFiles (n := 2200) ?_ ?_ ?_,
    fromFiles (n := 2200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem keyResults :
    Obligations table_empty (printed ["0 0 false 0 false"]) ∧
    Obligations table_keys (printed ["4 1 0 true 4"]) ∧
    Obligations keyed (printed ["2","true","true","1","10","0","11","1","12","2","12","0","true","1"]) := by
  refine ⟨fromFiles (n := 2200) ?_ ?_ ?_,fromFiles (n := 2200) ?_ ?_ ?_,
    fromFiles (n := 2200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem keyKinds :
    (openMain (withBody "a ~:= map[int]int{i=true for i in 1..<1}; fmt.println(len(a))")).isSome = false ∧
    (openMain (withBody "a ~:= map[int]int{true=i for i in 1..<1}; fmt.println(len(a))")).isSome = false ∧
    (openMain (withBody "a ~:= map[int]int{i=i for i in 0..<2}; fmt.println(a[false])")).isSome = false ∧
    (openMain (withBody "a ~:= set[int]{i for i in 0..<2}; fmt.println(a[0])")).isSome = false ∧
    (openMain (withBody "a ~:= map[int]int{i=i for i in 0..<2}; fmt.println(a[:])")).isSome = false ∧
    (openMain (withBody "a ~:= map[int]int{i=i for i in 0..<2}; fmt.println(a[0])")).isSome = true := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
