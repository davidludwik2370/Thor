import P3GeneralQueryLimits

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def qt_query_poly : Files := [("main.thor",include_str "fixtures/query-poly/main.thor")]
def qt_query_owned : Files := [("main.thor",include_str "fixtures/query-owned/main.thor")]
def qt_query_scoped : Files := [("main.thor",include_str "fixtures/query-scoped/main.thor")]
def qt_where_set : Files := [("main.thor",include_str "fixtures/where-set/main.thor")]
def qt_where_membership : Files := [("main.thor",include_str "fixtures/where-membership/main.thor")]

theorem querySpecialization :
    Obligations qt_query_poly (printed ["16 true"]) ∧
    queryStop qt_query_poly "[int, bool]" "[bool]" ∧
    queryStop qt_query_poly "[int, bool]" "[int]" ∧
    queryStop qt_query_poly "keep(mark(99), twice)" "keep(mark(99), flip)" := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    ?_,
    ?_,
    ?_⟩ <;> decide +kernel

theorem queryOwnedReturn :
    Obligations qt_query_owned (printed ["tag=4"]) ∧
    Obligations qt_query_scoped (printed ["tag=5"]) ∧
    queryStop qt_query_owned "v: Label = forward(4)\n    defer delete(v)" "v ~: Label = forward(4)" ∧
    queryStop qt_query_scoped "v ~:> forward(len(n))" "v ~: string = forward(len(n))" ∧
    queryStop qt_query_owned "forward(99)" "forward(false)" := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    ?_,
    ?_,
    ?_⟩ <;> decide +kernel

theorem constraintAndLookup :
    Obligations qt_where_membership (printed ["true false"]) ∧
    Obligations qt_where_set (printed ["true false"]) ∧
    queryStop qt_where_set "1..=3" "1..<3" ∧
    queryStop qt_where_membership "1..=3" "1..<3" := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    ?_,
    ?_⟩ <;> decide +kernel

end Production.Standard.General.Reference.Surface.Tests
