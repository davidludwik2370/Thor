import P3GeneralReplayChecks
import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def qt_query : Files := [("main.thor",include_str "fixtures/query/main.thor")]
def qt_query_named : Files := [("main.thor",include_str "fixtures/query-named/main.thor")]
def qt_query_slots : Files := [("main.thor",include_str "fixtures/query-slots/main.thor")]
def qt_query_local : Files := [("main.thor",include_str "fixtures/query-local/main.thor")]
def qt_query_inline : Files := [("main.thor",include_str "fixtures/query-inline/main.thor")]
def qt_query_indirect : Files := [("main.thor",include_str "fixtures/query-indirect/main.thor")]
def qt_query_callback : Files := [("main.thor",include_str "fixtures/query-callback/main.thor")]
def qt_query_linked : Files := [("calls.thor",include_str "fixtures/query-linked/calls.thor"),
    ("main.thor",include_str "fixtures/query-linked/main.thor"),
    ("select.thor",include_str "fixtures/query-linked/select.thor")]
def qt_query_route : Files := [("main.thor",include_str "fixtures/query-route/main.thor")]
def qt_query_fill : Files := [("main.thor",include_str "fixtures/query-fill/main.thor")]
def qt_query_unseen : Files := [("main.thor",include_str "fixtures/query-unseen/main.thor")]
def qt_where_value : Files := [("main.thor",include_str "fixtures/where-value/main.thor")]
def qt_where_range : Files := [("main.thor",include_str "fixtures/where-range/main.thor")]
def qt_where_pair : Files := [("main.thor",include_str "fixtures/where-pair/main.thor")]
def qt_where_both : Files := [("main.thor",include_str "fixtures/where-both/main.thor")]
def qt_query_parameter : Files := [("main.thor",include_str "fixtures/query-parameter/main.thor")]
def qt_where_combined : Files := [("main.thor",include_str "fixtures/where-combined/main.thor")]
def qt_where_distinct : Files := [("main.thor",include_str "fixtures/where-distinct/main.thor")]
def qt_query_chain : Files := [("main.thor",include_str "fixtures/query-chain/main.thor")]

theorem queryUnevaluated :
    Obligations qt_query (printed ["7","1","2","93","3"]) ∧
    Obligations qt_query_unseen (printed ["9"]) ∧
    Obligations qt_query_linked (printed ["8"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem queryNames :
    Obligations qt_query_named (printed ["6 true"]) ∧
    Obligations qt_query_slots (printed ["6 true"]) ∧
    Obligations qt_query_local (printed ["6 true"]) ∧
    Obligations qt_query_inline (printed ["7 false"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem queryProcedures :
    Obligations qt_query_indirect (printed ["5"]) ∧
    Obligations qt_query_callback (printed ["5"]) ∧
    Obligations qt_query_parameter (printed ["5"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem queryDependencies :
    Obligations qt_query_fill (printed ["8"]) ∧
    Obligations qt_query_route (printed ["8"]) ∧
    Obligations qt_query_chain (printed ["11"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem whereValues :
    Obligations qt_where_value (printed ["3 6"]) ∧
    Obligations qt_where_range (printed ["3 6"]) ∧
    Obligations qt_where_pair (printed ["3 6"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem whereTypeAndValue :
    Obligations qt_where_both (printed ["9"]) ∧
    Obligations qt_where_combined (printed ["9"]) ∧
    Obligations qt_where_distinct (printed ["9"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- Require both readers to succeed, not merely two identical options.
theorem queryAgreement :
    Compare.same (Compare.priorReplay qt_query) (Compare.fresh qt_query) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
