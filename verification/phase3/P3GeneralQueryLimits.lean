import P3GeneralQueryCases
import P3GeneralFieldCases

namespace Production.Standard.General.Reference.Surface.Tests
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

-- Absence of an accepted project here is not a rejection theorem.
-- Ensure that the mutation matched real source bytes in every case.
def queryStop (fs : Files) (x y : String) : Bool :=
  let changed := fieldChange fs x y
  changed != fs && (openMain changed).isNone

theorem invalidQueriedCall :
    queryStop qt_query "choose(mark(91), mark(92))" "choose(mark(91), false)" ∧
    queryStop qt_query "choose(mark(91), mark(92))" "choose(mark(91))" ∧
    queryStop qt_query_named "pair(probe(1))" "main()" ∧
    queryStop qt_query_route "x=probe(9)" "y=probe(9)" ∧
    queryStop qt_query_fill "put(probe(9))" "put()" ∧
    queryStop qt_query_named "ti.result_type_of" "ti.unknown" := by
  decide +kernel

theorem invalidQueryResult :
    queryStop qt_query_named "value: int, valid: bool" "value: int, value: bool" ∧
    queryStop qt_query_slots "value.v1" "value.valid" ∧
    queryStop qt_query_unseen "    return x\n}\nmain" "    return false\n}\nmain" ∧
    queryStop qt_query_indirect "probe(1)" "false" ∧
    queryStop qt_query_callback "cb(probe(2))" "cb()" := by
  decide +kernel

theorem queryLinks :
    queryStop qt_query_linked "[Allowed, bool]" "[bool]" ∧
    queryStop qt_query_chain "first(9)" "second(9)" := by
  decide +kernel

theorem queryScope :
    queryStop qt_query_inline "value: ti.result_type_of(pair(probe(n)))" "R :: ti.result_type_of(pair(probe(n)))\n    value: R" ∧
    queryStop qt_query_callback "v: ti.result_type_of(cb(probe(2)))" "R :: ti.result_type_of(cb(probe(2)))\n    v: R" ∧
    queryStop qt_query_indirect "v: ti.result_type_of(choose()(probe(1)))" "R :: ti.result_type_of(choose()(probe(1)))\n    v: R" ∧
    queryStop qt_query_inline "n := 2" "ti := 2\n    n := ti" := by
  decide +kernel

theorem whereBoundary :
    queryStop qt_where_value "choose(6)" "choose(4)" ∧
    queryStop qt_where_range "..=limit" "..<limit" ∧
    queryStop qt_where_pair "choose(3)" "choose(4)" ∧
    queryStop qt_where_both "choose(9, 2)" "choose(9, 5)" := by
  decide +kernel

theorem whereIdentity :
    queryStop qt_where_combined "[Alias, bool]" "[bool]" ∧
    queryStop qt_where_distinct "Kind, bool" "int, bool" ∧
    queryStop qt_where_value "[3, limit]" "[3, missing]" ∧
    queryStop qt_where_pair "[4, 5]" "[4, unknown]" := by
  decide +kernel

-- A callee used only to form a type still needs its selected
-- instantiation checked. Do not insert an executable call to check it.
def onlyType (fs : Files) : Bool := Id.run do
  let i := input fs .build
  let some hs := table host i | return false
  let some h := hs.lookup "main" | return false
  return h.queryRoots.any fun k => !k.2.isEmpty

theorem reachableTypeDependency :
    onlyType qt_query_unseen ∧ onlyType qt_query_linked ∧
    (Compare.fresh qt_query_unseen != some (printed ["91","92","9"])) ∧
    (Compare.fresh qt_query_indirect != some (printed ["92","91","5"])) ∧
    (Compare.fresh qt_query_named != some (printed ["true 6"])) := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Tests
