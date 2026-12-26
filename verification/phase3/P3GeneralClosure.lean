import P3GeneralCore
namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false
abbrev Decl := Declaration Item Operation Abi
abbrev Files := List (List Decl)

-- All syntactically retained direct references must resolve, including
-- in an uncalled body or an untaken runtime branch. Compile-time choice
-- precedes this judgment. An indirect target coming from a caller has
-- a separate validity obligation at the boundary.
mutual
def refs : Expr → List Callee
  | .literal (.callback (some key)) => [key]
  | .literal _ | .name _ | .leave .. | .again .. | .fall .. | .trapAt .. => []
  | .list xs | .primitive _ _ xs | .ret _ xs => refsList xs
  | .gather _ _ _ lo hi _ row => refs lo ++ refs hi ++ refs row
  | .direct _ key xs => key :: refsList xs
  | .callback _ _ f xs => refs f ++ refsList xs
  | .statementSwitch _ arms => armRefs arms
  | .select _ arms absent => armRefs arms ++ refs absent
  | .assign _ lhs rhs | .namedReturn _ lhs rhs => refsList lhs ++ refsList rhs
  | .thenDo a b | .local _ a b | .ensure a b => refs a ++ refs b
  | .conditional a b c | .loop _ a b c => refs a ++ refs b ++ refs c
  | .label _ a => refs a
def refsList : List Expr → List Callee
  | [] => []
  | x::xs => refs x ++ refsList xs
def armRefs : List (Option Expr × Expr) → List Callee
  | [] => []
  | (none,body)::xs => refs body ++ armRefs xs
  | (some test,body)::xs => refs test ++ refs body ++ armRefs xs
end

def required (ds : Files) (root : Callee) :=
  root :: ds.flatten.flatMap fun d => d.head.key :: refs d.body

def connected (ds : Files) (root : Callee) : Bool :=
  (required ds root).all fun key => (Linking.resolve (graph operations ds) key).isSome

-- Absence here is a gap in a proposed *resolved graph*. It is not
-- a diagnosis on raw source, nor a runtime 'unlinked call' failure.
def assembled (ds : Files) (root : Callee) : Option (Project Item) :=
  if connected ds root then some (main ds root) else none

theorem selection {ds root p} (ok : assembled ds root = some p) {key}
    (used : key ∈ required ds root) :
    ∃ d, Linking.candidates (graph operations ds) key = [d] ∧
      d.header.key = key ∧ p.table key = some d.activate := by
  unfold assembled at ok
  split at ok
  · rename_i good
    cases ok
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp good _ used)
    exact ⟨d,Linking.unique.mp hit,(Linking.member hit).2,by
      simp [main,Linking.table,hit]⟩
  · contradiction

theorem child {ds root p} (ok : assembled ds root = some p) {d}
    (inProject : d ∈ ds.flatten) {name} (called : name ∈ refs d.body) :
    (p.table name).isSome := by
  have need : name ∈ required ds root :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨d,inProject,List.mem_cons_of_mem _ called⟩)
  obtain ⟨_,_,_,h⟩ := selection ok need
  simp [h]

theorem permutation {ds es : Files} (order : ds.flatten.Perm es.flatten) (key) :
    (main ds key).table = (main es key).table := by
  have same : (graph operations ds).flatten.Perm (graph operations es).flatten := by
    simpa only [graph,List.map_flatten] using order.map (link operations)
  funext f
  exact congrArg (Option.map Linking.Definition.activate) (Linking.reorder same f)

theorem entryPermutation {ds es : Files} (order : ds.flatten.Perm es.flatten) (key) :
    (main ds key).machine = (main es key).machine := by
  have same : main ds key = main es key := by
    have eq := permutation order key
    unfold main at *
    simp only at eq
    rw [eq]
  rw [same]

end Production.Standard.General.Resolved.Core
