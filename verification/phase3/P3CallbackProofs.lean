import P3CallSteps
import P3Instances

namespace Production.Standard.Calls.Callback
open PartC
set_option autoImplicit false

-- A successful conversion cannot strengthen purity. Matching native
-- layout is not a sufficient premise, even when the value was once pure.
theorem contract {dst src : Arrow} (ok : dst.accepts src = true) :
    (dst.pureFn → src.pureFn) ∧ dst.inputs = src.inputs ∧ dst.result = src.result := by
  cases p : dst.pureFn <;> simp [Arrow.accepts,p,and_assoc] at ok ⊢ <;> exact ok

theorem forget (src : Arrow) (pure : src.pureFn = true) :
    let erased := {src with pureFn := false}
    erased.abi = src.abi ∧ erased.accepts src = true ∧ src.accepts erased = false := by
  simp [Arrow.abi,Arrow.accepts,pure]

-- An indirect instruction captures its procedure before the arguments.
-- A later call cannot redirect this instruction to a different procedure.
theorem order {c p callee args e} (ok : invoke c p callee args = some e) :
    ∃ a, callee.ty = some (.callback a) ∧
      (c.here.pureFn → a.pureFn) ∧ args.map Expr.ty = a.inputs.map (some ∘ Port.type) ∧
      e = propose p a.pureFn (a.result.map Port.type)
        (callee.code ++ callCode args (.indirect p a c.here.pureFn)) := by
  unfold invoke at ok
  split at ok <;> try contradiction
  rename_i a eq
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,pure⟩,args,rfl⟩ := ok
  exact ⟨a,eq,fun h => by simp [h] at pure; exact pure,args,rfl⟩

-- The caller resumes with exactly the prefix of its original stack
-- below the captured pointer. The selected procedure's own slots bind
-- the values, irrespective of names in the alias or parameter type.
theorem dispatch {fs : Package} {g a actual} {addr : Address} (hit : fs.lookup addr.key = some g)
    (typed : g.head.arrow = some actual) (matchesType : Arrow.accepts a actual = true)
    (s : State) (p checked todo pending outer) (args rest : List Datum)
    (count : a.inputs.length = args.length)
    (ready : s.frame.stack = args.reverse ++ .pointer (some addr)::rest) :
    advance s (.indirect p a checked) todo pending outer fs =
      some (.indirect p (some g.head.decl) ⟨activate g args,
        {s.frame with stack := rest,scopes := ⟨todo,pending⟩::outer}::s.saved⟩) := by
  simp [advance,ready,count,hit,typed,matchesType,guard]

theorem checkedNil (fs : Package) (s : State) (p a todo pending outer) (args rest : List Datum)
    (count : (Arrow.inputs a).length = args.length)
    (ready : s.frame.stack = args.reverse ++ .pointer none::rest) :
    advance s (.indirect p a true) todo pending outer fs =
      some (.stop (.trapped p "Cannot call a nil fn callback")) := by
  simp [advance,count,ready]

-- The same pointer in a proc without a guard produces an attempted
-- illegal indirect access. This must remain visible to vet.
theorem ordinaryNil (fs : Package) (s : State) (p a todo pending outer) (args rest : List Datum)
    (count : (Arrow.inputs a).length = args.length)
    (ready : s.frame.stack = args.reverse ++ .pointer none::rest) :
    ∃ after, advance s (.indirect p a false) todo pending outer fs =
      some (.indirect p none after) ∧
      ∀ h, ¬ Vetting.legal h (.indirect none) := by
  simp [advance,count,ready,Vetting.legal]

-- Taking the address of a generic function itself creates a request,
-- even if there is no syntactic direct call to that specialization.
example (site symbol args) :
    Packages.needs (.push (.pointer (some ⟨site,symbol,some args⟩))) =
      [⟨site,symbol,args⟩] := rfl

end Production.Standard.Calls.Callback
