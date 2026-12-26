import P3Instances
import P3CallSteps

namespace Production.Standard.Calls.Defaults
open PartC
set_option autoImplicit false

-- A supplied value, including nil, wins without inspecting the body
-- or attempting to specialize a potentially inapplicable default.
theorem supplied (c : Check) (h : Header) (vars : Types) (args : List Expr)
    (full : args.length = h.params.length) : completeActuals c h vars args = some args := by
  simp [completeActuals,full]

theorem unique {c : Check} {h : Header} {vars : Types} {args result : List Expr}
    (short : args.length ≠ h.params.length)
    (chosen : completeActuals c h vars args = some result) :
    args.length+1 = h.params.length ∧
    ∃ (helper : Header) (expected : Arrow) (value : Expr),
      c.globals.lookup (defaultKey h.symbol) = some helper ∧
      helper.symbol = defaultKey h.symbol ∧ expected.bound = true ∧
      address helper helper.decl (some expected) = some value ∧
      value.ty = some (.callback expected) ∧ result = args ++ [value] := by
  simp [completeActuals,short,guard,Option.bind_eq_some_iff] at chosen
  obtain ⟨size,_,_,_,ty,_,rest⟩ := chosen
  cases ty <;> simp [Option.bind_eq_some_iff] at rest
  obtain ⟨helper,hit,⟨key,typed⟩,value,addr,kind,rfl⟩ := rest
  exact ⟨size,helper,_,value,hit,key,typed,addr,kind,rfl⟩

theorem absent (c : Check) (h : Header) (vars : Types) (args : List Expr)
    (short : args.length ≠ h.params.length)
    (missing : c.globals.lookup (defaultKey h.symbol) = none) :
    completeActuals c h vars args = none := by
  cases eq : completeActuals c h vars args with
  | none => rfl
  | some result =>
    obtain ⟨_,helper,_,_,found,_⟩ := unique short eq
    rw [missing] at found
    contradiction

-- Appending the default never re-evaluates or reorders a data argument.
theorem effect {c : Check} {h : Header} {vars : Types} {args result : List Expr}
    (short : args.length ≠ h.params.length)
    (chosen : completeActuals c h vars args = some result) :
    ∃ site inst, result.flatMap Expr.code =
      args.flatMap Expr.code ++ [.push (.pointer (some ⟨site,defaultKey h.symbol,inst⟩))] := by
  obtain ⟨_,helper,a,v,_,key,_,addr,_,rfl⟩ := unique short chosen
  have ordinary : helper.dependent = none := by
    cases hd : helper.dependent with
    | none => rfl
    | some d => simp [address,hd,guard,Option.bind_eq_some_iff] at addr
  cases pol : helper.poly <;> simp [address,ordinary,guard,pol,Option.bind_eq_some_iff] at addr
  · obtain ⟨_,_,rfl⟩ := addr
    exact ⟨helper.decl,none,by simp [key]⟩
  · obtain ⟨_,_,_,_,rfl⟩ := addr
    exact ⟨helper.decl,some (a.inputs.map Port.type),by simp [key]⟩

theorem privateEntry (fs : Package) (name : String) (args state) (hidden : privateDefault name) :
    enter fs (.invoke name args state) = none := by simp [enter,hidden,guard]

end Production.Standard.Calls.Defaults
