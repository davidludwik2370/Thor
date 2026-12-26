import P3GeneralConditions

/- Odin check_expr.cpp at 8169255, evaluate_where_clauses. A comma list
   checks its expressions in order. Each expression, including a nested
   Thor constraint, has its own formation and constant rules. -/
namespace Production.Standard.General.Application.Conditions.Where
open PartC Callable
set_option autoImplicit false

-- At the resolved boundary these are the declaration's ordered clause
-- sites and the individual check_expr operands in its instantiated scope.
-- A missing operand is different from a known non-constant or wrong type.
inductive OperandMode where
  | constantBool (value : Bool)
  | other

structure Context where
  clauses : Site → Option (List Site)
  operand : Env → Nat → Site → Option OperandMode

def evaluate (ctx : Context) (env : Env) (index : Nat) : List Site → Option Bool
  | [] => some true
  | loc :: rest => do
    match ← ctx.operand env index loc with
    | .constantBool true => evaluate ctx env (index+1) rest
    | _ => some false

-- A retained proposal has exactly the signature and bindings used for
-- the check. A definite failure is filtered by collect before ranking.
-- Never replace a missing clause list with [].
def instantiate (ctx : Context) (rank : Nat) (header : Header)
    (types : Lexical Ground) (bindings : List Binding)
    (aligned : bindings.map Binding.type = header.signature.arguments.map Parameter.type) :
    Option Proposal := do
  let sites ← ctx.clauses header.key.1
  let holds ← evaluate ctx ⟨types,bindings,header.key⟩ 0 sites
  return ⟨rank,header,types,bindings,aligned,.literal holds⟩

theorem instanceScope {ctx : Context} {rank header types bs aligned p}
    (made : instantiate ctx rank header types bs aligned = some p) :
    p.header = header ∧ p.types = types ∧ p.bindings = bs ∧ p.rank = rank ∧
    allowed p = (ctx.clauses header.key.1).bind (evaluate ctx ⟨types,bs,header.key⟩ 0) := by
  cases sites : ctx.clauses header.key.1 with
  | none => simp [instantiate,sites] at made
  | some locs =>
    cases outcome : evaluate ctx ⟨types,bs,header.key⟩ 0 locs with
    | none => simp [instantiate,sites,outcome] at made
    | some value =>
      simp [instantiate,sites,outcome] at made
      subst p
      simp [allowed,test,outcome]

theorem accepted {ctx env i loc rest} :
    evaluate ctx env i (loc::rest) = some true ↔
      ctx.operand env i loc = some (.constantBool true) ∧
      evaluate ctx env (i+1) rest = some true := by
  cases op : ctx.operand env i loc with
  | none => simp [evaluate,op]
  | some v =>
    cases v with
    | other => simp [evaluate,op]
    | constantBool b => cases b <;> simp [evaluate,op]

end Production.Standard.General.Application.Conditions.Where
