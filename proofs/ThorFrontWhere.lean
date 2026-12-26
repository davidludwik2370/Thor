import ThorFrontConstant
import ThorFrontRead
import ThorFrontPackage

/- Type predicates use exact identities, not overload conversion scores.
   A missing substitution is never evidence for a negative test. -/
namespace ThorFrontWhere
open ThorFrontInfer ThorFrontRead
open ThorInput (Tokens)

inductive Pred where
  | value (term : ThorFrontConstant.Term)
  | member (lhs : Ty) (rhs : List Ty)
  | neg (p : Pred)
  | both (p q : Pred)
  | either (p q : Pred)
  deriving Repr, DecidableEq

def normalize : Ty → Option Ty
  | .atom n _ => some (.atom (canonical n) false)
  | .wrap k t => (normalize t).map (.wrap k)
  | .nominal k t => (normalize t).map (.nominal k)
  | .record k t => (normalize t).map (.record k)
  | .arg k t ts => do return .arg k (← normalize t) (← normalize ts)
  | .endArgs => some .endArgs
  | .mapOf k v => do return .mapOf (← normalize k) (← normalize v)
  | _ => none

def identityOf (env : Bindings) (t : Ty) := (substitute env t).bind normalize

def eval (env : Bindings) : Pred → Option Bool
  | .value term => do
    let .truth b ← ThorFrontConstant.eval env term | none
    return b
  | .member t xs => do
    let ty ← identityOf env t
    let ys ← xs.mapM (identityOf env)
    return decide (ty ∈ ys)
  | .neg p => (!·) <$> eval env p
  | .both p q => do return (← eval env p) && (← eval env q)
  | .either p q => do return (← eval env p) || (← eval env q)

theorem valueGuard {env e} (ok : eval env (.value e) = some true) :
    ThorFrontConstant.eval env e = some (.truth true) := by
  simp only [eval,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨v,h,m⟩ := ok
  cases v <;> simp_all

theorem membership {env t xs} (h : eval env (.member t xs) = some true) :
    ∃ ty x, identityOf env t = some ty ∧ x ∈ xs ∧ identityOf env x = some ty := by
  simp [eval,Option.bind_eq_some_iff] at h
  obtain ⟨ty,left,ys,right,mem⟩ := h
  obtain ⟨x,found,v⟩ := (ThorFrontPackage.image right _).mp mem
  exact ⟨ty,x,left,found,v⟩

theorem exclusion {env t xs} (h : eval env (.neg (.member t xs)) = some true) :
    ∃ ty ys, identityOf env t = some ty ∧ xs.mapM (identityOf env) = some ys ∧ ty ∉ ys := by
  rw [eval] at h
  cases e : eval env (.member t xs) with
  | none => simp [e] at h
  | some b =>
    cases b
    · simpa [eval,Option.bind_eq_some_iff] using e
    · simp [e] at h

theorem conjunction {env p q} (h : eval env (.both p q) = some true) :
    eval env p = some true ∧ eval env q = some true := by
  cases a : eval env p <;> cases b : eval env q <;> simp [eval,a,b] at h ⊢
  all_goals simpa using h

theorem disjunction {env p q} (h : eval env (.either p q) = some true) :
    eval env p = some true ∨ eval env q = some true := by
  cases a : eval env p <;> cases b : eval env q <;> simp [eval,a,b] at h ⊢
  all_goals simpa using h

abbrev TypeReader := Tokens → Option (Ty × Tokens)

def leaf (readTy : TypeReader) (ts : Tokens) : Option (Pred × Tokens) := do
  let (a,op::r::more) ← readTy ts | none
  if tok op "in" || tok op "not_in" then
    guard (tok r "[")
    let (xs,rest) ← commaList "]" readTy more.length more
    let p := Pred.member a xs
    return (if tok op "in" then p else .neg p,rest)
  guard ((tok op "=" || tok op "!") && tok r "=" && nextTo op r)
  let (b,rest) ← readTy more
  let p := Pred.member a [b]
  return (if tok op "=" then p else .neg p,rest)

-- Each recursive branch consumes an operator or a group delimiter.
def parse (readTy : TypeReader) (values : List String) : Nat → Nat → Tokens → Option (Pred × Tokens)
  | 0,_,_ | _,_,[] => none
  | n+1,prec,t::ts => do
    let (p,tail) ← (do
      -- A parenthesis can enclose either a numeric operand or an
      -- entire predicate. Keep && and || in the outer predicate reader.
      if let some (v,rest) := ThorFrontConstant.parse values (ts.length+2) 2 (t::ts) then
        return (Pred.value v,rest)
      if tok t "(" then
        let (p,r::rest) ← parse readTy values n 0 ts | none
        guard (tok r ")")
        return (p,rest)
      if tok t "!" then
        let (p,rest) ← parse readTy values n 2 ts
        return (Pred.neg p,rest)
      leaf readTy (t::ts))
    let mut left := p
    let mut rest := tail
    for _ in [:tail.length] do
      let a::b::after := rest | break
      if !nextTo a b || a.text != b.text then break
      let level := if tok a "&" then 2 else if tok a "|" then 1 else 0
      if level ≤ prec then break
      let (q,last) ← parse readTy values n level after
      left := if level == 2 then .both left q else .either left q
      rest := last
    return (left,rest)

end ThorFrontWhere
