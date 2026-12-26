import ThorFamilyOperands

/- Parsing a scalar line consumes precisely one arithmetic expression.
   Its trace records the read of the old name, before the new binding. -/
namespace ThorFamilyArithmetic
open ThorFamilyOperands
open ThorFamilyWords (token)
open ThorFamilyFormals (tk)
open ThorScalar (Bytes name supported)
open ThorFrontRead (str tok nextTo)
open ThorFrontExpr ThorFrontBodies
open ThorInput (Tokens Token)
open ThorFrontConstant (operator)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem stopAt (w parse prec n v s ts) :
    chain w parse prec (n+1) v (tk ";" s::ts) = some (v,tk ";" s::ts) := by
  have no (k : String) (test : ThorInput.word k ≠ [59]) : tok (tk ";" s) k = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm test)
  cases ts <;> rw [chain]
  case nil.x_4 => simp
  all_goals
    simp only [no "?" (by decide),no "if" (by decide),no "^" (by decide),
      no "." (by decide),no "[" (by decide),Bool.false_or,Bool.and_false,Bool.false_and,
      Bool.false_eq_true,ite_false,endOp]
  all_goals cases single v <;> rfl

theorem read {ctx : Context} (file : ctx.body.owner.site.1 = 0)
    {env x site} (h : name x) (valid : Points env x site) (n prec p s ts) :
    expr ctx env (n+1) prec (token x p::tk ";" s::ts) =
      some (variableAt x p site,tk ";" s::ts) := by
  rw [expr]
  simp only [readName file h valid,Option.bind_eq_bind,Option.bind_some,stopAt]

def term (op : UInt8) (r : Nat) : Token := ⟨[op.toNat],r⟩
def power (op : UInt8) := if op == 42 then 5 else 4

theorem symbol {op} (ok : supported op) (r x tail) :
    operator (term op r::token x (r+2)::tail) =
      some (str (term op r),power op,token x (r+2)::tail) := by
  have sep : nextTo (term op r) (token x (r+2)) = false :=
    beq_eq_false_iff_ne.mpr (show r+1 ≠ r+2 by omega)
  rw [operator]
  simp only [sep,Bool.false_eq_true,ite_false]
  simp [supported] at ok
  rcases ok with (e|e)|e <;> rw [e] <;> rfl

def operation (op : UInt8) (x : Bytes) (p r site : Nat) : Value :=
  ⟨p,r+2+x.length,.atom "int" false,
    {facts := [⟨p,r+2+x.length,"Binary",str (term op r),"int"⟩],
     refs := [(r+2,(0,site))]},[],none⟩

theorem reduce {op} (ok : supported op) (a x p r site) :
    binary (str (term op r)) (literal a p) (variableAt x (r+2) site) =
      some (operation op x p r site) := by
  simp [supported] at ok
  rcases ok with (e|e)|e <;> rw [e] <;> rfl

theorem rest {ctx : Context} (file : ctx.body.owner.site.1 = 0)
    {env x site} (h : name x) (valid : Points env x site)
    {op} (ok : supported op) (a n m p r s ts) :
    chain ctx.world (expr ctx env (n+1)) 0 (m+2) (literal a p)
      (term op r::token x (r+2)::tk ";" s::ts) =
      some (operation op x p r site,tk ";" s::ts) := by
  have no (k : String) (test : [42,43,45].all (fun c : Nat => [c] != ThorInput.word k)) :
      tok (term op r) k = false := by
    have mem : op.toNat ∈ [42,43,45] := by
      simp [supported] at ok
      rcases ok with (e|e)|e <;> rw [e] <;> decide
    exact beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (List.all_eq_true.mp test _ mem))
  have one : single (literal a p) = true := rfl
  rw [chain]
  simp only [one,no "?" (by decide),no "if" (by decide),no "^" (by decide),
    no "." (by decide),no "[" (by decide),Bool.false_or,Bool.false_and,Bool.not_true,
    Bool.false_eq_true,ite_false,symbol ok,Nat.zero_le,ite_true,read file h valid,
    Option.bind_eq_bind,Option.bind_some,reduce ok,stopAt]
  rfl

theorem rhs {ctx : Context} (file : ctx.body.owner.site.1 = 0)
    {env x site} (h : name x) (valid : Points env x site)
    {op a} (ok : supported op) (num : ThorScalar.number a) (n p r s ts) :
    expr ctx env (n+2) 0 (token a p::term op r::token x (r+2)::tk ";" s::ts) =
      some (operation op x p r site,tk ";" s::ts) := by
  rw [expr]
  simp only [number num,Option.bind_eq_bind,Option.bind_some,List.length_cons,rest file h valid ok]

end ThorFamilyArithmetic
