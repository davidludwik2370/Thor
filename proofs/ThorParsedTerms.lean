import ThorParsedConstant

/- Reconstruct closed expressions from semantic edges. An argument is
   bound by its resolved slot in the callee's file. Captures without a
   binding, hidden effects and unsupported types stay unresolved. -/
namespace ThorParsedTerms
open ThorParsedConstant
open ThorSemanticSites
open ThorParsedChecks (sheet)
open ThorFrontProject (Project resolve)
open ThorFrontCatalog (Catalog)
open ThorFrontResolve (edge ids)
open ThorFrontFiles (Location)
open ThorFrontInfer (Ty)
open ThorStageSnapshot (Frozen)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

def scalarType (u : File) (i : Nat) : Option Ty := do
  if builtin u i "int" then return int
  if builtin u i "bool" then return bool
  none

def literal (u : File) (i : Nat) : Option Term := do
  let bs := bytesAt u i
  match op u i with
  | "integer" =>
    guard (bs.length == 1 || bs.head? != some 48)
    return .lit (value (.number (← ThorFrontConstant.decimal bs)))
  | "string" =>
    guard (bs.length ≥ 2 && bs.head? == some 34 && bs.getLast? == some 34 && !bs.contains 92)
    let xs := bs.tail.dropLast
    return .lit ⟨.atom "string" false,.ref ⟨.text,xs.length,1,xs.length,false⟩ (.raw xs.length),
      xs.map Int.ofNat⟩
  | _ => none

def slice (u : File) (i : Nat) : Option Term := do
  guard (ThorSemanticEffects.sliceType u (← edge u.l i "type"))
  let xs ← (← group u i "elems").mapM fun j => do
    guard (kind u j == "Literal")
    let .lit v ← literal u j | none
    let .number n ← unpack v | none
    guard (decide (-2147483648 ≤ n ∧ n ≤ 2147483647))
    return n
  return .lit ⟨.wrap "[]" int,.ref ⟨.slice,xs.length,1,xs.length,false⟩ (.raw xs.length),xs⟩

def op2 (op : String) (a b : Term) : Term :=
  if op == "&&" then .select a b (.lit (value (.truth false)))
  else if op == "||" then .select a (.lit (value (.truth true))) b
  else .infixOp op a b

abbrev Routine := Nat × File × Nat
def routine (c : Catalog) (p : Project) (f : Nat) (u : File) (i : Nat) : Option Routine := do
  let callee ← edge u.l i "callee"
  let (j,d,x) ← resolve c p (f,callee)
  let v ← sheet c p j
  guard (ids v.l d == [x] && !v.arena.1.1.input.mutableRows.contains d)
  let [proc] ← group v d "values" | none
  guard (kind v proc == "Procedure" && ThorParsedTargets.live c j proc)
  return (j,v,proc)

def singleResult (v : File) (proc : Nat) : Option (List (Nat × Ty) × Nat × Ty) := do
  let sig ← edge v.l proc "type"
  let inputs := children v (← edge v.l sig "params")
  let args ← inputs.mapM fun field => do
    let [x] := ids v.l field | none
    let ty ← edge v.l field "type"
    guard (children v field == [x,ty])
    return (x,← scalarType v ty)
  let [out] := children v (← edge v.l sig "results") | none
  let ty ← scalarType v (← edge v.l out "type")
  let [ret] := children v (← edge v.l proc "body") | none
  guard (kind v ret == "Return")
  let [x] ← group v ret "values" | none
  return (args,x,ty)

def term (c : Catalog) (p : Project) : Nat → Nat → File → Nat → Option Term
  | 0,_,_,_ => none
  | fuel+1,f,u,i => do
    let sub := term c p fuel f u
    let atEdge := fun role => edge u.l i role >>= sub
    match kind u i with
    | "Literal" => literal u i
    | "Compound" => slice u i
    | "Ident" | "Selector" =>
      if builtin u i "true" || builtin u i "false" then return .lit (value (.truth (name u i == "true")))
      let (j,d,x) ← resolve c p (f,i)
      let v ← sheet c p j
      if kind v d == "Field" then
        return .variableAt (j,x) (← scalarType v (← edge v.l d "type"))
      guard (kind v d == "Declaration" && !v.arena.1.1.input.mutableRows.contains d && ids v.l d == [x])
      let [rhs] ← group v d "values" | none
      term c p fuel j v rhs
    | "Paren" | "Run" => atEdge "expr"
    | "Unary" => return .prefixOp (op u i) (← atEdge "expr")
    | "Binary" => return op2 (op u i) (← atEdge "left") (← atEdge "right")
    | "Ternary" =>
      let g ← atEdge "cond"
      let x ← atEdge "x"
      let y ← atEdge "y"
      guard (result g == bool && result x == result y)
      return .select g x y
    | "Call" =>
      let (j,v,proc) ← routine c p f u i
      let (args,rhs,ty) ← singleResult v proc
      let actuals ← (← group u i "args").mapM sub
      guard (args.length == actuals.length)
      let pairs := args.zip actuals
      guard (pairs.all (fun x => result x.2 == x.1.2))
      let body ← term c p fuel j v rhs
      guard (result body == ty)
      return pairs.foldr (fun x b => .localAt (j,x.1.1) x.2 b) body
    | _ => none

theorem resolved {c p f u i j v proc} (found : routine c p f u i = some (j,v,proc)) :
    ∃ callee d x, edge u.l i "callee" = some callee ∧
      resolve c p (f,callee) = some (j,d,x) ∧ sheet c p j = some v ∧
      ids v.l d = [x] ∧ group v d "values" = some [proc] ∧
      kind v proc = "Procedure" ∧ ThorParsedTargets.live c j proc := by
  simp [routine,guard,Option.bind_eq_some_iff] at found
  obtain ⟨a,h,g,d,x,r,w,s,⟨l,_⟩,xs,k,m⟩ := found
  split at m <;> try contradiction
  simp [Option.bind_eq_some_iff] at m
  obtain ⟨⟨t,en⟩,rfl,rfl,rfl⟩ := m
  exact ⟨a,d,x,h,r,s,l,k,t,en⟩

theorem short (c e op x y b) (gate : eval c e x = some (value (.truth b)))
    (stop : op = "&&" ∧ b = false ∨ op = "||" ∧ b = true) :
    execute c e (lower (op2 op x y)) [] = some [value (.truth b)] := by
  rcases stop with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    simp [op2,translated,eval,gate,test,scalar] <;> rfl
end ThorParsedTerms
