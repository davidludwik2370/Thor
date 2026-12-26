import ThorParsedWrite

/- Static storage for nested scopes is disjoint. Visibility is lexical,
   independent of allocation. Defer wraps exactly the remaining suffix of
   the current block. Jumps carry a resolved control node identity. -/
namespace ThorParsedControl
open ThorParsedOperand
open ThorParsedWrite
open ThorSemanticSites
open ThorFrontResolve (edge)
open ThorParsedChecks (location)
open ThorExpressions (Pack)
open ThorRegionExit (Jump)
open ThorRegionCode (Stmt)
open ThorParsedConstant (bool)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Labels := List (Nat × String × String)
abbrev Reader := List Nat → Vars → Nat → Labels → Option (Pack × Region)
abbrev Arms := List (List (ThorExpressionOps.Op × Read) × Region)
def noOp : Region := fun _ => .skip

def jumpTo (u : File) (i : Nat) (labels : Labels) : Option (Jump × Nat) := do
  let lab := (edge u.l i "label").map (name u)
  let j ← match op u i with
    | "break" => some Jump.stop
    | "continue" => some Jump.again
    | "fallthrough" => some Jump.fall
    | _ => none
  let (k,_,_) ← labels.find? fun x =>
    (lab.all (· == x.2.2)) && (match j with
    | .again => x.2.1 == "For"
    | .fall => x.2.1 == "Switch"
    | .stop => lab.isSome || ["For","Switch"].contains x.2.1)
  return (j,k)

def simple (ctx : Context) (vars : Vars) (i base : Nat) : Option Step := do
  match kind ctx.unit i with
  | "Declaration" => declaration ctx vars i base
  | "Assignment" => return (vars,[],← assignment ctx vars i)
  | "ExpressionStatement" | "Call" | "Runtime" | "Run" =>
    let x ← operand ctx vars i
    return (vars,[],fun l => .exec (.effect (x.2.1 l)))
  | _ => none

def cases (ctx : Context) (sub : Reader) (vars : Vars) (labels : Labels)
    (t : ThorFrontInfer.Ty) : List Nat → Nat → Option (Pack × Arms)
  | [],_ => some ([],[])
  | i::is,base => do
    let u := ctx.unit
    guard (kind u i == "Case")
    let tests ← (← group u i "types").mapM fun j => do
      let (k,idx) ← if kind u j == "CaseComparison" then do
          pure (← compareOp (op u j),← edge u.l j "expr")
        else pure (ThorValues.Compare.eq,j)
      let x ← operand ctx vars idx
      guard (x.1 == [t])
      return (ThorExpressionOps.Op.relation t k,x.2.1)
    let (locals,arm) ← sub (← group u i "body") vars base labels
    let (more,arms) ← cases ctx sub vars labels t is (base+size locals)
    guard (!tests.isEmpty || arms.all fun a => !a.1.isEmpty)
    return (locals ++ more,(tests,arm)::arms)

def control (ctx : Context) (sub : Reader) (i : Nat) (vars : Vars)
    (base : Nat) (labels : Labels) : Option (Pack × Region) := do
  let u := ctx.unit
  let p := location ctx.file u i
  let tag := kind u i
  let lab := (edge u.l i "label").map (name u)
  let nested := (i,tag,lab.getD "")::labels
  let (vs,init,first) ← match edge u.l i "init" with
    | none => some (vars,[],noOp)
    | some j => simple ctx vars j base
  let start := base+size init
  let body ← edge u.l i "body"
  let cond : String → Option Operand := fun k => do
    match edge u.l i k with
    | some g => operand ctx vs g
    | none => some (literal (ThorExpressions.bit true))
  if tag == "Switch" then
    let g ← cond "expr"
    let [t] := g.1 | none
    let (locals,arms) ← cases ctx sub vs nested t (children u body) start
    return (init ++ locals,fun l => .seq (first l) (.switch p i (g.2.1 l)
      (arms.map fun a => a.1.map fun (k,r) => ⟨k,r l⟩) .next
      (fun n => (arms[n]?.map fun a => a.2 l).getD .skip)))
  let g ← cond "cond"
  guard (g.1 == [ThorParsedConstant.bool])
  let (yes,y) ← sub [body] vs start nested
  if tag == "For" then
    let (more,post) ← match edge u.l i "post" with
      | some j => sub [j] vs (start+size yes) nested
      | none => some ([],noOp)
    return (init ++ yes ++ more,fun l => .seq (first l)
      (.loop ⟨p,i,none⟩ (fun _ => g.2.1 l) (y l) (post l)))
  guard (tag == "If" && (edge u.l i "cond").isSome)
  let (other,z) ← sub (edge u.l i "else").toList vs (start+size yes) nested
  return (init ++ yes ++ other,fun l => .seq (first l)
    (.block i (.branch p (g.2.1 l) (y l) (z l))))

def statement (ctx : Context) (sub : Reader) (i : Nat) (vars : Vars)
    (base : Nat) (labels : Labels) : Option Step := do
  let u := ctx.unit
  let p := location ctx.file u i
  match kind u i with
  | "Block" =>
    let lab := edge u.l i "label"
    let cs := (children u i).filter fun j => lab != some j
    let (more,r) ← sub cs vars base ((i,"Block",(lab.map (name u)).getD "")::labels)
    return (vars,more,fun l => .block i (r l))
  | "Defer" =>
    let (more,r) ← sub [← edge u.l i "stmt"] vars base labels
    return (vars,more,r)
  | "Return" =>
    let args ← inputs ctx vars i "values"
    if args.isEmpty then return (vars,[],fun _ => .exec (.bare p))
    return (vars,[],fun l => .exec (.give p (gathered args l)))
  | "Branch" | "Other" =>
    let (k,id) ← jumpTo u i labels
    return (vars,[],fun _ => .exec (.branch k id p))
  | "If" | "For" | "Switch" =>
    let (locals,body) ← control ctx sub i vars base labels
    return (vars,locals,body)
  | "Comment" => return (vars,[],noOp)
  | _ => simple ctx vars i base

def scope (ctx : Context) : Nat → Reader
  | _,[],_,_,_ => some ([],noOp)
  | 0,_::_,_,_,_ => none
  | fuel+1,i::is,vars,base,labels => do
    let (after,init,r) ← statement ctx (scope ctx fuel) i vars base labels
    let (more,s) ← scope ctx fuel is after (base + size init) labels
    return (init ++ more,fun l =>
      if kind ctx.unit i == "Defer" then .deferred (r l) (s l) else .seq (r l) (s l))

def body (ctx : Context) (i : Nat) (vars : Vars) (base : Nat) :=
  scope ctx (ctx.unit.w.length+1) [i] vars base []

theorem suffix {ctx fuel i is vars base labels locals r}
    (ok : scope ctx (fuel+1) (i::is) vars base labels = some (locals,r)) :
    ∃ after init head more tail,
      statement ctx (scope ctx fuel) i vars base labels = some (after,init,head) ∧
      scope ctx fuel is after (base + size init) labels = some (more,tail) ∧
      locals = init ++ more ∧
      ∀ l, r l = if kind ctx.unit i == "Defer" then .deferred (head l) (tail l)
        else .seq (head l) (tail l) := by
  rw [scope] at ok
  obtain ⟨⟨v,x,a⟩,h,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨y,b⟩,d,eq⟩ := Option.bind_eq_some_iff.mp e
  cases eq
  exact ⟨v,x,a,y,b,h,d,rfl,fun _ => rfl⟩
end ThorParsedControl
