import ThorParsedStorage
import ThorHelperProgram
import ThorInvokeLink

/- Relative cells are selected by the resolved declaration byte, not
   the spelling at the use. Delay addressing until the frame is live.
   The port list is closed over actual reachable calls in ParsedLink. -/
namespace ThorParsedOperand
open ThorFrontInfer (Ty)
open ThorTyped (Site)
open ThorExpressions (Value Pack)
open ThorInvokeFrame (Layout)
open ThorPlaceOps (localAt readAt atIndex)
open ThorSemanticSites
open ThorParsedChecks (location)
open ThorParsedConstant (int bool)
open ThorFrontResolve (edge ids)
open ThorHelperProgram (Op)
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000

abbrev Term := ThorInvokeProgram.Term Op
abbrev Read := Layout → Term
abbrev Operand := List Ty × Read × Option Read
abbrev Cell := Nat × Ty × Nat × Nat
abbrev Vars := List Cell
abbrev Binding := List (Nat × ThorInvokePlan.Call)
abbrev Intrinsics := List (Nat × Op)
abbrev Values := List (Nat × Value)
structure Context where
  abi : ThorElabLayout.ABI
  world : ThorFrontCatalog.World
  file : Nat
  unit : File
  calls : Binding := []
  constants : Values := []
  helpers : Intrinsics := []

def extent (ctx : Context) (t : Ty) : Option Nat := do
  let (s,_) ← ThorSemanticLayout.layout false ctx.abi ctx.world (ThorParsedFrame.depthOf ctx.world) t
  return s.cells

def address (p : Site) (x : Cell) : Read := fun l =>
  localAt p x.2.1 ⟨l.root,x.2.2.1,x.2.2.2,true⟩
def cell (p : Site) (t : Ty) (a : Read) : Operand :=
  ([t],fun l => readAt p t (a l),some a)
def localUse (u : File) (vars : Vars) (n : Nat) : Option Cell := do
  let (_,x) ← target u n
  let r ← u.w[x]?
  vars.find? (·.1 == r.span.1)

theorem selected {u vars n x} (hit : localUse u vars n = some x) :
    x ∈ vars ∧ ∃ d i r, target u n = some (d,i) ∧ u.w[i]? = some r ∧ x.1 = r.span.1 := by
  obtain ⟨⟨d,i⟩,resolved,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,pos,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨List.mem_of_find?_eq_some h,d,i,r,resolved,pos,by simpa using List.find?_some h⟩

def literal (v : Value) : Operand := ([v.ty],fun _ => .values [v],none)

def gathered (vs : List Operand) : Read :=
  vs.foldr (fun x rest l => .pair (x.2.1 l) (rest l)) (fun _ => .values [])
def types (vs : List Operand) := vs.flatMap Prod.fst

def primitive (op : ThorExpressionOps.Op) (xs : List Operand) : Option Operand := do
  let sig := ThorExpressionOps.signatureOf op
  guard (types xs == sig.args)
  return (sig.results,fun l => .apply (.inl (.inl (.inl op))) (gathered xs l),none)
def compareOp : String → Option ThorValues.Compare
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | ">" => some .gt
  | "<=" => some .le | ">=" => some .ge | _ => none
def arith : String → Option ThorScalarOps.Binary
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "%" => some .rem | "%%" => some .mod | "**" => some .pow | "<<" => some .left
  | ">>" => some .right | "&" => some .band | "|" => some .bor | "~" => some .xor
  | "&~" => some .clear | _ => none

def binary (k : String) (a b : Operand) : Option Operand := do
  let [t] := a.1 | none
  let [u] := b.1 | none
  if k == "&&" || k == "||" then
    guard (t == bool && u == bool)
    return ([bool],fun l => .short (k == "||") (a.2.1 l) (b.2.1 l),none)
  if let some cmp := compareOp k then return ← primitive (.relation t cmp) [a,b]
  primitive (.binary t u (← arith k)) [a,b]

def index (ctx : Context) (p : Site) (a b : Operand) : Option Operand := do
  let [.wrap k t] := a.1 | none
  let [ty] := b.1 | none
  let s : ThorPlaceOps.Sequence := ⟨.wrap "[]" t,t,← extent ctx t⟩
  if k == "[]" then
    return cell p t (fun l => atIndex p s ty (a.2.1 l) (b.2.1 l))
  let n ← ThorLocalTyping.arrayLength k
  let seq := {s with base := .wrap k t}
  match a.2.2 with
  | some loc =>
    return cell p t (fun l => atIndex p seq ty (ThorPlaceOps.op p (.array seq n) (loc l)) (b.2.1 l))
  | none =>
    return ([t],fun l => ThorPlaceOps.op p (.packed seq (some n) ty) (.pair (a.2.1 l) (b.2.1 l)),none)

def invoke (ctx : Context) (i : Nat) (read : Nat → Option Operand) : Option Operand := do
  let u := ctx.unit
  let args ← group u i "args"
  let xs ← args.mapM fun j => do
    if kind u j == "FieldValue" then return ← read (← edge u.l j "value")
    read j
  if let some h := ctx.helpers.lookup i then
    let sig := Sum.elim ThorExpressionOps.signatureOf ThorHelperCode.Site.sig h
    guard (types xs == sig.args)
    return (sig.results,fun l => .apply (.inl (.inl h)) (gathered xs l),none)
  let c ← ctx.calls.lookup i
  let actuals ← match c.dest with
    | .direct _ => pure xs
    | .indirect _ => do pure ((← read (← edge u.l i "callee"))::xs)
  guard (types actuals == (ThorInvokePlan.sig c).args)
  return (c.profile.results,fun l => .apply (.inl (.inr c)) (gathered actuals l),none)

def expression (ctx : Context) (vars : Vars) : Nat → Nat → Option Operand
  | 0,_ => none
  | fuel+1,i => do
    let u := ctx.unit
    let p := location ctx.file u i
    let read := expression ctx vars fuel
    let role := fun k => edge u.l i k >>= read
    if let some v := ctx.constants.lookup i then return literal v
    match kind u i with
    | "Literal" =>
      let .lit v ← ThorParsedTerms.literal u i | none
      guard (v.ty == int && ThorParsedConstant.fits ctx.abi.cfg v)
      return literal ⟨v.ty,v.data⟩
    | "Ident" =>
      if builtin u i "true" || builtin u i "false" then return literal (ThorExpressions.bit (name u i == "true"))
      let x ← localUse u vars i
      return cell p x.2.1 (address p x)
    | "Paren" | "Runtime" | "ExpressionStatement" => role "expr"
    | "Binary" => binary (op u i) (← role "left") (← role "right")
    | "Unary" =>
      let x ← role "expr"
      let [t] := x.1 | none
      match op u i with
      | "!" => primitive .negateBool [x]
      | "-" => primitive (.unary t .neg) [x]
      | "+" => primitive (.unary t .plus) [x]
      | "~" => primitive (.unary t .complement) [x]
      | "&" => return ([ThorPlaceOps.ptr t],← x.2.2,none)
      | _ => none
    | "Ternary" =>
      let g ← role "cond"
      let a ← role "x"
      let b ← role "y"
      guard (g.1 == [bool] && a.1 == b.1)
      return (a.1,fun l => .choose (g.2.1 l) (a.2.1 l) (b.2.1 l),none)
    | "Index" => index ctx p (← role "expr") (← role "index")
    | "Call" => invoke ctx i read
    | "Compound" =>
      let ty ← edge u.l i "type"
      let xs ← (← group u i "elems").mapM read
      guard (kind u ty == "ArrayType")
      let len ← edge u.l ty "len"
      let n ← ThorFrontConstant.decimal (bytesAt u len)
      guard (n == Int.ofNat xs.length)
      let t ← ThorParsedTerms.scalarType u (← edge u.l ty "elem")
      primitive (.pack (.wrap ("[" ++ toString n ++ "]") t) t xs.length (← extent ctx t)) xs
    | _ => none

def operand (ctx : Context) (vars : Vars) := expression ctx vars ctx.unit.w.length
end ThorParsedOperand
