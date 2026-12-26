import P3ExactNumber
import P3WorkerSyntax

namespace Production.Standard.Numbers
open PartC Calls
set_option autoImplicit false

inductive Expr where
  | atom (p : Site) (token : String)
  | cast (p : Site) (kind : Kind) (arg : Expr)
  | ratio (p : Site) (n d : Expr)
  | part (p : Site) (what : String) (arg : Expr)
  | unary (p : Site) (op : String) (arg : Expr)
  | binary (p : Site) (op : String) (left right : Expr)
  | staged (p : Site) (arg : Expr)
  deriving DecidableEq

def Expr.site : Expr → Site
  | .atom p _ | .cast p .. | .ratio p .. | .part p .. | .unary p .. | .binary p .. | .staged p _ => p

def priority : String → Option Nat
  | "+" | "-" | "|" | "~" => some 5
  | "*" | "/" | "%" | "%%" | "<<" | ">>" | "&" | "&~" => some 6
  | "**" => some 8
  | _ => none

-- Left associative except power. A prefix sign before a power belongs
-- to the expression outside that power, and after ** to the exponent.
def outer (xs : List Node) : Option Nat := do
  let (r,pos) ← xs.zipIdx.foldl (fun (prev : Option (Nat × Nat)) (x,k) =>
    match priority x.text with
    | none => prev
    | some rank =>
      if k == 0 || xs[k-1]?.any (fun node => (priority node.text).isSome) ||
          prev.any (fun a => a.1 < rank || (a.1 == rank && x.text == "**")) then prev
      else some (rank,k)) none
  guard (!(r > 7 && xs.head?.any (fun x => ["-","+","~"].contains x.text)))
  return pos

def parse : Nat → List Node → Option Expr
  | 0,_ => none
  | fuel+1,xs => do
    let p ← region xs
    if let some k := outer xs then
      let op ← xs[k]?
      return .binary p op.text (← parse fuel (xs.take k)) (← parse fuel (xs.drop (k+1)))
    let x::rest := xs | none
    if ["-","+","~"].contains x.text then return .unary p x.text (← parse fuel rest)
    if x.text == "#" then
      let [key,ctor,group] := rest | none
      guard (key.text == "run" && key.site.2.1 == x.site.2.2 &&
        (Kind.read ctor.text).isSome && group.text == "(")
      return .staged p (← parse fuel [ctor,group])
    if let attr::dot::_ := xs.reverse then
      if dot.text == "." && ["numerator","denominator"].contains attr.text then
        return .part p attr.text (← parse fuel (xs.dropLast.dropLast))
    match rest with
    | [] =>
      if x.text == "(" then return ← parse fuel x.body
      guard x.body.isEmpty
      return .atom p x.text
    | [group] =>
      let k ← Kind.read x.text
      guard (group.text == "(")
      match arguments group.body with
      | [arg] => return .cast p k (← parse fuel arg)
      | [n,d] =>
        guard (k == .rational)
        return .ratio p (← parse fuel n) (← parse fuel d)
      | _ => none
    | _ => none

def expression (xs : List Node) : Option Expr := do
  let p ← region xs
  parse (p.2.2 - p.2.1 + 1) xs

structure Binding where
  number : Number
  slot : Nat
  fixed : Bool
  deriving DecidableEq

abbrev Env := List (String × Binding)

-- Determine context from both operands before elaborating either.
-- Untyped arithmetic never chooses a big type on its own.
def hint (env : Env) : Expr → Option Kind
  | .atom _ name => (env.lookup name).map (·.number.kind)
  | .part .. => some .integer
  | .ratio .. => some .rational
  | .cast _ k _ => some k
  | .unary _ _ inner | .staged _ inner => hint env inner
  | .binary _ _ a b => hint env a <|> hint env b

structure Value where
  number : Number
  reads : List (Site × Binding)
  deriving DecidableEq

def Value.withNumber (v : Value) (x : Number) : Value := {v with number := x}

def eval (env : Env) : Expr → Kind → Option Value
  | .atom p word,k => do
    if let some v := env.lookup word then
      guard (v.number.kind == k)
      return ⟨v.number,[(p,v)]⟩
    return ⟨← literal k word,[]⟩
  | .cast _ ty arg,k => do
    guard (ty == k)
    let src := (hint env arg).getD k
    let v ← eval env arg src
    if src == k then return v
    guard (src == .integer && k == .rational)
    return v.withNumber (.fraction v.number.asRat)
  | .ratio _ n d,k => do
    guard (k == .rational)
    let ⟨.whole x,xs⟩ ← eval env n .integer | none
    let ⟨.whole y,ys⟩ ← eval env d .integer | none
    return ⟨← Number.rebuild .rational x y,xs ++ ys⟩
  | .part _ name inner,k => do
    guard (k == .integer)
    let v ← eval env inner .rational
    return v.withNumber (← v.number.part name)
  | .unary _ op inner,k => do
    let v ← eval env inner k
    return v.withNumber (← unary op v.number)
  | .binary _ op a b,k => do
    let x ← eval env a k
    let y ← eval env b k
    return ⟨← binary op x.number y.number,x.reads ++ y.reads⟩
  | .staged _ arg,k => do
    -- A constant request cannot retain a local or return a host address.
    let v ← eval [] arg k
    guard v.reads.isEmpty
    return v

end Production.Standard.Numbers
