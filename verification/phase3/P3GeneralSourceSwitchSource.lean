import P3GeneralSourceUnwrap

namespace Production.Standard.General.Source.Raw.Body.Switch
open ThorFrontParse (Tree)
open PartC (Site)
set_option autoImplicit false

def given (u : Frontend.Unit) (read : Tree → Option Operand) (t : Tree) : Option Subject := do
  typedSubject u t (← read t)

def subjectAt (u : Frontend.Unit) (read : Tree → Option Operand) (p : Site) :
    Option Tree → Option Subject
  | none => some ⟨ScalarOp.boolean,p,none⟩
  | some t => given u read t

structure Output where
  shape : Payload
  terms : List Operand
  hint : Option (List Ground)

def output (u : Frontend.Unit) (read : Tree → Option Operand) (t : Tree) : Option Output := do
  let xs ← results t
  if xs.isEmpty then return ⟨.keep,[],none⟩
  let ops ← xs.mapM read
  guard (ops.all fun x => x.width > 0)
  let slots := xs.zipWith (fun term x => (site u term,x.width)) ops
  return ⟨.yield slots,ops,some (← ops.mapM Operand.inferred).flatten⟩

def build (u : Frontend.Unit) (t : Tree) (read : Tree → Option Operand) :
    Option Operand := do
  let tree ← surface t "SwitchExpr"
  let p := site u t
  let s ← subjectAt u read p tree.selector
  let groups ← tree.rows.mapM fun arm => arm.tests.mapM (readLabel u read s)
  let pats := groups.flatten
  guard ((groups.filter List.isEmpty).length == 1 && distinct s pats)
  let bodies ← tree.rows.mapM fun arm => output u read arm.body
  let hints := bodies.filterMap Output.hint
  let preferred := hints.head?.getD []
  guard (hints.all fun ts => ts.length == preferred.length)
  let mut prior := bit false
  let mut tests := []
  let mut branches := []
  for (ls,b) in groups.zip bodies do
    let chosen := matchRow p pats prior ls
    branches := branches ++ List.replicate b.terms.length chosen
    for l in ls do
      tests := tests ++ List.replicate l.terms.length (negate p prior)
      prior := connective p false prior l.hit
  let terms := pats.flatMap Label.terms
  let rows := groups.zipWith (fun ls b => (ls.map Label.kind,b.shape)) bodies
  let shape := Shape.mk p (s.expr.map fun _ => s.atUse) s.ty (terms.map Prod.fst) rows preferred
  let actuals := s.expr.toList ++ terms.map Prod.snd ++ bodies.flatMap Output.terms
  let whenUsed := (s.expr.toList.map fun _ => bit true) ++ tests ++ branches
  guard (actuals.length == whenUsed.length)
  return .choice shape actuals whenUsed

-- A static choice disappears before type inference. Keep a selected
-- multi-value list or direct break as one group for the outer context.
def chosen (u : Frontend.Unit) (t : Tree) (read : Tree → Option Operand) :
    Option Operand := do
  let arm ← resolveArm u t (fun x => (read x).bind Operand.scalar)
  let xs ← results arm
  if let [x] := xs then
    let v ← read x
    if let .choice shape .. := v then
      guard (shape.rows.all fun r => r.2.count > 0)
    return v
  let b ← output u read arm
  let shape := Shape.mk (site u t) none ScalarOp.boolean [] [([],b.shape)] (b.hint.getD [])
  return .choice shape b.terms (List.replicate b.terms.length (bit true))

def elaborate (u : Frontend.Unit) (ordinary : Tree → Parts (Option Operand) → Option Operand)
    (root : Tree) (scope : Opt.Scope := {}) :=
  visit ordinary (fun t read =>
    if (feature "CompileSwitchExpr" t).isSome then chosen u t read
    else if (feature "SwitchExpr" t).isSome then build u t read
    else Opt.expression u scope t read) root

end Production.Standard.General.Source.Raw.Body.Switch
