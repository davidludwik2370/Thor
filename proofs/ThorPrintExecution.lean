import ThorPrintSyntax
import ThorRenderBoundary

/- Reconstruct target instructions from the target tree, then interpret
   them using the previous stage. Left and right inputs share a world.
   Short circuiting may depend on the first register. -/
namespace ThorPrintExecution
open ThorInput (Tokens Bytes word)
open ThorPrintSyntax (Form tree read classify)
open ThorRenderExecution (Expr Code Register emit evaluate execute)
open ThorCompositionPilot (World)
open ThorHelperCode (Runtime)

inductive Action where
  | binary (op : String)
  | call
  | index

-- The operational interpretations are supplied by the typed stage.
abbrev Atom := String → Expr
abbrev Apply := Action → Register → Register → Expr
abbrev Skip := String → Register → Option Expr
abbrev Cleanup := String → World → World

def branch (skip : Skip) (left : Register) : Action → Option Expr
  | .binary op => if op == "&&" || op == "||" then skip op left else none
  | _ => none

def sourceStep (op : Apply) (skip : Skip) (tag : Action) (x y : Expr) : Expr :=
  .via x fun a => match branch skip a tag with
    | some e => e
    | none => .via y (op tag a)

def targetStep (op : Apply) (skip : Skip) (tag : Action) (x y : Code) : Code :=
  .bind x fun a => match branch skip a tag with
    | some e => emit e
    | none => .bind y (fun b => emit (op tag a b))

theorem step (op skip tag x y) :
    targetStep op skip tag (emit x) (emit y) = emit (sourceStep op skip tag x y) := by
  simp only [sourceStep,targetStep,emit]
  congr 1
  funext a
  cases branch skip a tag <;> rfl

def intended (atom : Atom) (op : Apply) (skip : Skip) : Form → Expr
  | .atom s => atom s
  | .binary s _ x y => sourceStep op skip (.binary s) (intended atom op skip x) (intended atom op skip y)
  | .invoke f x => sourceStep op skip .call (intended atom op skip f) (intended atom op skip x)
  | .index x i => sourceStep op skip .index (intended atom op skip x) (intended atom op skip i)

def lower (atom : Atom) (op : Apply) (skip : Skip) : ThorPrintSyntax.Expr → Option Code
  | .atom s => some (emit (atom s))
  | .binary s x y => do
    return targetStep op skip (.binary s) (← lower atom op skip x) (← lower atom op skip y)
  | .arg (.call f) x => do
    return targetStep op skip .call (← lower atom op skip f) (← lower atom op skip x)
  | .index x i => do
    return targetStep op skip .index (← lower atom op skip x) (← lower atom op skip i)
  | _ => none

theorem decoded (atom op skip f) :
    lower atom op skip (tree f) = some (emit (intended atom op skip f)) := by
  induction f <;> simp_all [tree,intended,lower,step]

-- A closed fragment of Odin statements. Cleanup targets are read in
-- registration order. Only the actual return transfers control.
def statements : Tokens → Option (List String × Tokens)
  | [] => none
  | h::ts => do
    if h.text == word "return" then
      let semi::rev := ts.reverse | none
      guard (semi.text == [59])
      return ([],rev.reverse)
    let d::l::x::r::endTok::more := ts | none
    guard (h.text == word "defer" && d.text == word "delete" && l.text == [40] &&
      ThorFrontParse.isName x && r.text == [41] && endTok.text == [59])
    let (rest,body) ← statements more
    return ((← ThorFrontLex.decode x.text)::rest,body)

def splitBody (raw : Bytes) := do
  guard (raw.all (· < 256) && (ThorFrontLex.decode raw).isSome)
  let (order,ts) ← statements (ThorFrontParse.join (← ThorFrontLex.scan raw 0))
  pure (order,← ts.mapM classify)

def parse (raw : Bytes) := do
  let (order,ts) ← splitBody raw
  pure (order,← read [] none [] ts)

theorem grouped {raw order f}
    (ok : splitBody raw = some (order,ThorPrintSyntax.print f)) :
    parse raw = some (order,tree f) := by
  simp [parse,ok,ThorPrintSyntax.roundtrip]

def recover (atom : Atom) (op : Apply) (skip : Skip) (release : Cleanup) (raw : Bytes) : Option Code := do
  let (order,x) ← parse raw
  return .unwind (order.reverse.map release) (← lower atom op skip x)

theorem execution {raw order f}
    (ok : parse raw = some (order,tree f)) (atom op skip release) (rt : Runtime) :
    (recover atom op skip release raw).map (execute rt) =
      some (evaluate rt (.scope (order.map release) (intended atom op skip f))) := by
  rw [← ThorRenderExecution.preserved]
  simp [recover,ok,decoded,emit]

end ThorPrintExecution
