import P3GeneralSourceStructure

/- The surface wrapper stores its children grouped by role. Recover
   each arm from the parser's locations rather than guessing from arity.
   Only an actual feature tag can introduce a switch or a break. -/
namespace Production.Standard.General.Source.Raw.Body.Switch
open ThorFrontParse (Tree)
open PartC (Site)
set_option autoImplicit false

def feature (tag : String) : Tree → Option ThorFrontOverlay.Feature
  | .node r _ fs _ => fs.find? fun f => f.tag == tag && f.span == r.span

structure Arm where
  tests : List Tree
  body : Tree

structure Syntax where
  selector : Option Tree
  rows : List Arm

def surface (t : Tree) (tag : String) : Option Syntax := do
  let f ← feature tag t
  let args ← group t "args"
  let pick := fun (key : String × String) =>
    Reference.Surface.Opened.unique args fun x => ThorFrontParse.located key.1 x.span == key
  let selector ← f.selector.mapM fun p =>
    Reference.Surface.Opened.unique args fun x => x.span == p
  let mut rows := []
  let mut tests := []
  let mut openCase := false
  let keys := (details t).attributes
  let attrs := if tag == "SwitchExpr" && keys.head? == some ("partial","true") then
      keys.drop 1 else keys
  for key in attrs do
    match key.1 with
    | "case" =>
      guard (!openCase)
      openCase := true
    | "match" =>
      guard openCase
      tests := (← pick key) :: tests
    | "result" =>
      guard openCase
      rows := Arm.mk tests.reverse (← pick key) :: rows
      tests := []
      openCase := false
    | _ => failure
  guard (!openCase && !rows.isEmpty)
  let all := rows.reverse
  let packed := all.map Arm.body ++ selector.toList ++ all.flatMap Arm.tests
  guard (packed.map Tree.span == args.map Tree.span)
  return ⟨selector,all⟩

-- Every contributed width is computed from the selected header, or
-- from the child expression's own result pack. A break contributes no
-- operand, and is never an ordinary zero-argument call.
def results (t : Tree) : Option (List Tree) := do
  if (feature "SwitchBreak" t).isSome then return []
  if (feature "SwitchResults" t).isSome then
    let terms ← group t "args"
    guard (terms.length ≥ 2)
    return terms
  return [t]

-- The first matching arm wins. No unknown test can be crossed.
-- The caller checks the number of defaults before starting the search.
def first {α : Type} (check : Tree → Option Bool) (fallback : Option α) :
    List (List Tree × α) → Option α
  | [] => fallback
  | (ls,x)::more => do
    if ← ls.anyM check then return x
    first check fallback more

theorem firstHit {α : Type} {check : Tree → Option Bool} {ls : List Tree} {x : α} {tail} (fallback : Option α)
    (ok : ls.anyM check = some true) :
    first check fallback ((ls,x)::tail) = some x := by
  simp [first,ok]

theorem firstGap {α : Type} {check : Tree → Option Bool} {ls : List Tree} {x : α} {tail} (fallback : Option α)
    (gap : ls.anyM check = none) :
    first check fallback ((ls,x)::tail) = none := by
  simp [first,gap]

-- Keep one level of child judgments for range endpoints and packs.
-- Their parent can consume one or many, without rescanning an operand.
structure Child (α : Type) where
  value : Option α
  parts : Parts (Option α)

def visit {α : Type} (ordinary : Tree → Parts (Option α) → Option α)
    (special : Tree → (Tree → Option α) → Option α) (t : Tree) : Option α :=
  let step := fun node (xs : Parts (Child α)) =>
    let parts := xs.map fun x => (x.1,x.2.value)
    let optional := ["OrElse","OrPanic","OrReturn","OrBranch"].contains (header node).kind
    let value := if optional || (feature "SwitchExpr" node).isSome || (feature "CompileSwitchExpr" node).isSome then
        let sub := parts ++ xs.flatMap fun x => x.2.parts
        special node (fun x => (part sub x.span).join)
      else ordinary node parts
    -- Extra parentheses can surround a fallback list. Retain its
    -- original slots through the transparent grouping nodes.
    let kept := if (header node).kind == "Paren" then parts ++ xs.flatMap fun x => x.2.parts else parts
    Child.mk value kept
  (fold step t).value

end Production.Standard.General.Source.Raw.Body.Switch
