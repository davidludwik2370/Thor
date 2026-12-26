import P3GeneralSourceSelections

namespace Production.Standard.General.Source.Raw.Opt
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Resolved.Core
set_option autoImplicit false

def plainBlank (t : Tree) := (header t).kind == "Ident" && (header t).name == "_"

def ungroup : Tree → Tree
  | t@(.node r [x] _ _) => if r.kind == "Paren" then ungroup x else t
  | t => t

def fallback (u : Frontend.Unit) (read : Tree → Option Operand) (t : Tree) :
    Option (Action × List Operand) := do
  let y := ungroup t
  if (Body.Switch.feature "FallbackList" y).isNone then
    return (.fallback (site u t),[← read t])
  let xs ← group y "args"
  guard (xs.length > 1)
  let ps := xs.map fun x => if plainBlank x then none else some (site u x)
  let ops ← (xs.filter fun x => !plainBlank x).mapM read
  return (.slots ps,ops)

def early (scope : Scope) : Option Action := do
  guard (!scope.deferred)
  let h ← scope.head
  let last ← h.outputs.getLast?
  guard (last.type == ScalarOp.boolean)
  let prior ← h.outputs.dropLast.mapM fun r => do
    match r.binder with
    | none => return Sum.inr (← Fixed.zero (← Slot.ofType r.type).abi)
    | some (_,p) => return Sum.inl ((p,h.key.2),r.type)
  return .early prior (last.binder.map fun (_,p) => (p,h.key.2))

def suffix (u : Frontend.Unit) (scope : Scope) (t x : Tree) : Option Action := do
  match (header t).kind with
  | "OrPanic" =>
    let h ← scope.head
    guard (path u == h.key.1.1)
    let caller ← ThorFrontLex.decode (ThorIndexRoute.field u.file.raw h.key.1.2)
    return .panic (← spelling u x) caller
  | "OrReturn" => early scope
  | "OrBranch" =>
    -- The reviewed tree groups both jumps as OrBranch. Use the
    -- original suffix token to distinguish their lexical targets.
    let tok ← (ThorFrontParse.join u.pieces).find? fun tok => ThorFrontParse.finish tok == t.span.2
    match ThorFrontParse.txt tok with
    | "or_break" => return .leave (← scope.leave)
    | "or_continue" => return .again (← scope.again)
    | _ => none
  | _ => none

def produces : Operand → Bool
  | .dispatch .. | .call .. | .choice .. => true
  | .directive _ _ x => produces x
  | _ => false

def expression (u : Frontend.Unit) (scope : Scope) (t : Tree) (read : Tree → Option Operand) :
    Option Operand := do
  let alt := (header t).kind == "OrElse"
  let x ← child t (if alt then "x" else "expr")
  let producer ← read x
  guard (produces producer)
  let types ← producer.inferred
  guard (types.getLast? == some ScalarOp.boolean && types.all fun ty => (Slot.ofType ty).isSome)
  let next : Option (Action × List Operand) := if alt then do
      guard (types.length > 1)
      fallback u read (← child t "y")
    else do pure (← suffix u scope t x,[])
  let (how,more) ← next
  let policy := Shape.mk (site u t) (site u x) types.dropLast how
  return .unwrap policy producer more

theorem booleanOnly {u scope t read policy x more}
    (ok : expression u scope t read = some (.unwrap policy x more)) :
    x.inferred = some (policy.payload ++ [ScalarOp.boolean]) := by
  simp only [expression,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Operand.unwrap.injEq] at ok
  obtain ⟨_,_,_,_,_,_,ts,types,_,checked,⟨how,ops⟩,_,rfl,rfl,rfl⟩ := ok
  simp [guard] at checked
  obtain ⟨prefixItems,eq⟩ := List.getLast?_eq_some_iff.mp checked.1
  simp [types,eq]

end Production.Standard.General.Source.Raw.Opt
