import P3GeneralHeaders
import P3GeneralTyped
import P3ServiceCalls

/- Resolve a formatting helper through the imported package. The flags
   are compile-time operands. With the ambient allocator, only the
   value and width have runtime effects. Preserve
   their written order independently of their positions in the signature. -/
namespace Production.Standard.General.Reference.Surface.FormatCall
open PartC Resolved.Core
open Calls.Service (Supplied supplied layout)
set_option autoImplicit false

def flag (eval : Choice.Evaluate) (xs : Terms) : Option Bool := do
  let .flag b ← eval xs | none
  return b

def explicitSpec (eval : Choice.Evaluate) (args : Supplied) (base : Interpolation.Spec) :
    Option Interpolation.Spec := do
  let [verb] ← args.lookup "verb" | none
  let (some ch,[]) ← Interpolation.fill verb.text.toList | none
  let .integer precision ← eval (← args.lookup "precision") | none
  guard (-1 ≤ precision ∧ precision < 2^63)
  let plus ← flag eval (← args.lookup "plus")
  let space ← flag eval (← args.lookup "space")
  let zero ← flag eval (← args.lookup "zero")
  let alternate ← flag eval (← args.lookup "alternate")
  return {base with flags := {base.flags with numericZero := zero},plus,space,alternate, precision := if precision < 0 then none else some precision.toNat,verb := ch}

structure Selected where
  value : Terms
  width : Option Terms
  widthFirst : Bool
  integerOnly : Bool
  spec : Interpolation.Spec

-- Bind the allocator at its actual position in every signature. Only
-- omit evaluation when the caller proves a pure read of the current
-- allocator. Other arguments must not shift over the allocator slot.
def resolveWith (ambient : Terms → Bool) (eval : Choice.Evaluate) (key : String)
    (parts : List Terms) :
    Option Selected := do
  let name ← ["format","format_plain","format_options","group_integer","format_spec"].find?
    (fun n => key == "thor:format/" ++ n)
  let integerOnly := name == "group_integer"
  let namedGroup := parts.any fun
    | k::eq::_ => k.text == "grouping" && eq.text == "="
    | _ => false
  let options := name == "format_options" || name == "format_spec" ||
    (name == "format" && (namedGroup || parts[1]?.any fun arg => (flag eval arg).isSome))
  let tail := if name == "format_spec" then
      ["verb","precision","plus","space","zero","alternate"] else []
  let fields := if integerOnly then ["allocator"] else ["width","align","fill","allocator"] ++ tail
  let args ← supplied ("value"::(if options then "grouping"::fields else fields)) parts
  if let some a := args.lookup "allocator" then guard (ambient a)
  let grouping ← if options then flag eval (← args.lookup "grouping") else pure integerOnly
  let base ← layout args grouping
  let spec ← if name == "format_spec" then explicitSpec eval args base else pure base
  let labels := args.map Prod.fst
  return ⟨← args.lookup "value",args.lookup "width",
          decide (labels.idxOf "width" < labels.idxOf "value"),integerOnly,spec⟩

-- The token-only reader has no binding evidence.
def resolve := resolveWith (fun _ => false)

def admissible (sel : Selected) (t : Abi) : Bool :=
  Text.accepts t sel.spec && (!sel.integerOnly ||
    match t with
    | .base .int | .nativeWord _ | .big .integer => true
    | _ => false)

-- The final string has its own ticket. This call does not lend the
-- input header to the returned string. Keep a direct interpolation
-- alive until the operation has finished reading it.
def build (site p q : Site) (spec : Interpolation.Spec) (value width : Expr) : Expr :=
  .primitive site .buildText [.primitive p (.renderField q spec) [value,width]]

def capture (site p q : Site) (spec : Interpolation.Spec) (widthFirst temporary : Bool)
    (value width : Expr) : Expr :=
  let v : Callee := (p,[])
  let w : Callee := (q,[])
  let saved := if temporary then Resolved.Tree.primitive p .scopedOwner [value] else value
  let drop : Expr := .primitive p .release [.name v]
  if widthFirst then
    let body := build site p q spec (.name v) (.name w)
    .local [w,v] (.list [width,saved]) (if temporary then .ensure body drop else body)
  else if temporary then
    .local [v] saved (.ensure (build site p q spec (.name v) width) drop)
  else build site p q spec value width

end Production.Standard.General.Reference.Surface.FormatCall
