import P3RichExpr

/- Bind the actuals to a library signature before assigning effects.
   The argument table retains original expression nodes. In particular
   a named width can precede the value and have observable effects. -/
namespace Production.Standard.Calls.Service
open PartC
set_option autoImplicit false

def visible (c : Check) (pkg : Library.Package) (q : Option String) (name : String) : Bool :=
  let key := q.getD name
  (!c.here.pureFn || (pkg == .basic && ["and","or","sum"].contains name)) && (c.locals.lookup key).isNone && (c.globals.lookup key).isNone &&
    (c.catalogue.constants.lookup key).isNone && (c.catalogue.names.lookup key).isNone &&
    Library.provides c.catalogue.services pkg q name

theorem shadow {c : Check} {name b} (localName : c.locals.lookup name = some b)
    (pkg member) : visible c pkg (some name) member = false ∧
      visible c pkg none name = false := by simp [visible,localName]

abbrev Supplied := List (String × List Node)

def label (keys : List String) (state : Supplied × Bool) (xs : List Node) :
    Option (Supplied × Bool) := do
  let (seen,named) := state
  if let k::eq::rest := xs then
    if eq.text == "=" then
      guard (keys.contains k.text && (seen.lookup k.text).isNone && !rest.isEmpty)
      return ((k.text,rest)::seen,true)
  guard (!named && !xs.isEmpty)
  return (((← keys[seen.length]?),xs)::seen,false)

def supplied (keys : List String) (parts : List (List Node)) : Option Supplied := do
  let (args,_) ← parts.foldlM (label keys) ([],false)
  return args.reverse

def grouping (c : Check) (xs : List Node) : Option Bool := do
  let .flag b ← c.constant xs | none
  return b

def layout (args : Supplied) (group : Bool) : Option Interpolation.Spec := do
  let align ← match args.lookup "align" with
    | none => some ThorHelperText.Align.right
    | some [dot,t] => do
      guard (dot.text == ".")
      match t.text with
      | "Default" | "Right" => some .right
      | "Left" => some .left
      | "Center" => some .center
      | _ => none
    | _ => none
  let fill ← match args.lookup "fill" with
    | none => some ' '
    | some [literal] => do
      let (some ch,[]) ← Interpolation.fill literal.text.toList | none
      pure ch
    | _ => none
  return {flags := {align,fill,grouping := group}, width := none}

-- Neither the formatting helper nor its single-operand shorthand owns
-- the arguments. Only the result is a new explicit owner. Retain
-- temporary arguments through result construction, in evaluation order.
def rendered (site p w : Site) (v width : Expr) (spec : Interpolation.Spec)
    (widthFirst : Bool) : List Step :=
  let op := [Step.format (.field p w spec), .format (.finish site 1 true)]
  if widthFirst then width.consume (v.consume (.arrange [false,false] :: op))
  else v.consume (width.consume op)

theorem reversed (site p w spec) (v width : Expr) :
    rendered site p w v width spec true =
      width.consume (v.consume [.arrange [false,false],.format (.field p w spec),
        .format (.finish site 1 true)]) := rfl

theorem restore {α : Type} (v width : α) (tail : List α) :
    Parallel.arrange [false,false] (v::width::tail) = some (width::v::tail) := rfl

-- The two format overloads differ in their second formal. An explicit
-- Boolean constant selects grouping. A width cannot bind to a Boolean.
def profile (c : Check) (name : String) (parts : List (List Node)) :
    Option (Supplied × Bool) := do
  if name == "group_integer" then return (← supplied ["value"] parts,true)
  let hasGroup := parts.any fun
    | key::eq::_ => key.text == "grouping" && eq.text == "="
    | _ => false
  let options := name == "format_options" || (name == "format" &&
    (hasGroup || parts[1]?.any fun arg => (grouping c arg).isSome))
  guard (["format","format_options","format_plain"].contains name)
  let suffixes := ["width","align","fill"]
  if options then
    let args ← supplied ("value"::"grouping"::suffixes) parts
    return (args,← grouping c (← args.lookup "grouping"))
  return (← supplied ("value"::suffixes) parts,false)

def formatCall (c : Check) (sub : List Node → Option Expr) (q : Option String)
    (name : String) (site : Site) (parts : List (List Node)) : Option Expr := do
  guard (visible c .format q name)
  let (args,group) ← profile c name parts
  let spec ← layout args group
  let source ← args.lookup "value"
  let p ← region source
  let v ← sub source
  guard (v.ty == some .int || v.ty == some .bool || v.ty == some (.info .text))
  guard (name != "group_integer" || v.ty == some .int)
  let (w,width) ← match args.lookup "width" with
    | none => some (p,Expr.mk (some .int) [.push (.number 0)] false)
    | some xs => do
      let width ← sub xs
      guard (width.ty == some .int)
      pure (← region xs,width)
  if group && v.ty != some .int then
    return ⟨some (.info .text),[.push (.invalid ⟨"check","format-helpers",site,[]⟩)],false⟩
  return ⟨some (.info .text),rendered site p w v width spec (w.2.1 < p.2.1),false⟩

-- Keep the three runtime operands in source order until each has been
-- evaluated once. Only rearrange their captured values, using the same
-- operations in the execution, alias, ownership and staging judgments.
def mapOrder (jobs callback workers : List Step) : List String → Option (List Step)
  | ["jobs","calculate","workers"] => some (jobs ++ callback ++ workers)
  | ["jobs","workers","calculate"] =>
    some (jobs ++ workers ++ callback ++ [.arrange [false,false]])
  | ["calculate","jobs","workers"] =>
    some (callback ++ jobs ++ [.arrange [false,false]] ++ workers)
  | ["calculate","workers","jobs"] =>
    some (callback ++ workers ++ jobs ++ [.arrange [false,false,false],.arrange [false,false]])
  | ["workers","jobs","calculate"] =>
    some (workers ++ jobs ++ callback ++ [.arrange [false,false],.arrange [false,false,false]])
  | ["workers","calculate","jobs"] =>
    some (workers ++ callback ++ jobs ++ [.arrange [false,false,false]])
  | _ => none

def parallelCall (c : Check) (sub : List Node → Option Expr) (site : Site)
    (parts : List (List Node)) : Option Expr := do
  let args ← supplied ["jobs","calculate","result_type","workers"] parts
  if let some ty := args.lookup "result_type" then
    guard ((← c.catalogue.resolve ty) == .int)
  let jobs ← sub (← args.lookup "jobs")
  guard (jobs.ty == some .slice)
  -- The job alone cannot infer the output or a callback signature
  -- from untyped nil. Preserve the distinction from a typed variable.
  let arg ← args.lookup "calculate"
  guard (arg.map Node.text != ["nil"])
  let cb ← callbackOperand c sub (← Series.Op.pmap.callback) arg
  let order := (args.map Prod.fst).filter (· != "result_type")
  let (count,names) ← match args.lookup "workers" with
    | none => some ([Step.push (.number 0)],order ++ ["workers"])
    | some xs => do
      let value ← sub xs
      guard (value.ty == some .int)
      pure (value.code,order)
  let code ← mapOrder jobs.code cb.code count names
  return ⟨some .slice,code ++ [.series site .pmap],false⟩

def basicCall (c : Check) (sub : List Node → Option Expr) (q : Option String)
    (name : String) (site : Site) (parts : List (List Node)) : Option Expr := do
  guard (visible c .basic q name)
  if name == "pmap" then return ← parallelCall c sub site parts
  if name == "and" || name == "or" then
    let args ← parts.mapM sub
    guard (args.all (·.ty == some .bool))
    return ⟨some .bool,callCode args (.reduce (.logical (name == "and")) args.length []),false⟩
  let (op,keys) ← match name with
    | "sum" => some (Series.Op.sum,["vals"])
    | "sorted" => some (.sorted,["data"])
    | "fmap" => some (.fmap,["vals","func"])
    | "filter" => some (.filter,["vals","f"])
    | _ => none
  let args ← supplied keys parts
  let source ← sub (← args.lookup (← keys.head?))
  guard (source.ty == some .slice)
  let code ← match op.callback with
    | none => some source.code
    | some a => do
      let arg ← args.lookup (← keys[1]?)
      let cb ← callbackOperand c sub a arg
      -- A named callback may have appeared before the slice.
      if args.head?.map Prod.fst == keys.head? then pure (source.code ++ cb.code)
      else pure (cb.code ++ source.code ++ [.arrange [false,false]])
  return ⟨some (if op.allocates then .slice else .int),code ++ [.series site op],false⟩

def printArgs (c : Check) : List Node → Option Node
  | [name,args] => do
    guard (name.text == "print" && visible c .basic none name.text && args.text == "(")
    return args
  | [q,dot,name,args] => do
    guard (dot.text == "." && name.text == "print" && args.text == "(" &&
      visible c .basic (some q.text) name.text)
    return args
  | _ => none

-- One ordinary argument and the default newline. Model conversion of
-- Boolean arguments explicitly, without allocating a caller-owned value.
def basicLine (p : Site) (v : Expr) : Option (List Step) := do
  if v.ty == some .slice then return v.consume [.series p .display,.showInt p]
  if v.ty == some .bool then
    return v.consume [.push (.number 0),.format (.field p p {}),.showInt p]
  guard (v.ty == some .int || v.ty == some (.info .text))
  return v.consume [.showInt p]

end Production.Standard.Calls.Service
