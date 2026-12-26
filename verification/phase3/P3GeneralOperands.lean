import P3GeneralTyped
import P3GeneralHelpers
import P3CallExpr
import P3GeneralUntyped
import P3GeneralGeneric
import P3GeneralFormatCalls
import P3GeneralApplication
import P3Capture

/- A partial source-to-tree relation for the fixed scalar domain.
   Use the original file headers, group structure and token spans.
   Do not call the compiler or inspect a prior reader's execution.
   Failure to construct a tree has no diagnostic or behavioral meaning. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

inductive Operand where
  | exact (x : Untyped.Scalar)
  | text (value : Constants.Text)
  | term (e : Expr)

structure Local where
  key : Callee
  kind : K
  fixed : Bool

abbrev Locals := List (String × Local)
structure Scope where
  headers : Table
  here : Header
  names : Locals
  consts : List (String × Operand) := []
  loopAt : Option Site := none
  breakAt : Option Site := none
  fallAt : Option Site := none
  explicitOwners : List (Callee × Callee) := []
  -- Filled only by the closed host interpreter in Surface.
  stagedValue : Expr → Option Item
  staticBinding : Bool
  outerKeys : List Callee := []

-- Only a declaration from outside this lexical block can be shadowed.
-- Keep the incoming values available until the initializer finishes.
def Scope.nested (s : Scope) : Scope :=
  {s with outerKeys := s.names.map fun (_,d) => d.key}

-- Use the same type judgment during elaboration and final checking.
-- No call is executed to discover a result. The body table is not
-- needed until the declarations have all been elaborated.
def Scope.pack (s : Scope) (e : Expr) : Option Returns := do
  let signatureOf := signatureAt s.headers
  let kindOf := fun (x : Item) => match x with
    | .callback (some k) => do
      let a ← arrow (← signatureOf k)
      pure (show K from .value (Abi.base (.callback a)))
    | _ => literalKind [] x
  let schema : Resolved.Formation.Schema Item Operation Abi :=
    ⟨.base .bool,.base .int,collectionType,kindOf,primShape,signatureOf,indirectSignature⟩
  let localTypes := s.names.map fun (_,d) => (d.key,d.kind)
  let .normal kinds ← Resolved.Formation.infer schema
    {names := localTypes, results := Resolved.Formation.valueTypes s.here.head.signature.results} e | none
  return kinds

def Scope.shape (s : Scope) (e : Expr) : Option K := do
  let [kind] ← s.pack e | none
  return kind

def Scope.typeOf (s : Scope) (e : Expr) : Option Abi := do
  let .value ty ← s.shape e | none
  return ty

-- Erase untyped status only where the consumer supplies a context.
def Operand.tree : Operand → Option Expr
  | .exact n => (Untyped.defaultValue n).map .literal
  | .text v => some (.literal (.data (Calls.textChunk v.bytes)))
  | .term e => some e

-- Context converts constants only. Terms retain their type for the
-- formation judgment, so a typed int cannot masquerade as f64.
def Operand.rawAt (ty : Abi) : Operand → Option Expr
  | .term e => some e
  | .text v => if ty == .base (.info .text) then (Operand.text v).tree else none
  | .exact x => do
    match ty,x with
    | .nativeWord w,.whole i =>
      guard (w.fits i)
      return .literal (.nativeWord w i)
    | .big .integer,.whole i => return .literal (.big (.whole i))
    | .big .integer,.decimal v =>
      guard (v.den == 1)
      return .literal (.big (.whole v.num))
    | .big .rational,.whole i => return .literal (.big (.fraction (Rat.ofInt i)))
    | .big .rational,.decimal r => return .literal (.big (.fraction r))
    | _,_ => pure ()
    let target ← match ty with
      | .base .int => some Untyped.Target.integer
      | .base .bool => some .boolean
      | .floating fmt => some (.floating fmt)
      | _ => none
    return .literal (← Untyped.convert target x)

def relabel (p : Site) (fromTy toTy : Abi) (e : Expr) : Expr :=
  if fromTy == toTy then e else .primitive p (.scalar (.relabel fromTy toTy)) [e]

def Operand.atType (ty : Abi) : Operand → Option Expr
  | .term e => some e
  | x => if ty.members.isSome then none else
      (x.rawAt ty.storage).map (relabel ("#constant",0,0) ty.storage ty)

theorem unchanged (ty : Abi) (e : Expr) :
    Operand.atType ty (.term e) = some e := rfl

abbrev Reader := Option Abi → Terms → Option Operand

def expect (read : Reader) (ty : Abi) (xs : Terms) : Option Expr := do
  (← read (some ty) xs).atType ty

-- Avoid expanding an arbitrary exponent in the partial reader.
-- No representability check or rounding at the spelling itself.
def floating (cs : List Char) : Option Operand := do
  guard (cs.any (fun c => c == '.' || c == 'e' || c == 'E'))
  let d ← Exact.decimal cs
  guard (d.cycle.isEmpty && d.scale.natAbs ≤ 400 && d.polarity == 1)
  return .exact (.decimal d.exact)

def atom (s : Scope) (x : Calls.Node) : Option Operand := do
  if x.text == "true" || x.text == "false" then
    return .exact (.flag (x.text == "true"))
  if let some t := Constants.literal x.text then return .text t
  let cs := x.text.toList
  if let some i := Exact.whole cs then return .exact (.whole i)
  if let some v := floating cs then return v
  guard x.id
  if let some v := s.consts.lookup x.text then return v
  let localDecl ← s.names.lookup x.text
  match localDecl.kind with
  | .cell _ => return .term (.primitive x.site .load [.name localDecl.key])
  | .value (.indirectInts _) =>
    return .term (.primitive x.site .receiveArray [.name localDecl.key])
  | .value _ => return .term (.name localDecl.key)
  | .blank => none

-- Only literal-derived elements can enter constant concatenation.
-- A stored runtime value with the same bytes is not interchangeable.
mutual
def constant : Expr → Bool
  | .literal _ => true
  | .primitive _ (.scalar (.relabel ..)) [x] | .primitive _ (.packField _) [x] => constant x
  | .primitive _ (.construct ..) xs | .primitive _ .concatenate xs => constants xs
  | .primitive _ (.initialize _) [] => true
  | _ => false
def constants : List Expr → Bool
  | [] => true
  | x::xs => constant x && constants xs
end

def binary (a b : Operand) (op : Calls.Node) : Option Operand := do
  -- Preserve the unselected operand for formation and check its type.
  if op.text == "&&" then
    return .term (.conditional (← a.tree) (← b.tree) (.literal (.data (.flag false))))
  if op.text == "||" then
    return .term (.conditional (← a.tree) (.literal (.data (.flag true))) (← b.tree))
  if op.text == "%" then
    -- Restrict the partial rule to a known, nonzero divisor. Signed
    -- remainder follows truncation toward zero, including negative inputs.
    let .exact (.whole d) := b | none
    guard (d != 0)
    if let .exact (.whole x) := a then return .exact (.whole (x.tmod d))
    let .data (.number word) ← Untyped.defaultValue (.whole d) | none
    return .term (.primitive op.site (.remainder word) [← a.tree])
  if op.text == "**" then
    match a,b with
    | .exact (.whole x),.exact (.whole y) =>
      return .exact (.whole (← Choice.exactPower x y))
    | _,.exact (.whole y) => guard (y ≥ 0)
    | _,_ => pure ()
    return .term (.primitive op.site (.arithmetic .power none) [← a.tree,← b.tree])
  if op.text == "++" then
    let left ← a.tree
    let right ← b.tree
    guard (constant left && constant right)
    return .term (.primitive op.site .concatenate [left,right])
  -- Only compile-time operands have these constructors. A parameter or
  -- immutable variable of identical value cannot supply a repetition.
  match a,b with
  | .text t,.exact (.whole n) | .exact (.whole n),.text t =>
    guard (op.text == "*")
    return .text (← Constants.times t n)
  | .text u,.text v =>
    match ← Choice.compute op.text (.text u) (.text v) with
    | .text t => return .text t
    | .flag b => return .exact (.flag b)
    | _ => none
  | _,_ => pure ()
  let k ← Calls.infixOp op.text
  match a,b with
  | .exact x,.exact y => return .exact (← Untyped.binary k x y)
  | _,_ => return .term (.primitive op.site (.binary k) [← a.tree,← b.tree])

def unary (op : Calls.Node) (x : Operand) : Option Operand := do
  match x with
  | .exact v => return .exact (← Untyped.unary op.text v)
  | .text _ => none
  | .term t =>
    match op.text with
    | "!" => return .term (.primitive op.site .negate [t])
    | "+" => return .term (.primitive op.site (.ascribe (.base .int)) [t])
    | "-" => return .term (.primitive op.site (.binary .sub) [.literal (.data (.number 0)),t])
    | _ => none

def getField (c : Calls.Catalogue) (shape : Calls.Shape) (name : Calls.Node) :
    Option Calls.Field := do
  guard name.id
  (← Records.fields c shape).find? (·.key == name.text)

def integer (n : Nat) : Expr := .literal (.data (.number (BitVec.ofNat 64 n)))

def textPiece (s : Scope) (parse : Reader) : Interpolation.Piece → Option Expr
  | .literal bytes => some (.literal (.data (Calls.textChunk bytes)))
  | .hole h => do
    let spec ← h.format
    let x ← (parse none h.value).bind Operand.tree
    let p ← Calls.region h.value
    guard (Text.accepts (← s.typeOf x) spec)
    let (q,w) ← match h.width,spec.width with
      | none,some n => some (p,integer n)
      | some width,none => do
        let v ← (parse none width).bind Operand.tree
        guard (Text.canSize (← s.typeOf v))
        pure (← Calls.region width,v)
      | _,_ => none
    return .primitive p (.renderField q spec) [x,w]

def renderText (s : Scope) (parse : Reader) (token : Calls.Node) : Option (Bool × Expr) := do
  let (manual,parts) ← Interpolation.parse token
  return (manual,.primitive token.site .buildText (← parts.mapM (textPiece s parse)))

-- Keyed fields may be omitted, in which case the layout supplies
-- native zero bytes. Positional entries consume all fields in order.
-- Never reorder expressions to match the physical offsets.
def constructRecord (s : Scope) (read : Reader) (site : Site) (shape : Calls.Shape)
    (groups : List Terms) : Option Operand := do
  let fields ← Records.fields s.here.catalogue shape
  let entries ← if groups.any (fun g => g[1]?.any (·.text == "=")) then do
      groups.mapM fun group => do
        let name::eq::xs := group | none
        guard (eq.text == "=" && !xs.isEmpty)
        return (← getField s.here.catalogue shape name,xs)
    else do
      guard (groups.isEmpty || fields.length == groups.length)
      pure (fields.zip groups)
  guard (entries.map (fun pair => pair.1.key)).Nodup
  let vs ← entries.mapM fun (f,ts) => do
    -- A direct initializer keeps its result in the record, including
    -- a formatted string allocated in this activation.
    if f.ty == .info .text then
      if let [token] := ts then
        if Interpolation.tagged token then return (← renderText s read token).2
    if let some t := InlineScalar.resolve s.here.catalogue.slots f.ty then
      return .primitive (← Calls.region ts) (.packField t) [← expect read t ts]
    expect read (Records.fieldAbi f.ty) ts
  return .term (.primitive site (.record shape (entries.map Prod.fst)) vs)

def literal (s : Scope) (read : Reader) (site : Site) (explicit : Bool)
    (goal : Option Abi) (terms : Terms) : Option Operand := do
  let groups := Choice.elements terms
  if let some (.base (.record shape)) := goal then
    guard explicit
    return ← constructRecord s read site shape groups
  if explicit && groups.isEmpty then
    let some (.fixed n ty) := goal | none
    return .term (.primitive site (.initialize (.fixed n ty)) [])
  let (ty,args) ← match goal with
    | some (.fixed n ty) => do
      guard (n == groups.length)
      pure (ty,← groups.mapM (expect read ty))
    | none => do
      let first::tail := groups | none
      let v ← (← read none first).tree
      let ty ← s.typeOf v
      pure (ty,v::(← tail.mapM (expect read ty)))
    | _ => none
  return .term (.primitive site (.construct groups.length ty) args)

-- This projection only exposes mathematical constants and the typed
-- results of already discharged demands. Never look up a local place
-- or treat an immutable runtime value as a compile-time witness.
def staticCases (s : Scope) : Choice.Constants :=
  s.consts.filterMap fun (key,value) => match value with
    | .exact (.whole n) => some (key,.integer n)
    | .exact (.flag b) => some (key,.flag b)
    | .text t => some (key,.text t)
    | .term (.literal (.data (.number n))) => some (key,.integer n.toInt)
    | .term (.literal (.data (.flag b))) => some (key,.flag b)
    | .term (.literal (.data (.record raw))) =>
      (Calls.chunk (.record raw)).map fun bs => (key,.text ⟨bs,some "string"⟩)
    | _ => none

def extentIn (s : Scope) (dim : Calls.Node) : Option Nat := do
  if let some n := extent dim then return n
  guard (dim.text == "[")
  let .integer v ← Choice.eval (staticCases s) s.here.weight dim.body | none
  guard (0 ≤ v && v < 2^63)
  return v.toNat

def scopedType (s : Scope) (xs : Terms) : Option Abi := do
  if let [x] := xs then
    if let some witness := boundType s.here.head.key x.text then
      if let some t := typeWitness s.here.catalogue witness.ty then return t
  if let [root,dot,field] := xs then
    if dot.text == "." then
      guard ((s.names.lookup root.text).isNone && (s.consts.lookup root.text).isNone &&
        (s.headers.lookup root.text).isNone)
      let d ← Opened.resolve Opened.core s.here.opened root.text (some field.text)
      if d.site.1 == "core:time/Duration" then return .duration
      guard (d.site.1 == "thor:big/" ++ field.text && ["Integer","Rational"].contains field.text)
      return ← typeName field.text
  typeUsing (extentIn s) s.here.catalogue xs

def grouped : Nat → Terms → Terms
  | n+1,[x] => if x.text == "(" then grouped n x.body else [x]
  | _,xs => xs

-- A type argument is resolved in the caller. A nearer value binding
-- prevents a package alias of the same name being used as a type.
def typeArgument (s : Scope) (raw : Terms) : Option Abi := do
  let xs := grouped s.here.weight raw
  let root::_ := xs | none
  guard ((s.names.lookup root.text).isNone && (s.consts.lookup root.text).isNone &&
    (s.headers.lookup root.text).isNone)
  scopedType s xs

def implicitMember (xs : Terms) : Bool :=
  match xs with
  | [dot,name] => dot.text == "." && name.id
  | _ => false

def enumOperand (s : Scope) (goal : Option Abi) (xs : Terms) : Option Operand := do
  match xs with
  | [dot,name] => do
    guard (dot.text == ".")
    return .term (← enumConstant (← goal) name)
  | [root,dot,name] => do
    guard (dot.text == ".")
    return .term (← enumConstant (← typeArgument s [root]) name)
  | _ => none

-- Extend the ordinary constant judgment at type equality. Both sides
-- of every logical connective still have to be well-typed. The choice
-- only controls which body is instantiated.
def selection (s : Scope) : Nat → Choice.Evaluate
  | 0,_ => none
  | n+1,xs => do
    if let some (_,i) := Choice.outer xs then
      let op := (← xs[i]?).text
      if op == "==" || op == "!=" then
        if let some a := typeArgument s (xs.take i) then
          let b ← typeArgument s (xs.drop (i+1))
          return .flag ((a == b) == (op == "=="))
    Choice.scalarStep (staticCases s) (selection s n) xs

def constructorType (s : Scope) (head : Terms) (fields : Calls.Node) : Option Abi := do
  let dim::rest := head | none
  if dim.text == "[" && dim.body.map Calls.Node.text == ["?"] then
    return .fixed (Choice.elements fields.body).length (← scopedType s rest)
  match ← scopedType s head with
  | .base (.record shape) => return .base (.record shape)
  | .fixed n t => return .fixed n t
  | _ => none

def named (s : Scope) (terms : Terms) : Option (Calls.Node × Local) := do
  let [x] := grouped s.here.weight terms | none
  guard x.id
  return (x,← s.names.lookup x.text)

def argument (s : Scope) (read : Reader) (f : Linking.Formal Abi) (terms : Terms) : Option Expr := do
  let ty := f.param.type
  if ty == .protectedSlice then
    let v ← expect read (.base .slice) terms
    if f.param.permission == .writable then guard ((← s.typeOf v) == .base .slice)
    return .primitive (← Calls.region terms) .protect [v]
  let .indirectInts n := ty | return ← expect read ty terms
  if let some (x,d) := named s terms then
    match d.kind with
    | .cell (.fixed _ (.base .int)) => return .primitive x.site .passArray [.name d.key]
    | .value (.indirectInts _) => return .name d.key
    | _ => pure ()
  let e ← expect read (.fixed n (.base .int)) terms
  return .primitive (← Calls.region terms) .passArray [e]

-- Associate names without evaluating any argument. The position used
-- for a positional argument always precedes all written names.
structure Actual where
  position : Nat
  named : Bool
  expr : Terms
  saved : Callee

def associate (labels : List String) (groups : List Terms) : Option (List Actual) := do
  let (_,rev) ← groups.foldlM (fun (after,prev) xs => do
    let (position,isNamed,value) ← match Calls.split "=" xs with
      | [raw] => do
        guard (!after)
        pure (prev.length,false,raw)
      | [[key],value] => do
        guard key.id
        pure (labels.idxOf key.text,true,value)
      | _ => none
    guard (position < labels.length)
    let site ← Calls.region value
    let got : Actual := ⟨position,isNamed,value,(site,[])⟩
    return (isNamed,got::prev)) (false,([] : List Actual))
  guard ((rev.map Actual.position).Nodup ∧ (rev.map Actual.saved).Nodup)
  return rev.reverse

def actuals (params : Params) (groups : List Terms) : Option (List Actual) := do
  let args ← associate (params.map Linking.Formal.name) groups
  for a in args do
    let param ← params[a.position]?
    guard (param.param.supplied.all (!·.1))
  return args

def reflectArgument (s : Scope) (h : Header) (p : Site) (args : List Actual)
    (what : Calls.Capture) : Option Expr := do
  let ordinary := (h.head.inputs.filter fun a => a.param.supplied.isNone).length
  let printed ← args.mapM fun a => do
    let text ← Calls.Capture.render s.here.weight a.expr
    let f ← h.head.inputs[a.position]?
    return ((a.position,text),if a.named then f.name ++ " = " ++ text else text)
  let text := h.symbol ++ "(" ++ String.intercalate ", " (printed.map Prod.snd) ++ ")"
  let origin : Application.Origin := ⟨p,text,printed.map Prod.fst⟩
  let .expression result ← Application.capture origin ordinary what | none
  return .literal (.data (Calls.textChunk (ThorFrontResolve.spelling result)))

-- Resolve compile-time arguments from constants at their use site.
-- The identity includes the original declaration site and typed
-- values in declaration order, never the argument spelling.
def stageValue (parse : Reader) (t : Abi) (xs : Terms) : Option Value := do
  let a ← parse (some t) xs
  if t == .base (.info .text) then
    let .text v := a | none
    return ⟨"string",v.bytes,[]⟩
  let .exact v := a | none
  let target ← match t with
    | .base .int => some Untyped.Target.integer
    | .base .bool => some .boolean
    | _ => none
  let .data d ← Untyped.convert target v | none
  Calls.encode d

-- Removing a compile-time argument may change a formal position,
-- never the operand, the stored site or the order of runtime effects.
def retainedAt (labels hidden : List String) (a : Actual) : Bool :=
  labels[a.position]?.any (fun k => !hidden.contains k)

def dropSlots (labels hidden : List String) (args : List Actual) : List Actual :=
  let kept := labels.filter (fun k => !hidden.contains k)
  (args.filter (retainedAt labels hidden)).map fun a =>
    {a with position := kept.idxOf (labels[a.position]?.getD "")}

-- A caller must supply each explicit type. A later value of that
-- type cannot provide the missing witness for it.
def associateTypes (s : Scope) (h : Header) (terms : List Terms) :
    Option (Substitution × List Actual) := do
  if h.typeLabels.isEmpty then return ([],← actuals h.head.inputs terms)
  let args ← associate h.typeLabels terms
  let labels := h.head.inputs.map Linking.Formal.name
  guard (h.typeLabels.filter (fun k => !h.variables.contains k) == labels)
  let bound := args.filter (fun a => !retainedAt h.typeLabels h.variables a)
  let vars ← bound.mapM fun a => do
    guard (!a.named)
    return (← h.typeLabels[a.position]?,← typeArgument s a.expr)
  guard (h.typeLabels.all fun name => !h.variables.contains name || (vars.lookup name).isSome)
  let values := dropSlots h.typeLabels h.variables args
  guard (values.all fun a => h.head.inputs[a.position]?.any (fun f => f.param.supplied.all (!·.1)))
  return (vars,values)

def stageKeys (parse : Reader) (h : Header) (args : List Actual) :
    Option (List (String × Value)) := do
  let compileTime := h.head.inputs.zipIdx.filter (fun row => h.staged.contains row.1.name)
  compileTime.mapM fun (f,i) => do
    let a ← args.find? (·.position == i)
    return (f.name,← stageValue parse f.param.type a.expr)

-- Use the same value routing and default insertion for staged and
-- ordinary calls. Only the key carries the compile-time actuals.
def eraseStaged (h : Header) (args : List Actual) (known : List (String × Value)) :
    Header × List Actual :=
  if known.isEmpty then (h,args) else
    let key := if h.head.key.2.isEmpty then (h.head.key.1,known) else h.head.key
    ({h with head := h.instantiated key},dropSlots (h.head.inputs.map (·.name)) h.staged args)

-- Values are first bound in source order, then read in declaration
-- order. A default is a checked constant or source metadata. It cannot
-- rerun a written operand, even when several parameters reflect it.
-- Associate positions before inference. Computing the type of a tree
-- performs no evaluation. Only the trees routed below can emit effects.
def inferHeader (s : Scope) (parse : Reader) (h : Header) (args : List Actual)
    (written : Substitution) (known : List (String × Value)) : Option Header := do
  if h.variables.isEmpty then return h
  let mut vars := written
  for arg in args do
    let f ← h.head.inputs[arg.position]?
    if let .base (.formal name) := f.param.type then
      if (written.lookup name).isSome then continue
      let value ← (← parse none arg.expr).tree
      let t ← s.typeOf value
      guard ((vars.lookup name).all (· == t))
      if (vars.lookup name).isNone then vars := (name,t)::vars
  h.specialize vars known

-- Choose only those extra body instances actually required by
-- protected arguments. Align actuals by formal position, even when
-- source order differs. This reads types, not runtime arguments.
def forAccess (s : Scope) (h : Header) (args : List Actual) (values : List Expr) : Option Header := do
  if !h.head.inputs.any (·.param.type == .base .slice) then return h
  guard (args.length == values.length)
  let mut locked := []
  for (a,e) in args.zip values do
    let f ← h.head.inputs[a.position]?
    if f.param.type == .base .slice && (← s.typeOf e) == .protectedSlice then
      guard (f.param.permission == .inferred)
      locked := f.name::locked
  if locked.isEmpty then return h
  h.viewInstance (h.head.key.1,viewTags h locked)

-- A large header in a local slot is passed by address in the
-- modeled Odin convention. Capture that address in written order.
-- A computed header is already a value. Merely passing one never
-- transfers cleanup authority or makes a mutable parameter.
structure Passed where
  save : Expr
  use : Expr
  indirect : Bool := false

def passActual (s : Scope) (a : Actual) (value : Expr) : Passed :=
  let held : Expr := .name a.saved
  if let .primitive p .load [slot] := value then
    if let some (.cell (.dynamicInts _)) := s.shape slot then
      ⟨slot,.primitive p .load [held],true⟩
    else ⟨value,held,false⟩
  else ⟨value,held,false⟩

-- The element expressions of a local slice literal run in written
-- order. Use an activation-local backing. No owner of a transient
-- argument is present in the value passed to the builtin.
structure SliceLiteral where
  site : Site
  items : List Expr

def sliceLiteral (s : Scope) (read : Reader) (terms : Terms) (contextual := false) :
    Option SliceLiteral := do
  let xs := grouped s.here.weight terms
  let last ← xs.getLast?
  guard (last.text == "{" && ((contextual && xs.dropLast.isEmpty) ||
    scopedType s xs.dropLast == some (.base .slice)))
  let elements := Choice.elements last.body
  let vs ← elements.mapM (expect read (.base .int))
  guard (vs.all (fun e => s.typeOf e == some (.base .int)))
  return ⟨← Calls.region xs,vs⟩

def SliceLiteral.backing (d : SliceLiteral) : Expr :=
  .primitive d.site .localArray [.primitive d.site (.construct d.items.length (.base .int)) d.items]

-- Computed values are not constants even if their result is predictable.
-- The reader has already folded ordinary untyped constant expressions.
def SliceLiteral.words (d : SliceLiteral) : Option (List (BitVec 64)) :=
  d.items.mapM fun e => match e with
    | .literal (.data (.number v)) => some v
    | _ => none

-- For a literal argument the allocated cell belongs to the caller.
-- Capture every operand in written order. The callee receives only a
-- view. Do not end the lifetime here if a result could retain the view.
structure Routed where
  typeWitness : Expr
  passing : Passed
  cleanup : Option Expr := none

def route (s : Scope) (parse : Reader) (h : Header) (a : Actual) : Option Routed := do
  let t ← h.head.inputs[a.position]?
  let ty := t.param.type
  if ty == .base (.info .text) && h.head.pureFn then
    if let [token] := grouped s.here.weight a.expr then
      if Interpolation.tagged token then
        -- Only a checked independent result may outlive this argument.
        guard (h.head.outputs.all (fun r => Helpers.scalar r.type || r.type == .base (.info .text)))
        let (manual,v) ← renderText s parse token
        guard (!manual)
        let held : Expr := .name a.saved
        let saved : Expr := .primitive token.site .scopedOwner [v]
        return ⟨v,⟨saved,held,true⟩,some (.primitive token.site .release [held])⟩
  if ty == .base .slice || ty == .protectedSlice then
    if let some d := sliceLiteral s parse a.expr true then
      guard (h.head.outputs.all (fun r => Helpers.scalar r.type))
      let expose := fun (v : Expr) => if ty == .protectedSlice then
        Resolved.Tree.primitive d.site Operation.protect [v] else v
      if d.items.isEmpty then
        let e := expose (.primitive d.site (.initialize (.base .slice)) [])
        return ⟨e,passActual s a e,none⟩
      let view := fun (e : Expr) => expose (.primitive d.site .view [e])
      let held : Expr := .name a.saved
      return ⟨view d.backing,⟨d.backing,view held,true⟩,some (.primitive d.site .retire [held])⟩
  let e ← argument s parse t a.expr
  return ⟨e,passActual s a e,none⟩

def callAt (s : Scope) (parse : Reader) (p : Site) (h : Header) (terms : List Terms) :
    Option Expr := do
  let source := h
  let h := hereOnly source
  let (types,args) ← associateTypes s h terms
  let known ← if h.staged.isEmpty then some [] else stageKeys parse h args
  let h ← inferHeader s parse h args types known
  let (h,args) := eraseStaged h args known
  let params := h.head.inputs
  let operands ← args.mapM (route s parse h)
  let values := operands.map Routed.typeWitness
  let h ← forAccess s h args values
  let selected := anchored source h.head.key
  let passed := operands.map Routed.passing
  if !passed.any (·.indirect) && args.all (!·.named) && args.length == params.length then
    return .direct p selected values
  let missing := params.zipIdx.filter fun (_,i) => !(args.map Actual.position).contains i
  let extra ← missing.mapM fun (f,i) => do
    let value ← match f.param.supplied with
      | some (_,what) => reflectArgument s h p args what
      | none => do
        let e ← h.fills.lookup f.name
        if let .indirectInts _ := f.param.type then
          pure (.primitive f.binder .passArray [e])
        else pure e
    return (i,value)
  let routed ← Application.reorder (args.map fun a => [a.position])
    (passed.map fun a => [a.use]) params.length extra
  let invokeAt : Expr := .direct p selected routed
  if args.isEmpty then return invokeAt
  let cleanup := operands.filterMap Routed.cleanup
  let body := cleanup.foldr (fun drop use => Resolved.Tree.ensure use drop) invokeAt
  return .local (args.map Actual.saved) (.list (passed.map Passed.save)) body

-- One call-site namespace for builtins. Shadowed names keep the
-- ordinary user call and cannot silently regain a builtin operation.
def builtinName (s : Scope) (name : String) : Bool :=
  (s.here.opened.lookup name).isNone && (s.names.lookup name).isNone &&
  (s.headers.lookup name).isNone && (s.consts.lookup name).isNone &&
  !s.here.catalogue.occupied name

structure ViewArgument where
  value : Expr
  bind : Expr → Expr

def captureView (s : Scope) (read : Reader) (a : Actual) : Option ViewArgument := do
  let p := a.saved.1
  let held : Expr := .name a.saved
  if let some d := sliceLiteral s read a.expr then
    if d.items.isEmpty then
      return ⟨.primitive p (.initialize (.base .slice)) [],id⟩
    return ⟨.primitive p .view [held],fun body =>
      .local [a.saved] d.backing (.ensure body (.primitive p .retire [held]))⟩
  let term ← expect read (.base .slice) a.expr
  return ⟨held,fun body => .local [a.saved] term body⟩

def copyCall (s : Scope) (read : Reader) (f args : Calls.Node) : Option Expr := do
  guard (f.text == "copy" && args.text == "(" && builtinName s f.text)
  let p := Calls.span f.site args.site
  let params : Params := ["dst","src"].map fun n => ⟨n,p,⟨.base .slice,.inferred,none,false⟩⟩
  let [a,b] ← actuals params (Choice.elements args.body) | none
  let left ← captureView s read a
  let right ← captureView s read b
  let routed ← Application.reorder [[a.position],[b.position]] [[left.value],[right.value]] 2 []
  return left.bind (right.bind (.primitive p .copyView routed))

-- The mutable header is addressed once. Value operands are completed
-- in written order before a builtin observes the current header.
def dynamicCall (s : Scope) (parse : Reader) (f args : Calls.Node) : Option Expr := do
  guard (args.text == "(" && !s.here.head.pureFn && builtinName s f.text)
  let p := Calls.span f.site args.site
  let groups := Choice.elements args.body
  if f.text == "make" then
    let ty::rest := groups | none
    guard (rest.length ≤ 2 && (← scopedType s ty) == .dynamicInts false)
    return .primitive p (.dynamic .make) (← rest.mapM (expect parse (.base .int)))
  if f.text == "cap" then
    let [one] := groups | none
    let value ← (← parse none one).tree
    guard ((← s.typeOf value) == .dynamicInts false)
    return .primitive p (.dynamic .capacity) [value]
  let (amp::name)::rest := groups | none
  guard (amp.text == "&")
  let (_,d) ← named s name
  guard (!d.fixed && d.kind == .cell (.dynamicInts false))
  let slot : Expr := .name d.key
  if f.text == "append" then
    guard (!rest.isEmpty)
    if let [dots::src] := rest then
      if dots.text == ".." then
        let a ← captureView s parse ⟨0,false,src,(← Calls.region src,[])⟩
        return a.bind (.primitive p (.dynamic (.append true)) [slot,a.value])
    let elements ← rest.mapM (expect parse (.base .int))
    return .primitive p (.dynamic (.append false)) (slot::elements)
  if f.text == "pop" || f.text == "clear" then
    guard rest.isEmpty
    let which := if f.text == "pop" then Grow.Op.pop else .clear
    return .primitive p (.dynamic which) [slot]
  guard (f.text == "reserve" || f.text == "resize")
  let [count] := rest | none
  let which := if f.text == "reserve" then Grow.Op.reserve else .resize
  return .primitive p (.dynamic which) [slot,← expect parse (.base .int) count]

-- Literal-derived typed integers still have compile-time range checks.
-- A stored value crosses the boundary here. Runtime arithmetic is
-- width-limited, and a name or a load must never become a constant
-- simply because its current value is known to the simulator.
def knownIntegral : Expr → Option Int
  | .literal (.nativeWord _ n) => some n
  | .literal (.data (.number n)) => some n.toInt
  | .primitive _ (.scalar (.relabel ..)) [v]
  | .primitive _ (.scalar (.integral _)) [v]
  | .primitive _ (.ascribe _) [v] => knownIntegral v
  | .primitive _ (.scalar (.calculate op)) [a,b] => do
    Scalars.arithmetic op (← knownIntegral a) (← knownIntegral b)
  | _ => none

def within (ty : Abi) (n : Int) : Bool :=
  match ty.storage with
  | .base .int => decide (-2^63 ≤ n && n < 2^63)
  | .nativeWord w => w.fits n
  | _ => true

def checkedMath (t : Abi) (op : String) (a b : Expr) : Bool :=
  match knownIntegral a,knownIntegral b with
  | some x,some y => (Scalars.arithmetic op x y).any (within t)
  | _,some 0 => op != "/" && op != "%"
  | _,_ => true

-- Type arguments and their concrete spellings share the same explicit
-- conversion. The type of a nonliteral is established before an operator
-- is chosen. A typed integer reaches the target floating lattice once.
def convertAt (s : Scope) (read : Reader) (p : Site) (ty : Abi) (groups : List Terms) :
    Option Operand := do
  let [one] := groups | none
  let v ← read (some ty) one
  if ty.members.isSome then
    if let .exact x := v then
      let n ← match x with
        | .whole n => some n
        | .decimal r _ => if r.den == 1 then some r.num else none
        | .flag b => some (if b then 1 else 0)
      let raw ← (Operand.exact (.whole n)).rawAt ty.storage
      return .term (relabel p ty.storage ty raw)
  if let .exact (.flag b) := v then
    if ty.storage == .base .int then
      return .term (relabel p ty.storage ty (integer (if b then 1 else 0)))
  let .term e := v | return .term (← v.atType ty)
  let source ← s.typeOf e
  if source == ty then return .term e
  if let some n := knownIntegral e then guard (within ty n)
  let e := relabel p source source.storage e
  let raw ← if ty.storage == source.storage then some e else
    match ty.storage,source.storage with
    | .floating w,.floating _ | .floating w,.base .int | .floating w,.nativeWord _ =>
      some (.primitive p (.floatCast w) [e])
    | .base .int,.floating _ => some (.primitive p .floatInteger [e])
    | .base .int,.base .bool => some (.conditional e (integer 1) (integer 0))
    | .base .bool,.base .int => some (.primitive p (.binary .ne) [e,integer 0])
    | .base .int,.nativeWord _ => some (.primitive p (.scalar (.integral .integer)) [e])
    | .nativeWord w,_ => some (.primitive p (.scalar (.integral (.word w))) [e])
    | _,_ => none
  return .term (relabel p ty.storage ty raw)

def invoke (s : Scope) (read : Reader) (f args : Calls.Node) : Option Operand := do
  guard (args.text == "(")
  let groups := Choice.elements args.body
  -- A constant alias is a statically known callback value. Resolve
  -- it in this lexical scope before consulting the package table.
  if (s.names.lookup f.text).isSome || (s.consts.lookup f.text).isSome then
    let target ← (← atom s f).tree
    let .base (.callback a) ← s.typeOf target | none
    guard ((!s.here.head.pureFn || a.pureFn) && groups.length == a.inputs.length)
    let values ← (groups.zip a.inputs).mapM fun (ts,x) => expect read (.base x.type) ts
    return .term (.callback (Calls.span f.site args.site) a.pureFn target values)
  if let some witness := boundType s.here.head.key f.text then
    return ← convertAt s read (Calls.span f.site args.site) (← typeWitness s.here.catalogue witness.ty) groups
  if let some ty := s.here.catalogue.scalars.lookup f.text <|>
      (s.here.catalogue.names.lookup f.text).map Abi.base then
    if ty.reprOf.isSome then return ← convertAt s read (Calls.span f.site args.site) ty groups
  if f.text == "bool" && builtinName s f.text then
    return ← convertAt s read (Calls.span f.site args.site) (.base .bool) groups
  if f.text == "int" && builtinName s f.text then
    return ← convertAt s read (Calls.span f.site args.site) (.base .int) groups
  if let some (.floating w) := typeName f.text then
    guard (builtinName s f.text)
    return ← convertAt s read (Calls.span f.site args.site) (.floating w) groups
  if let some w := WordType.read f.text then
    guard (builtinName s f.text)
    return ← convertAt s read (Calls.span f.site args.site) (.nativeWord w) groups
  if let some op := dynamicCall s read f args then return .term op
  if f.text == "copy" && builtinName s f.text then
    return .term (← copyCall s read f args)
  if f.text == "len" && builtinName s f.text then
    let [one] := groups | none
    let x ← read none one
    if let .text t := x then return .exact (.whole t.bytes.length)
    let e ← x.tree
    match ← s.typeOf e with
    | .fixed count _ => return .exact (.whole count)
    | .rows .. | .literalSpan _ | .dynamicInts _ | .base .slice | .protectedSlice | .base (.table _) | .base (.info .text) =>
      return .term (.primitive (Calls.span f.site args.site) .length [e])
    | _ => none
  else
    guard f.id
    let h ← s.headers.lookup f.text
    -- Direct proc edges from a fn require the retained graph's
    -- helper-effect judgment, including every transitive call.
    return .term (← callAt s read (Calls.span f.site args.site) h groups)

-- A named array's place is borrowed at its own identity. The array
-- value path deliberately never borrows from a temporary copy.
def arrayPlace (s : Scope) (xs : Terms) : Option (Nat × Expr × Bool) := do
  let (x,d) ← named s xs
  let .cell (.fixed count (.base .int)) := d.kind | none
  let view : Expr := .primitive x.site .view [.name d.key]
  return (count,if d.fixed then .primitive x.site .protect [view] else view,d.fixed)

def endpoints (key : Terms) : Option (Calls.Subscript × List Terms) := do
  match Calls.split ":" key with
  | [xs] => do guard (!xs.isEmpty); pure (.item,[xs])
  | [lo,hi] => pure (.range (!lo.isEmpty) (!hi.isEmpty),[lo,hi].filter (!·.isEmpty))
  | _ => none

-- Reject coverage for a statically bad endpoint. The declaration of
-- a known extent does not make a dynamic operand a compile-time value.
def constantEndpoint (n : Option Nat) (item native : Bool) (i : Int) :
    Option (Option Int) := do
  guard (!native || 0 ≤ i)
  if let some count := n then
    let k := if native then i else Calls.position count i
    guard (0 ≤ k && (if item then k < count else k ≤ (count : Int)))
    return some k
  -- Two absolute constants have a known order even without the
  -- extent. A relative offset on a dynamic header must wait for it.
  return if i < 0 then none else some i

def indexArg (read : Reader) (n : Option Nat) (item native : Bool)
    (xs : Terms) : Option (Expr × Option Int) := do
  let x ← read (some (.base .int)) xs
  let v ← x.atType (.base .int)
  -- Odin forbids a statically negative sequence index even when the
  -- extent is dynamic. This is not a restriction on signed map keys.
  if let .literal (.data (.number i)) := v then
    return (v,← constantEndpoint n item native i.toInt)
  return (v,none)

def subscript (s : Scope) (read : Reader) (base : Terms) (key : Calls.Node)
    (destination : Bool) : Option Expr := do
  guard (key.text == "[" && !base.isEmpty)
  let (form,groups) ← endpoints key.body
  let item := form == .item
  let native := s.here.catalogue.odinBounds
  let p ← Calls.region (base ++ [key])
  -- Take an address first. Read the element only after the index
  -- expression, which may itself modify the array through an alias.
  if let some (_,d) := named s base then
    if let .value (.indirectInts n) := d.kind then
      guard (item && !destination)
      let [arg] := groups | none
      let (i,_) ← indexArg read (some n) true native arg
      return .primitive p (.parameterItem native) [.name d.key,i]
  let (target,len,ty) ← match arrayPlace s base with
    | some (n,v,locked) =>
      some (v,some n,if locked then Abi.protectedSlice else .base .slice)
    | none => do
      let e ← (← read none base).tree
      let t ← s.typeOf e
      pure (e,match t with | .fixed n _ => some n | _ => none,t)
  let (target,ty) := match ty with
    | .dynamicInts _ => (Resolved.Tree.primitive p (Operation.dynamic (.view false)) [target],Abi.base .slice)
    | _ => (target,ty)
  let keys ← groups.mapM (indexArg read len item (native && ty != .base (.table .pairs)))
  if let [(_,some lo),(_,some hi)] := keys then guard (lo ≤ hi)
  let args := target :: keys.map Prod.fst
  match ty with
  | .base (.table .pairs) =>
    guard (item && !destination)
    return .primitive p .lookupKey args
  | .base (.table .growing) =>
    guard (!destination)
    let seq : Expr := .primitive p .sequenceView [target]
    return .primitive p (if item then .observe native else .subscript native form)
      (seq :: keys.map Prod.fst)
  | .fixed .. =>
    guard (item && !destination)
    return .primitive p (.element native) args
  | .rows _ locked =>
    guard (!destination || (item && !locked))
    let loc : Expr := .primitive p (.subscript native form) args
    if item && !locked && !destination then return .primitive p .load [loc]
    return loc
  | .base .slice =>
    guard (item || !destination)
    let location : Expr := .primitive p (.subscript native form) args
    if item && !destination then return .primitive p .load [location]
    return location
  | .protectedSlice =>
    guard (!destination)
    return .primitive p (if item then .observe native else .subscript native form) args
  | _ => none

-- Look up the root in the file owning the procedure, even when its
-- caller used a different name for the same package. Local bindings
-- take precedence over both namespace and selected names.
def imported (s : Scope) (xs : Terms) : Option (Site × String × Calls.Node) := do
  let root::tail := xs | none
  guard ((s.names.lookup root.text).isNone && (s.consts.lookup root.text).isNone &&
    (s.headers.lookup root.text).isNone)
  let (member,args) ← match tail with
    | [args] => some (none,args)
    | [dot,field,args] => do guard (dot.text == "."); pure (some field.text,args)
    | _ => none
  guard (args.text == "(")
  let found ← Opened.resolve Opened.core s.here.opened root.text member
  return (Calls.span root.site args.site,found.site.1,args)

-- Integer bound queries retain the queried machine type, including
-- int's separate identity from i64 on the reference platform.
-- Resolve units and services by the imported declaration's identity,
-- including renames and selective imports. A local binding wins.
def durationUnit : String → Option Int
  | "core:time/Nanosecond" => some 1
  | "core:time/Microsecond" => some 1000
  | "core:time/Millisecond" => some 1000000
  | "core:time/Second" => some 1000000000
  | "core:time/Minute" => some 60000000000
  | "core:time/Hour" => some 3600000000000
  | "core:time/MIN_DURATION" => some (-2^63)
  | "core:time/MAX_DURATION" => some (2^63-1)
  | _ => none

def timeValue (s : Scope) (xs : Terms) : Option Operand := do
  let (root,member) ← match xs with
    | [f] => some (f,none)
    | [f,dot,name] => do guard (dot.text == "."); pure (f,some name.text)
    | _ => none
  guard ((s.names.lookup root.text).isNone && (s.consts.lookup root.text).isNone &&
    (s.headers.lookup root.text).isNone)
  let d ← Opened.resolve Opened.core s.here.opened root.text member
  let n ← durationUnit d.site.1
  let t := Abi.duration
  return .term (relabel (← Calls.region xs) t.storage t (.literal (.nativeWord ⟨true,64⟩ n)))

-- Resolve by declaration, then bind labels separately from evaluation.
-- Only statically known options may disappear from evaluation.
def formatCall (s : Scope) (read : Reader) (xs : Terms) : Option Operand := do
  let (site,key,args) ← imported s xs
  guard (key.startsWith "thor:format/" && !s.here.head.pureFn)
  let eval := Choice.literalValue (staticCases s) s.here.weight
  let sel ← FormatCall.resolve eval key (Choice.elements args.body)
  let p ← Calls.region sel.value
  let (value,temporary) ← (show Option (Expr × Bool) from do
    if let [token] := grouped s.here.weight sel.value then
      if Interpolation.tagged token then
        let (manual,v) ← renderText s read token
        guard (!manual)
        return (v,true)
    return (← (← read none sel.value).tree,false))
  guard (FormatCall.admissible sel (← s.typeOf value))
  let (q,width) ← match sel.width with
    | none => some (site,integer 0)
    | some ts => do
      let operand ← expect read (.base .int) ts
      guard ((← s.typeOf operand) == .base .int)
      pure (← Calls.region ts,operand)
  guard (p != q)
  return .term (FormatCall.capture site p q sel.spec sel.widthFirst temporary value width)

def timeCall (s : Scope) (read : Reader) (xs : Terms) : Option Operand := do
  let (p,id,args) ← imported s xs
  let groups := Choice.elements args.body
  if id == "core:time/Duration" then return ← convertAt s read p .duration groups
  guard (id == "core:time/duration_seconds")
  let [one] := groups | none
  return .term (.primitive p (.scalar .seconds) [← expect read .duration one])

def integerLimit (high : Bool) (t : Abi) : Option Operand := do
  let w ← match t with
    | .base .int => some (WordType.mk true 64)
    | .nativeWord w => some w
    | _ => none
  let bound : Int := 2 ^ (if w.signed then w.width - 1 else w.width)
  let v := if high then bound - 1 else if w.signed then -bound else 0
  return .term (← (Operand.exact (.whole v)).atType t)

-- A fresh literal may be observed as a span only where its backing
-- cannot be separately addressed. Ordinary int bindings still use the
-- allocation and alias rules in literalBinding. An inline argument
-- occupies a distinct anonymous backing for the duration of the call.
def spanLiteral (s : Scope) (parse : Reader) (xs : Terms) (inlineArg : Bool) :
    Option Expr := do
  let fields ← xs.getLast?
  let dim::rest := xs.dropLast | none
  guard (fields.text == "{" && dim.text == "[" && dim.body.isEmpty)
  let ty ← scopedType s rest
  guard (Extrema.orderedType ty && (inlineArg || ty != .base .int))
  let items ← (Choice.elements fields.body).mapM (expect parse ty)
  guard (items.all fun e => s.typeOf e == some ty)
  return .primitive (← Calls.region xs) (.literalSpan ty) items

structure Candidate where
  kind : Collection.Spread
  element : Option Abi
  value : Operand

def extremeCandidate (s : Scope) (parse : Reader) (xs : Terms) : Option Candidate := do
  let op::rest := xs | none
  if op.text == "**" then
    let v ← (← parse none rest).tree
    let .fixed n ty ← s.typeOf v | none
    return ⟨.fixed n,some ty,.term v⟩
  if op.text == ".." then
    let v ← spanLiteral s parse (grouped s.here.weight rest) true <|>
      ((parse none rest).bind Operand.tree)
    let t ← Extrema.spreadElement (← s.typeOf v)
    return ⟨.slice,some t,.term v⟩
  let v ← parse none xs
  if let .term e := v then return ⟨.scalar,some (← s.typeOf e),v⟩
  return ⟨.scalar,none,v⟩

-- Scalar-only untyped operands remain exact, even when the result
-- is subsequently used as a seed for a narrower sequence.
def exactExtremum (high : Bool) (inputs : List Operand) : Option Operand := do
  let first::rest := inputs | none
  rest.foldlM (fun a b => do
    match a,b with
    | .exact x,.exact y =>
      let l ← Untyped.number x
      let r ← Untyped.number y
      let left := if l == r then Untyped.negative x != high
        else if high then decide (l > r) else decide (l < r)
      if Untyped.natural x == .integer && Untyped.natural y == .integer then
        return if left then a else b
      let z := if left then x else y
      return .exact (Untyped.dec (if left then l else r) (Untyped.negative z))
    | .text x,.text y =>
      let left ← Search.bytes (if high then .gt else .lt) x.bytes y.bytes
      return if left then a else b
    | _,_ => none) first

def extremeCall (s : Scope) (parse : Reader) (xs : Terms) : Option Operand := do
  let pick := do
    let [f,args] := xs | none
    guard (["min","max"].contains f.text && builtinName s f.text && args.text == "(")
    pure (Calls.span f.site args.site,f.text == "max",args)
  let (p,high,args) ← pick <|> (do
    let (p,key,args) ← imported s xs
    guard (["core:math/min","core:math/max"].contains key)
    pure (p,key == "core:math/max",args))
  let args := Choice.elements args.body
  if let [[name]] := args then
    if let some t := typeName name.text then
      guard (builtinName s name.text)
      return ← integerLimit high t
  let items ← args.mapM (extremeCandidate s parse)
  let kinds := items.map Candidate.kind
  let _ ← Collection.reductionShape kinds
  let some elem := items.findSome? Candidate.element |
    exactExtremum high (items.map Candidate.value)
  guard (Extrema.orderedType elem && items.all (fun x => x.element.all (· == elem)))
  let values ← items.mapM fun x => x.value.atType elem
  return .term (.primitive p (.extreme high false elem kinds) values)

-- The optional port belongs to the outer producer alone. Never
-- distribute a destination arity to nested calls or sibling operands.
def demandPair : Expr → Expr
  | .local keys init (.primitive p (.parseSigned false) vs) =>
    .local keys init (.primitive p (.parseSigned true) vs)
  | .primitive p (.parseSigned false) vs => .primitive p (.parseSigned true) vs
  | .primitive p (.extreme high false elem kinds) vs =>
    .primitive p (.extreme high (kinds.contains .slice) elem kinds) vs
  | e => e

def typeQuery (s : Scope) (parse : Reader) (xs : Terms) : Option Abi := do
  let [f,args] := grouped s.here.weight xs | none
  guard (f.text == "type_of" && builtinName s f.text && args.text == "(")
  let [one] := Choice.elements args.body | none
  s.typeOf (← (← parse none one).tree)

def typeEquality (s : Scope) (parse : Reader) (l r : Terms) : Option Bool := do
  if let some a := typeQuery s parse l then
    let b ← typeQuery s parse r <|> scopedType s r
    return a == b
  let b ← typeQuery s parse r
  let a ← scopedType s l
  return a == b

-- Resolve mixed untyped and typed arithmetic before dropping the
-- identity. Both operands of a comparison must share the exact type.
def marked (s : Scope) : Operand → Option Abi
  | .term e => do
    let ty ← s.typeOf e
    match ty with
    | .named .. | .nativeWord _ => return ty
    | _ => none
  | _ => none

def inRepresentation (s : Scope) (p : Site) (t : Abi) (a : Operand) : Option Expr := do
  let e ← a.atType t
  if let .term _ := a then guard (s.typeOf e == some t)
  return relabel p t t.storage e

def markedBinary (s : Scope) (t : Abi) (op : Calls.Node) (a b : Operand) : Option Operand := do
  let x ← inRepresentation s op.site t a
  let y ← inRepresentation s op.site t b
  let r ← t.reprOf
  if ["==","!=","<","<=",">",">="].contains op.text then
    return .term (.primitive op.site (.binary (← Calls.infixOp op.text)) [x,y])
  let e : Expr ← match r with
    | .word _ | .integer => do
      guard (["+", "-", "*", "/", "%"].contains op.text && checkedMath t op.text x y)
      pure (.primitive op.site (.scalar (.calculate op.text)) [x,y])
    | .binary _ => do
      if op.text == "/" then pure (.primitive op.site .floatDivide [x,y])
      else
        guard (["+", "-", "*"].contains op.text)
        pure (.primitive op.site (.binary (← Calls.infixOp op.text)) [x,y])
    | .flag => do
      guard (["&&","||"].contains op.text)
      (← binary (.term x) (.term y) op).tree
  return .term (relabel op.site t.storage t e)

def markedUnary (s : Scope) (t : Abi) (op : Calls.Node) (a : Operand) : Option Operand := do
  let x ← inRepresentation s op.site t a
  let r ← t.reprOf
  if op.text == "+" && r != .flag then return .term (← a.tree)
  let e : Expr ← match r with
    | .binary _ => do guard (op.text == "-"); pure (.primitive op.site .floatNeg [x])
    | .flag => do guard (op.text == "!"); pure (.primitive op.site .negate [x])
    | _ => do
      guard (op.text == "-")
      if let some n := knownIntegral x then guard (within t (-n))
      pure (.primitive op.site (.scalar (.calculate "-")) [.literal (← Fixed.zero t.storage),x])
  return .term (relabel op.site t.storage t e)

-- The native allocator has an optional error port. This branch is
-- the successful, single-result case. Keep an explicit error binding
-- or a custom allocator outside it. The byte count must fit before
-- allocating, including for dependent constant lengths.
def newSlice (s : Scope) (read : Reader) (xs : Terms) : Option Expr := do
  if let [op,args] := xs then
    if op.text == "make" && args.text == "(" && builtinName s op.text then
      let [ty,len] := Choice.elements args.body | none
      let op ← match ← scopedType s ty with
        | .base .slice => some Operation.makeView
        | .rows depth false => if s.here.head.pureFn then none else some (.makeRows depth)
        | _ => none
      let n ← expect read (.base .int) len
      guard ((← s.typeOf n) == .base .int)
      return .primitive (← Calls.region xs) op [n]
  let (p,key,args) ← imported s xs
  let sorted := key == "thor:basic/sorted"
  guard (key == "core:slice/clone" || (sorted && !s.here.head.pureFn))
  let [arg] ← associate ["data"] (Choice.elements args.body) | none
  guard (sorted || !arg.named)
  let input ← captureView s read arg
  return input.bind (.primitive p (if sorted then .sortedView else .cloneView) [input.value])

def sequenceCall (s : Scope) (read : Reader) (xs : Terms) : Option Expr := do
  guard (!s.here.head.pureFn)
  let (p,key,args) ← imported s xs
  if key == "thor:basic/_int" then
    let args ← associate ["s","base"] (Choice.elements args.body)
    let values ← args.mapM fun a =>
      expect read (if a.position == 0 then .base (.info .text) else .base .int) a.expr
    -- Preserve the written order even when the base is supplied first.
    match args.map Actual.position, values with
    | [0],[v] => return .primitive p (.parseSigned false) [v,integer 0]
    | [0,1],_ => return .primitive p (.parseSigned false) values
    | [1,0],_ =>
      let [base,text] := args | none
      return .local [base.saved,text.saved] (.list values)
        (.primitive p (.parseSigned false) [.name text.saved,.name base.saved])
    | _,_ => none
  let [arg] := Choice.elements args.body | none
  let op ← [("thor:basic/sum",Operation.sumView),("core:slice/reverse",.reverseView)].lookup key
  return .primitive p op [← (← read none arg).tree]

-- Select by file-local package identity, including a renamed package
-- or selected member. An untyped integer alone does not determine the
-- overloaded native sqrt. An untyped decimal defaults to f64.
def mathCall (s : Scope) (read : Reader) (xs : Terms) : Option Operand := do
  let (p,key,args) ← imported s xs
  guard (key == "core:math/sqrt")
  let [one] := Choice.elements args.body | none
  let value ← (← read none one).tree
  let .floating _ ← s.typeOf value | none
  return .term (.primitive p .floatRoot [value])

def stringCall (s : Scope) (read : Reader) (xs : Terms) : Option Operand := do
  let (p,key,args) ← imported s xs
  if key == "core:strings/clone" then
    let [a] := Choice.elements args.body | none
    return .term (.primitive p .cloneText [← expect read (.base (.info .text)) a])
  let atEnd ← [("core:strings/has_prefix",false),("core:strings/has_suffix",true)].lookup key
  let [a,b] := Choice.elements args.body | none
  let recognize := expect read (.base (.info .text))
  return .term (.primitive p (.affix atEnd) [← recognize a,← recognize b])

def fieldLocation (c : SourceTypes) (p : Site) (field : Calls.Field) (loc : Expr) : Expr :=
  let sub : Expr := .primitive p (.fieldPlace field) [loc]
  match InlineScalar.resolve c.slots field.ty with
  | some t => .primitive p (.slotField t) [sub]
  | none => sub

def fieldValue (c : SourceTypes) (p : Site) (field : Calls.Field) (locks : List Nat) (e : Expr) : Expr :=
  let sub : Expr := .primitive p (.field field (Records.readPart locks field == .protectedSlice)) [e]
  match InlineScalar.resolve c.slots field.ty with
  | some t => .primitive p (.readField t) [sub]
  | none => sub

-- Both p.field and p^.field can address the pointee even when
-- the pointer binding itself is fixed. Never strip ^ on a value.
def recordRoot (s : Scope) (terms : Terms) : Option Expr := do
  let xs := grouped s.here.weight terms
  let path := if xs.getLast?.any (·.text == "^") then xs.dropLast else xs
  let (root,d) ← named s path
  let .value (.pointer (.record _)) := d.kind | none
  return .primitive root.site .dereference [.name d.key]

-- Projection of a writable path retains its location rather than
-- rebuilding an enclosing value from a stale copy of its other fields.
def memberPlace (s : Scope) : Nat → Terms → Option Expr
  | 0,_ => none
  | k+1,ts => do
    let xs := grouped s.here.weight ts
    if let [name] := xs then
      let d ← s.names.lookup name.text
      guard (!d.fixed)
      return .name d.key
    let name::dot::base := xs.reverse | none
    guard (dot.text == ".")
    let loc ← recordRoot s base.reverse <|> memberPlace s k base.reverse
    let .cell parent ← s.shape loc | none
    let (shape,_) ← Records.split parent
    let field ← getField s.here.catalogue shape name
    let p ← Calls.region xs
    return fieldLocation s.here.catalogue p field loc

-- A named argument changes only routing. Capture all three operands
-- before replacing an owner, even when the numerator reads the target.
-- A dereference is a place. Keep it separate from its read so that a
-- target expression runs once, even in an update or simultaneous store.
def pointerPlace (s : Scope) (parse : Reader) (xs : Terms) : Option Expr := do
  let star ← xs.getLast?
  guard (star.text == "^" && xs.length > 1)
  let ptr ← (← parse none xs.dropLast).tree
  let .pointer _ ← s.typeOf ptr | none
  return .primitive (← Calls.region xs) .dereference [ptr]

def writable (s : Scope) (parse : Reader) (xs : Terms) : Option (Expr × Abi) := do
  let terms := grouped s.here.weight xs
  let last ← terms.getLast?
  let loc ← if last.text == "[" then subscript s parse terms.dropLast last true
    else if last.text == "^" then pointerPlace s parse terms
    else memberPlace s s.here.weight terms
  let .cell ty ← s.shape loc | none
  return (loc,ty)

def numericPlace (s : Scope) (xs : Terms) : Option Expr := do
  let amp::tail := xs | none
  guard (amp.text == "&")
  let loc ← memberPlace s s.here.weight tail
  let .cell (.big _) ← s.shape loc | none
  return loc

def bigInput (s : Scope) (p : Site) (x : Operand) : Option Expr := do
  if let .term e := x then
    match ← s.typeOf e with
    | .base .int | .nativeWord _ => return .primitive p (.exactOp .fromInt) [e]
    | .big .integer => return e
    | _ => none
  x.atType (.big .integer)

-- Distinguish a statically invalid source operation from a runtime
-- failure. Inspect only arithmetic over constants, never a load/call.
def knownNumber : Expr → Option Numbers.Number
  | .literal (.big n) => some n
  | .primitive _ (.exactOp (.unary op)) [x] => do Numbers.unary op (← knownNumber x)
  | .primitive _ (.exactOp (.binary op)) [x,y] => do
    guard (["+","-","*","/","%","%%"].contains op)
    Numbers.binary op (← knownNumber x) (← knownNumber y)
  | _ => none

def sourceDomain (op : String) (rhs : Expr) : Bool :=
  match knownNumber rhs with
  | none => true
  | some v =>
    if ["/","%","%%"].contains op then v.asRat != 0
    else if ["**","<<",">>"].contains op && v.kind == .integer then decide (v.asRat ≥ 0)
    else true

def ratioCall (s : Scope) (read : Reader) (p : Site) (mode : Option Bool) (ctor : Bool)
    (groups : List Terms) : Option Expr := do
  let labels := mode.toList.map (fun _ => "target") ++ ["numerator","denominator"]
  guard (groups.length == labels.length)
  let args ← associate labels groups
  let values ← args.mapM fun a => do
    if mode.isSome && a.position == 0 then numericPlace s a.expr
    else
      let x ← read none a.expr
      if ctor then
        let v ← x.tree <|> x.atType (.big .integer)
        if s.typeOf v == some (.base (.info .text)) then return v
      let e ← bigInput s (← Calls.region a.expr) x
      if ctor && a.position == 1 then guard (sourceDomain "/" e)
      return e
  let routed ← Application.reorder (args.map fun a => [a.position])
    (args.map fun a => [Resolved.Tree.name a.saved]) labels.length []
  let strings := ctor && values.all (fun v => s.typeOf v == some (.base (.info .text)))
  let op := if strings then Big.Op.parsePair else (mode.map Big.Op.setFraction).getD .fraction
  return .local (args.map Actual.saved) (.list values) (.primitive p (.exactOp op) routed)

def bigCast (s : Scope) (read : Reader) (p : Site) (k : Numbers.Kind) (arg : Terms) :
    Option Expr := do
  let x ← read (some (.big k)) arg
  if let .term e := x then
    let ty ← s.typeOf e
    if ty == .big k then return e
    if ty == .base (.info .text) then return .primitive p (.exactOp (.parse k)) [e]
    let i ← bigInput s p x
    if k == .integer then return i
    return .primitive p (.exactOp .rational) [i]
  if let .text _ := x then return .primitive p (.exactOp (.parse k)) [← x.tree]
  x.atType (.big k)

-- Resolve the actual package or an unshadowed Thor constructor.
-- By-value arguments are immutable snapshots. Only pointer operations
-- get the slot itself. The normal formation judgment checks each use.
def numericCall (s : Scope) (read : Reader) (xs : Terms) : Option Expr := do
  if let [f,args] := xs then
    if args.text == "(" && ["Integer","Rational"].contains f.text && builtinName s f.text then
      let p := Calls.span f.site args.site
      let gs := Choice.elements args.body
      if f.text == "Rational" && gs.length == 2 then return ← ratioCall s read p none true gs
      let [arg] := gs | none
      return ← bigCast s read p (if f.text == "Integer" then .integer else .rational) arg
  let (p,key,args) ← imported s xs
  let gs := Choice.elements args.body
  if key == "thor:big/fraction" then return ← ratioCall s read p none false gs
  if key == "thor:big/set_fraction" || key == "thor:big/try_set_fraction" then
    return ← ratioCall s read p (some (key == "thor:big/try_set_fraction")) false gs
  if key == "thor:big/destroy" then
    let [arg] := gs | none
    return .primitive p (.exactOp .destroy) [← numericPlace s arg]
  let op ← [("thor:big/parse_integer",Big.Op.parse .integer),("thor:big/parse_rational",.parse .rational),
    ("thor:big/parse_fraction",.parsePair),("thor:big/to_string",.toText),("thor:big/is_zero",.isZero),("thor:big/equal",.equal),
    ("thor:big/numerator",.part "numerator"),("thor:big/denominator",.part "denominator"),
    ("thor:big/clone",.unary "+")].lookup key
  return .primitive p (.exactOp op) (← gs.mapM fun ts => (read none ts).bind Operand.tree)

def magnitude (s : Scope) : Operand → Option Abi
  | .term t => do
    let .big k ← s.typeOf t | none
    return .big k
  | _ => none

def floatWidth (s : Scope) : Operand → Option Floating.Width
  | .term e => do
    let .floating w ← s.typeOf e | none
    return w
  | _ => none

-- Integer division in two untyped operands truncates toward zero.
-- Keep a decimal ratio exact until the consumer requests a width.
def divideConstants (a b : Untyped.Scalar) : Option Operand := do
  let x ← Untyped.number a
  let y ← Untyped.number b
  guard (y != 0)
  if let (.whole i,.whole j) := (a,b) then return .exact (.whole (i.tdiv j))
  return .exact (Untyped.dec (x/y) (Untyped.negative a != Untyped.negative b))

-- Equality inherits Odin's array-place semantics. A direct read
-- of a stored array or an indirect parameter gives the comparison
-- its original place. Scalars and computed arrays retain their value.
def comparisonLeft (s : Scope) (e : Expr) : Expr :=
  match e with
  | .primitive _ .load [loc] =>
    match s.shape loc with
    | some (.cell (.fixed _ (.base .int))) => loc
    | _ => e
  | .primitive _ .receiveArray [loc] =>
    match s.shape loc with
    | some (.value (.indirectInts _)) => loc
    | _ => e
  | _ => e

-- Arithmetic inherits an exact destination. Comparisons derive the
-- numeric domain from their operands, never from the Boolean result.
def numericBinary (s : Scope) (read : Reader) (goal : Option Abi) (l r : Terms)
    (op : Calls.Node) : Option Operand := do
  if ["==","!="].contains op.text then
    if let some same := typeEquality s read l r then
      return .exact (.flag (same == (op.text == "==")))
  let wanted := match goal with
    | some (.big k) => some (Abi.big k)
    | _ => none
  -- Resolve a leading implicit selector using its typed peer. Only
  -- formation inspects the peer here. The tree keeps left-to-right
  -- evaluation, and neither operand is read twice.
  if implicitMember l then
    let b ← read wanted r
    let t ← marked s b
    guard t.members.isSome
    return ← markedBinary s t op (← read (some t) l) b
  let a ← read wanted l
  let context := if implicitMember r then marked s a <|> wanted else wanted
  if ["==","!="].contains op.text && r.map Calls.Node.text == [".","Division_by_Zero"] &&
      !context.any (·.members.isSome) then
    return .term (.primitive op.site (.exactOp (.errorIs (op.text == "=="))) [← a.tree])
  let b ← read context r
  if let some ty := wanted <|> magnitude s a <|> magnitude s b then
    let rhs ← b.atType ty
    guard (sourceDomain op.text rhs)
    return .term (.primitive op.site (.exactOp (.binary op.text)) [← a.atType ty,rhs])
  if let some t := marked s a <|> marked s b then
    return ← markedBinary s t op a b
  if let some w := floatWidth s a <|> floatWidth s b then
    let lhs ← a.atType (.floating w)
    let rhs ← b.atType (.floating w)
    let code ← if op.text == "/" then some Operation.floatDivide
      else (Calls.infixOp op.text).map Operation.binary
    return .term (.primitive op.site code [lhs,rhs])
  if op.text == "/" then
    let (.exact x,.exact y) := (a,b) | none
    return ← divideConstants x y
  if ["==","!="].contains op.text then
    if let .term e := a then return ← binary (.term (comparisonLeft s e)) b op
  binary a b op

def ternary (testReader read : Reader) (goal : Option Abi) (xs : Terms) : Option Operand := do
  let test := xs.takeWhile (·.text != "?")
  let _::arms := xs.drop test.length | none
  let i ← Calls.Decision.colon arms 0
  let c ← expect testReader (.base .bool) test
  let arm := fun ts => match goal with
    | some t => expect read t ts
    | none => (read none ts).bind Operand.tree
  return .term (.conditional c (← arm (arms.take i)) (← arm (arms.drop (i+1))))

-- The host graph serializes a string to bytes and retires its private
-- owner. A local runtime materialization acquires a separate target
-- owner. A constant declaration instead binds the literal bytes.
def publishStage (isConstant : Bool) (p : Site) (v : Item) : Expr :=
  if !isConstant then
    match v with
    | .data (.record raw) =>
      if (Calls.chunk (.record raw)).isSome then .primitive p .cloneText [.literal v]
      else .literal v
    | _ => .literal v
  else .literal v

def layer (s : Scope) (read : Reader) (goal : Option Abi) (xs : Terms) : Option Operand := do
  if xs.any (·.text == "?") then return ← ternary read read goal xs
  -- Project only precedence here. Dispatch on the original operator
  -- with both unmodified subtrees and the original span.
  let ranks := xs.map fun t =>
    if ["%","%%","/","<<",">>","&","&~"].contains t.text then Calls.Node.mk "*" t.site []
    else if ["|","~"].contains t.text then Calls.Node.mk "+" t.site [] else t
  if let some (_,i) := Calls.weakest ranks then
    let op ← xs[i]?
    return ← numericBinary s read goal (xs.take i) (xs.drop (i+1)) op
  if let hash::tag::rhs := xs then
    if hash.text == "#" && tag.text == "run" then
      guard (hash.site.2.2 == tag.site.2.1)
      if let some call := extremeCall s read rhs <|> mathCall s read rhs then
        return .term (publishStage s.staticBinding (← Calls.region xs) (← s.stagedValue (← call.tree)))
      let [f,args] := rhs | none
      guard (args.text == "(" && (s.names.lookup f.text).isNone &&
        (s.consts.lookup f.text).isNone && (s.headers.lookup f.text).isSome)
      let call ← (← invoke s read f args).tree
      let p ← Calls.region xs
      let v := publishStage s.staticBinding p (← s.stagedValue call)
      let ty ← s.typeOf call
      return .term (relabel p ty.storage ty v)
    if hash.text == "#" && tag.text == "runtime" then
      guard (hash.site.2.2 == tag.site.2.1 && !rhs.isEmpty)
      let e ← match goal with
        | some t => expect read t rhs
        | none => (read none rhs).bind Operand.tree
      return .term (.primitive (← Calls.region xs) .runtimeBarrier [e])
  if let op::rhs := xs then
    if op.text == "&" then
      let (place,.base ty) ← writable s read rhs | none
      guard (addressTarget s.here.catalogue ty)
      return .term (.primitive (← Calls.region xs) .address [place])
    if Choice.unaryKey op.text || op.text == "~" then
      let x ← read goal rhs
      if let some ty := magnitude s x then
        return .term (.primitive op.site (.exactOp (.unary op.text)) [← x.atType ty])
      if let some t := marked s x then return ← markedUnary s t op x
      if let some w := floatWidth s x then
        if op.text == "+" then return .term (.primitive op.site (.ascribe (.floating w)) [← x.tree])
        guard (op.text == "-")
        return .term (.primitive op.site .floatNeg [← x.tree])
      return ← unary op x
  if xs.getLast?.any (·.text == "^") then
    return .term (.primitive (← Calls.region xs) .load [← pointerPlace s read xs])
  if let some value := enumOperand s goal xs then return value
  if let some value := timeValue s xs then return value
  if let [x] := xs then
    if x.text == "(" then return ← read goal x.body
    if x.text == "[" then return ← literal s read x.site false goal x.body
    if x.text == "{" then
      guard goal.isSome
      return ← literal s read x.site true goal x.body
    if x.text == "nil" then
      let some (.base (.callback a)) := goal | none
      return .term (.primitive x.site (.initialize (.base (.callback a))) [])
    if let some v := atom s x then return v
    guard (x.id && (s.names.lookup x.text).isNone && (s.consts.lookup x.text).isNone)
    let expected ← match goal with
      | none => some none
      | some (.base (.callback a)) => some (some a)
      | _ => none
    let target ← enclosedTarget expected (← s.headers.lookup x.text)
    return .term (.literal (.callback (some target)))
  if let name::dot::base := xs.reverse then
    if dot.text == "." then
      let e ← (← read none base.reverse).tree
      if (← s.typeOf e) == .big .rational then
        return .term (.primitive name.site (.exactOp (.part name.text)) [e])
      let p ← Calls.region xs
      let e : Expr := if let .pointer (.record _) := (← s.typeOf e) then
        .primitive p .load [.primitive p .dereference [e]] else e
      let (shape,locks) ← Records.split (← s.typeOf e)
      let field ← getField s.here.catalogue shape name
      return .term (fieldValue s.here.catalogue p field locks e)
  let last ← xs.getLast?
  if last.text == "[" then
    return .term (← subscript s read xs.dropLast last false)
  if last.text == "{" then
    -- A literal and a comprehension share insertion semantics, but
    -- only a comprehension introduces a binder and a filtered visit.
    if let some (some .keys,node) := Calls.Gather.destination xs then
      guard (!node.body.any (·.text == "for") && !s.here.head.pureFn)
      let keys ← (Choice.elements node.body).mapM (expect read (.base .int))
      return .term (.primitive (← Calls.region xs) .integerSet keys)
    if let some v := spanLiteral s read xs false then return .term v
    let t ← constructorType s xs.dropLast last
    return ← literal s read (← Calls.region xs) true (some t) last.body
  if let some n := formatCall s read xs then return n
  if let some n := timeCall s read xs then return n
  if let some n := numericCall s read xs then return .term n
  if let some expr := extremeCall s read xs <|> mathCall s read xs then return expr
  if let some expr := stringCall s read xs then return expr
  if let some e := newSlice s read xs then return .term e
  if let some e := sequenceCall s read xs then return .term e
  let [f,args] := xs | none
  invoke s read f args

end Production.Standard.General.Reference.Surface
