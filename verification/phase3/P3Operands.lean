import P3Arithmetic
import ThorCollections
import P3Predicates
import P3Capture
import P3RichLayout

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

structure Address where
  source : Site
  symbol : String
  specialization : Option (List Ty) := none
  deriving DecidableEq

def Address.key (x : Address) :=
  match x.specialization with
  | some args => instanceKey x.symbol args
  | none => x.symbol

namespace Gather

abbrev Word := BitVec 64
abbrev Rows := List (Word × Word)
abbrev Shape := Option Header -- none denotes the exact-length slice

inductive Op where
  | start
  | insert (dest : Shape)
  | spread (dest source : Shape)
  | seal (dest : Shape)
  | element (fixed : List Word)
  | count (kind : Header)
  | query (kind : Header) (membership : Bool)
  deriving DecidableEq

def Op.arity : Op → Nat
  | .start | .seal _ => 0
  | .insert (some .pairs) | .query .. => 2
  | _ => 1

def Op.result : Op → Bool
  | .seal _ | .count _ | .query .. | .element _ => true
  | _ => false

end Gather

inductive Datum where
  -- Private construction state. No Thor expression can observe a batch.
  | batch (rev : Gather.Rows)
  | pointer (target : Option Address)
  -- A contextual type error stops the source judgment before execution.
  | invalid (why : Cause)
  | number (x : BitVec 64)
  | flag (b : Bool)
  | view (w : Window)
  | textOwner (w : Window)
  | record (data : Value)
  deriving DecidableEq

def Datum.storage : Datum → Option Window
  | .view w | .textOwner w => some w
  | _ => none

inductive Op where
  | add | sub | mul | eq | ne | lt | le | gt | ge
  deriving BEq

inductive Reduction where
  | contains | minimum | maximum
  | logical (identity : Bool)
  deriving DecidableEq

def Datum.truth : Datum → Option Bool
  | .flag b => some b
  | _ => none

-- Every operand is on the stack *before* membership or min/max.
-- The needle is the first value. A count includes that value.
def reduceValues (op : Reduction) (args : List Datum) : Option Datum := do
  if let .logical identity := op then
    return .flag (ThorCollections.stop identity (← args.mapM Datum.truth))
  let first::tail := args | none
  if op == .contains then return .flag (tail.contains first)
  let .number seed := first | none
  let result ← tail.foldlM (fun best v => do
    let .number n := v | none
    let better := if op == .minimum then n.slt best else best.slt n
    return if better then n else best) seed
  return .number result

def calculate (op : Arithmetic.Op) (shape : Option Arithmetic.Format)
    (x y : Datum) : Option Datum :=
  match shape,x,y with
  | none,.number a,.number b => (Arithmetic.word op a b).map Datum.number
  | some fmt,.record a,.record b => (Arithmetic.fields op fmt a b).map Datum.record
  | _,_,_ => none

structure IndexPolicy where
  native : Bool
  problem : Option Cause

inductive Escape where
  | panic (message : String)
  | propagate (earlier : List Site)
  | jump (target : Site) (resumeLoop : Bool)

namespace Series

-- A view is captured once. Its elements are not captured until visited.
-- The library supplies both the expected callback type and the output
-- convention. Neither is chosen by the address passed at run time.
inductive Op where
  | sum | sorted | display | fmap | filter | pmap
  deriving DecidableEq

def Op.callback : Op → Option Arrow
  | .fmap | .pmap => some ⟨false,[.int],some .int⟩
  | .filter => some ⟨false,[.int],some .bool⟩
  | _ => none

def Op.arity (op : Op) := if op == .pmap then 3 else if op.callback.isSome then 2 else 1
def Op.allocates : Op → Bool
  | .sorted | .filter | .fmap | .pmap => true
  | _ => false

structure Cursor where
  op : Op
  input : Window
  index : Nat := 0
  target : Option Address := none
  output : Option Window := none
  rev : List (BitVec 64) := []
  total : BitVec 64 := 0

inductive Phase where
  | fork (requested : Int)
  | read
  | save (element : BitVec 64)

end Series

-- No reorderable subexpressions. A short-circuit node contains a
-- suspension, not the value of its right operand.
inductive Step where
  | start (atEntry : Site)
  | push (value : Datum)
  | read (atUse slot : Site)
  | required (atUse : Site) (result : Ty) (retain : Bool) (body : List Step)
  | barrier (atUse : Site)
  | retained (atUse : Site) (body : List Step)
  | candidate (atUse : Site) (result : Ty) (pureFn controls : Bool) (body : List Step)
  | negate
  | binary (op : Op)
  | arithmetic (atUse : Site) (op : Arithmetic.Op) (fmt : Option Arithmetic.Format) (problem : Option Cause)
  | reduce (op : Reduction) (count : Nat) (problems : List Cause)
  | duplicate
  | interval (closed : Bool)
  | short (skipOn : Bool) (rhs : List Step)
  | construct (shape : Shape) (fields : List Field)
  | project (field : Field)
  | generic (atCall : Site) (symbol : String) (actual : List Ty)
  | call (atCall : Site) (symbol : String) (arity : Nat)
  | indirect (atCall : Site) (signature : Arrow) (checked : Bool)
  | unpack (count : Nat)
  | abort (atUse : Site) (action : Escape)
  | arrange (indexed : List Bool)
  | patch (atUse slot : Site) (field : Field)
  | discard
  | bind (atUse slot : Site)
  | create (atUse slot : Site) (count : Nat)
  | pick (atUse : Site) (form : Subscript) (policy : IndexPolicy)
  | measure
  | gather (atUse : Site) (op : Gather.Op)
  | series (atUse : Site) (op : Series.Op)
  | scan (atUse : Site) (cursor : Series.Cursor) (phase : Series.Phase)
  | view (atUse : Site)
  | load (atUse : Site)
  | store (atUse : Site)
  | free (atUse slot : Site) (delayed : Bool)
  | showInt (atUse : Site)
  | format (action : Interpolation.Op)
  | branch (atUse : Site) (yes no : List Step)
  | loop (atUse : Site) (test body : List Step)
  | again (atUse : Site) (test body : List Step)
  | openFields (atUse slot : Site)
  | finishSwitch (atSwitch : Site)
  | leave (atUse : Site)

structure Expr where
  ty : Option Ty
  code : List Step
  untyped : Bool := false

-- The temporary slot is the full source expression. The reader never
-- assigns that identity to a lexical name or a manual delete statement.
def cleanupStep : Step → Bool
  | .free p slot false => p == slot
  | _ => false

def keepAlive (xs : List Step) : List Step × List Step :=
  let rev := xs.reverse
  let ends := rev.takeWhile cleanupStep
  ((rev.drop ends.length).reverse,ends.reverse)

def Expr.borrow (e : Expr) : List Step × List Step :=
  match e.code.getLast? with
  | some (.format (.finish p _ false)) =>
    (e.code ++ [.bind p p,.read p p],[.free p p false])
  | some (.free ..) => keepAlive e.code
  | _ => (e.code,[])

def Expr.consume (e : Expr) (after : List Step) : List Step :=
  let (before,cleanup) := e.borrow
  before ++ after ++ cleanup

-- An outer call may still use an earlier argument through its returned
-- string header. Passing that result through a second call moves the
-- cleanup after the outer operation. The actuals still run left to right.
def callCode (args : List Expr) (invoke : Step) : List Step :=
  let packets := args.map Expr.borrow
  packets.flatMap Prod.fst ++ [invoke] ++ packets.reverse.flatMap Prod.snd

structure Check where
  globals : Table
  here : Header
  locals : Env
  catalogue : Catalogue := {}
  readOnlyOrigins : List (Site × List Site) := []
  -- A visited index may be narrower than int. Its representation in
  -- the machine fits in an int, but its type is not implicitly int.
  indexTypes : List (Site × String) := []

def infixOp : String → Option Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "==" => some .eq | "!=" => some .ne
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | _ => none

-- Compile-time and runtime grouping must agree, even for a mixture
-- of untyped constants, prefix signs and runtime calls.
def weakest := Choice.outer

-- A condition can decide whether a required host job exists. Preserve
-- that syntactic dependency separately from optional runtime folding.
mutual
  def needsStep : Step → Bool
    | .required .. => true
    | .short _ xs | .candidate _ _ _ _ xs | .retained _ xs => needs xs
    | .loop _ a b | .branch _ a b | .again _ a b => needs a || needs b
    | _ => false
  def needs : List Step → Bool
    | [] => false
    | x::xs => needsStep x || needs xs
end

-- Only a fully static condition is eligible for this extra demand.
-- Never descend through a runtime barrier or a required host boundary.
mutual
  def staticStep : Step → Bool
    | .push _ | .required .. | .negate | .binary _ | .arithmetic .. | .reduce .. | .duplicate | .interval _ | .construct .. | .project _ => true
    | .short _ body => staticTest body
    | .candidate _ _ pureFn _ body => pureFn && staticArguments body
    | _ => false
  def staticArguments : List Step → Bool
    | [.call ..] | [.generic ..] => true
    | [] => false
    | x::xs => staticStep x && staticArguments xs
  def staticTest : List Step → Bool
    | [] => true
    | x::xs => staticStep x && staticTest xs
end

mutual
  def decidingStep : Step → Step
    | .candidate p ty pureFn _ body => .candidate p ty pureFn true (deciding body)
    | .short skip rhs => .short skip (deciding rhs)
    | k => k
  def deciding : List Step → List Step
    | [] => []
    | x::xs => decidingStep x :: deciding xs
end

def governing (test controlled : List Step) :=
  if needs controlled && staticTest test then deciding test else test

def combine (a : Expr) (op : String) (b : Expr) : Option Expr := do
  let some t := a.ty | none
  guard (b.ty == some t && (t == .int || t == .bool))
  if op == "&&" || op == "||" then
    guard (t == .bool)
    return ⟨some .bool,governing a.code b.code ++ [.short (op == "||") b.code],false⟩
  let k ← infixOp op
  guard (t == .int || k == .eq || k == .ne)
  let math := [Op.add,.sub,.mul].contains k
  -- Operations on untyped integer constants use mathematical integers
  -- before conversion. Leave these to the arbitrary-precision rules.
  guard (!(math && a.untyped && b.untyped))
  return ⟨some (if math then .int else .bool),a.code ++ b.code ++ [.binary k],false⟩

-- Untyped constants retain arbitrary precision through selection. An
-- out-of-range integer cannot enter an ordinary int slot by truncation.
def materialize : Choice.Scalar → Option Expr
  | .text t => some ⟨some (.info .text),[.push (.record ⟨"string",t.bytes,[]⟩)],t.nominal.isNone⟩
  | .sequence _ => none
  | .flag b => some ⟨some .bool,[.push (.flag b)],true⟩
  | .integer i => do
    guard (-(2^63) ≤ i && i < 2^63)
    return ⟨some .int,[.push (.number (BitVec.ofInt 64 i))],true⟩

def Check.constant (c : Check) := Predicate.eval c.catalogue c.here.weight

-- Static errors belong to the source operand even in an uncalled
-- procedure. A runtime value is never treated as a constant here.
def Check.endpoint (c : Check) (xs : List Node) : Option Int := do
  let .integer n ← c.constant xs | none
  return n

def Check.indexPolicy (c : Check) (p : Site) (low : List Node) (high : List Node := []) :
    IndexPolicy :=
  let a := c.endpoint low
  let b := c.endpoint high
  let native := c.catalogue.odinBounds
  let negative := if native then
      [(a,low),(b,high)].findSome? fun (n,ts) =>
        if n.any (· < 0) then region ts else none
    else none
  let failure := negative.orElse fun _ => do
    let i ← a
    let j ← b
    guard (0 ≤ j && j < i)
    return (p.1,p.2.2-1,p.2.2)
  ⟨native,failure.map fun s => ⟨"check","index-sequence",s,[]⟩⟩

def Header.arrow (f : Header) : Option Arrow := do
  guard (f.outputs.length ≤ 1)
  let inputs ← f.params.mapM fun p => p.2.ty.port
  let result ← f.result.mapM Ty.port
  let a := Arrow.mk f.pureFn inputs result
  guard (a.bound && (a.pureFn || (!inputs.contains .slice && result != some .slice)))
  return a

def address (h : Header) (atUse : Site) (expected : Option Arrow := none) : Option Expr := do
  -- A procedure with a dependent type parameter is specialized by
  -- direct calls here, never by guessing a type from its destination.
  guard h.dependent.isNone
  let (f,actual) ← if h.poly then do
      let a ← expected
      let args := a.inputs.map Port.type
      let i ← specialize h args
      pure (i.head,some args)
    else pure (h,none)
  let a ← f.arrow
  return ⟨some (.callback a),[.push (.pointer (some ⟨atUse,h.symbol,actual⟩))],false⟩

def Binding.read (v : Binding) (p : Site) : List Step :=
  [.read p v.atName] ++ v.member.toList.map Step.project

def atom (c : Check) (x : Node) : Option Expr := do
  if x.text == "true" || x.text == "false" then
    return ⟨some .bool,[.push (.flag (x.text == "true"))],true⟩
  if x.text.startsWith "\"" || x.text.startsWith "`" then
    let v ← materialize (← Choice.atom [] x)
    if c.here.pureFn then return {v with code := v.code ++ [.format (.literal x.site)]}
    return v
  if let some i := Blocks.number (ThorFrontResolve.spelling x.text) then
    return ⟨some .int,[.push (.number i)],true⟩
  if let some z := c.catalogue.constants.lookup x.text then return ← materialize z
  if let some h := c.globals.lookup x.text then return ← address h x.site
  let v ← c.locals.lookup x.text
  guard ((c.indexTypes.lookup v.atName).isNone)
  -- General SoA values need a composite datum. A zipped local only
  -- supports length and individual column accesses for now.
  if let .zipped _ := v.ty then none
  return ⟨some v.ty.value,v.read x.site,false⟩

def propose (p : Site) (pureFn : Bool) (result : Option Ty) (code : List Step) : Expr :=
  let body := match result with
    | some ty => if ty.plain then [.candidate p ty pureFn false code] else code
    | none => code
  ⟨result,body,false⟩

def application (c : Check) (name : String) (p : Site) (args : List Expr) : Option Expr := do
  let f ← c.globals.lookup name
  guard (!c.here.pureFn || f.pureFn)
  if f.poly then
    let actual ← args.mapM Expr.ty
    let bound ← specialize f actual
    return propose p f.pureFn bound.head.result (callCode args (.generic p f.symbol actual))
  guard (args.map Expr.ty == f.params.map fun b => some b.2.ty)
  return propose p f.pureFn f.result (callCode args (.call p f.symbol args.length))

def callbackOperand (c : Check) (read : List Node → Option Expr)
    (expected : Arrow) (xs : List Node) : Option Expr := do
  guard expected.bound
  let site ← region xs
  if xs.map Node.text == ["nil"] then
    return ⟨some (.callback expected),[.push (.pointer none)],false⟩
  let fn? := (qualified xs).bind (fun name => c.globals.lookup name)
  let e ← match fn? with
    | some h => address h site (some expected)
    | none => read xs
  let some (.callback actual) := e.ty | none
  if expected.accepts actual then return {e with ty := some (.callback expected)}
  if expected.abi == actual.abi && expected.inputs != actual.inputs &&
      (expected.inputs ++ actual.inputs).any (fun t => t.type.capture.any Prod.fst) then
    return ⟨some (.callback expected),[.push (.invalid ⟨"check","call-site",site,[]⟩)],false⟩
  -- Preserve the offending operand. A failed purity conversion must
  -- never turn into a value with stronger permissions than its source.
  guard (expected.pureFn && !actual.pureFn && expected.inputs == actual.inputs &&
    expected.result == actual.result)
  return ⟨some (.callback expected),[.push (.invalid ⟨"check","fn-callback",site,[]⟩)],false⟩

def operand (c : Check) (read : List Node → Option Expr)
    (expected : Option Ty) (xs : List Node) : Option Expr := do
  if let some (.callback a) := expected then return ← callbackOperand c read a xs
  read xs

-- Earlier data operands determine the type of a later generic callback.
-- Keep the arguments in source order for the actual invocation.
-- The internal key uses an unspellable prefix and the declaring
-- symbol. It cannot accidentally select an overload or a local name
-- at the call site. The value is offered for direct calls only.
def defaultKey (name : String) := "#default:" ++ name
def privateDefault (name : String) := name.startsWith "#default:"

def completeActuals (c : Check) (h : Header) (vars : Types) (args : List Expr) :
    Option (List Expr) := do
  if args.length == h.params.length then return args
  guard (args.length + 1 == h.params.length)
  let (_,b) ← h.params.getLast?
  let .callback expected ← replaceTy vars b.ty | none
  let helper ← c.globals.lookup (defaultKey h.symbol)
  guard (helper.symbol == defaultKey h.symbol && expected.bound)
  let fnValue ← address helper helper.decl (some expected)
  guard (fnValue.ty == some (.callback expected))
  return args ++ [fnValue]

def actuals (c : Check) (read : List Node → Option Expr) (h : Header)
    (parts : List (List Node)) : Option (List Expr) := do
  guard (parts.length ≤ h.params.length)
  let (vars,rev) ← (h.params.zip parts).foldlM (fun (vars,rev) ((_,b),xs) => do
    let e ← operand c read (← if b.ty.callable then (replaceTy vars b.ty).map some else pure none) xs
    let v ← e.ty
    let next ← h.infer vars (b.ty,v)
    pure (next,e::rev)) (([] : Types),([] : List Expr))
  completeActuals c h vars rev.reverse

-- Divide written arguments into runtime operands and an optional
-- trailing type. The type uses the caller's catalogue, even when the
-- procedure is imported from a different file.
def ResultDefault.separate (d : ResultDefault) (c : Check) (arity : Nat)
    (parts : List (List Node)) : Option (List (List Node) × Option Ty) := do
  let actual := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  if actual.length == arity then return (actual,none)
  guard (actual.length == arity+1)
  let last ← actual.getLast?
  let spelling ← match last with
    | k::op::tail => do
      guard (op.text == "=" && k.text == d.name)
      pure tail
    | [ty] => some [ty]
    | _ => none
  guard (spelling.all fun n => (c.locals.lookup n.text).isNone)
  let t ← c.catalogue.simple spelling
  guard (t == .int || t == .bool)
  return (actual.dropLast,some t)

def ResultDefault.confirm (p : Site) (written : Option Ty) (e : Expr) : Expr :=
  if written.isNone || written == e.ty then e
  -- Keep the diagnostic marker stack-neutral for the permission and
  -- alias passes. It never reaches execution on a rejected path.
  else {e with code := .push (.invalid ⟨"check","call-type",p,[]⟩)::.discard::e.code}

-- The ordinary reader runs once for every supplied value. Capturing
-- its syntax cannot introduce another read, call or host request.
def captured (c : Check) (read : List Node → Option Expr)
    (key : String) (p : Site) (parts : List (List Node)) (inputs : Types)
    (defaults : List (String × List Node)) : Option (List Expr) := do
  guard (parts.length ≤ inputs.length)
  inputs.zipIdx.mapM fun ((name,t),i) => do
    if let some (locked,what) := t.capture then
      if let some explicit := parts[i]? then
        if locked then
          let why := Cause.mk "check" "call-site" (← region explicit) []
          return ⟨some t,[.push (.invalid why)],false⟩
        let value ← read explicit
        guard (value.ty == some t.value)
        return {value with ty := some t}
      let v ← what.observation c.catalogue.source p key parts
      return ⟨some t,[.push (.record v)],true⟩
    let xs ← parts[i]? <|> defaults.lookup name
    operand c read (some t) xs

def Header.extended (h : Header) :=
  h.outputs.length > 1 || !h.defaults.isEmpty || h.params.any fun b => b.2.ty.capture.isSome

def namedCall (c : Check) (read : List Node → Option Expr)
    (h : Header) (key : String) (p : Site) (parts : List (List Node)) : Option Expr := do
  if let some d := h.dependent then
    let (runtime,written) ← d.separate c h.params.length parts
    let args ← actuals c read h runtime
    return ResultDefault.confirm p written (← application c key p args)
  let args ← if h.extended then
      guard (h.outputs.length ≤ 1)
      captured c read key p parts (h.params.map fun (k,b) => (k,b.ty)) h.defaults
    else actuals c read h parts
  application c key p args

def invoke (c : Check) (p : Site) (base : Expr) (args : List Expr) : Option Expr := do
  let some (.callback a) := base.ty | none
  guard (a.bound && (!c.here.pureFn || a.pureFn))
  guard (args.map Expr.ty == a.inputs.map (some ∘ Port.type))
  let body := base.code ++ callCode args (.indirect p a c.here.pureFn)
  return propose p a.pureFn (a.result.map Port.type) body

-- Preserve source evaluation order even for a permuted named literal.
-- Every selected field retains its actual byte position.
def placements (fields : List Field) (items : List (List Node)) :
    Option (List (Field × List Node)) := do
  if items.isEmpty then return []
  let named := items.any (fun xs => xs[1]?.any (·.text == "="))
  if named then
    let placed ← items.mapM fun item => do
      let key::eq::rhs := item | none
      guard (key.id && eq.text == "=" && !rhs.isEmpty)
      let f ← fields.find? (·.key == key.text)
      pure (f,rhs)
    guard (placed.map (·.1.key)).Nodup
    return placed
  guard (fields.length == items.length)
  return fields.zip items

def construct (c : Check) (resolveExpr : List Node → Option Expr)
    (shape : Shape) (body : List Node) : Option Expr := do
  let args := arguments body
  let items := if args.getLast?.any List.isEmpty then args.dropLast else args
  let placed ← placements (← c.catalogue.fields shape) items
  let xs ← placed.mapM fun (f,nodes) => do
    let value ← resolveExpr nodes
    guard (value.ty == some f.ty)
    pure value
  return ⟨some (.record shape),xs.flatMap Expr.code ++ [.construct shape (placed.map Prod.fst)],false⟩

def literal (c : Check) (resolveExpr : List Node → Option Expr)
    (key : List Node) (body : List Node) : Option Expr := do
  let .record shape ← c.catalogue.resolve key | none
  construct c resolveExpr shape body

def selectField (c : Check) (arg : Expr) (name : Node) : Option Expr := do
  guard name.id
  let some (.record s) := arg.ty | none
  let field ← (← c.catalogue.fields s).find? (·.key == name.text)
  return ⟨some field.ty,arg.code ++ [.project field],false⟩

def argumentIndex (recur : List Node → Option Expr) (xs : List Node) : Option (List Step) := do
  let i ← recur xs
  guard (i.ty == some .int)
  return i.code

-- Capture one *place*. Neither obtaining the address nor passing it to
-- the assignment machinery reads the element. The header is evaluated
-- before the key. Both operations use the same file's bounds policy.
structure ItemPlace where
  site : Site
  header : List Step
  key : List Step
  policy : IndexPolicy

def ItemPlace.capture (d : ItemPlace) : List Step :=
  d.header ++ d.key ++ [.pick d.site .item d.policy]

def ItemPlace.value (d : ItemPlace) : Expr :=
  ⟨some .int,d.capture ++ [.load d.site],false⟩

def ItemPlace.store (d : ItemPlace) (atWrite : Site) (rhs : List Step) : List Step :=
  d.capture ++ rhs ++ [.store atWrite]

def itemPlace (c : Check) (read : List Node → Option Expr) (p : Site)
    (header : List Step) (key : List Node) : Option ItemPlace := do
  let steps ← argumentIndex read key
  return ⟨p,header,steps,c.indexPolicy p key⟩

-- The base expression has already produced its header. A range must
-- use that header for both endpoints even if an operand makes a call.
def selection (recur : List Node → Option Expr) (p : Site)
    (base : List Step) (terms : List Node) (c : Check) : Option Expr := do
  match split ":" terms with
  | [lo,hi] =>
    if lo.isEmpty && hi.isEmpty then return ⟨some .slice,base ++ [.view p],false⟩
    let a ← if lo.isEmpty then some [] else argumentIndex recur lo
    let b ← if hi.isEmpty then some [] else argumentIndex recur hi
    return ⟨some .slice,base ++ a ++ b ++ [.pick p (.range (!lo.isEmpty) (!hi.isEmpty)) (c.indexPolicy p lo hi)],false⟩
  | [key] =>
    return (← itemPlace c recur p base key).value
  | _ => none

end Production.Standard.Calls
