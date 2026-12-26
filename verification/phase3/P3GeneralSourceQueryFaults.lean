import P3GeneralSourceGatherSequence
import P3GeneralSourcePromotion

/- Preserve a missing premise when a query does not elaborate. An
   independently established conflict can turn that gap into an error.
   The only way to enter the query context is a resolved intrinsic. -/
namespace Production.Standard.General.Source.Raw.QueryFault
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold Raw.Types
set_option autoImplicit false

def query (p : Site) : Cause := ⟨"check","call-query",p,[]⟩
def mismatch (p : Site) : Cause := ⟨"check","program-odin",p,[]⟩

-- A non-scalar signature does not make every mismatch undecidable.
-- Reject only incompatible value shapes. In particular an absent #ro
-- promise is a separate obligation on the provider, not a shape error.
def incompatible (arg : Part) (ty : Ground) : Bool :=
  match ty with
  | .callable .. =>
    match arg.known with
    | some (.callable f abi ps rs) => !Slot.shaped ⟨f,abi,ps,rs⟩ ty
    | _ => Family.decidableInput arg
  | _ => Family.comparable ty && Family.decidableInput arg && !arg.accepts [ty]

theorem sameShape {arg : Part} {src dst : Signature Ground} (known : arg.known = some src.key)
    (fit : Slot.shaped src dst.key) : incompatible arg dst.key = false := by
  unfold incompatible
  rw [known]
  change (!Slot.shaped src dst.key) = false
  rw [fit]; rfl

-- The route supplies the original value site even for a named actual.
-- For incomplete type information, keep errors that follow from one
-- position alone. Whole-pack conflicts need all types to be decidable.
def conflict (c : Direct) (args : List Part) (complete : Bool) : Option Cause := do
  let ports ← c.inputs
  guard (ports.length == args.length && c.written.length == args.length)
  let (_,pos) ← ((args.zip ports).zip c.written).find? fun ((arg,row),_) =>
    if complete then !arg.accepts (row.map Prod.fst)
    else match row with
      | [(ty,.value)] => incompatible arg ty
      | _ => false
  return mismatch pos.1

-- Arity and labels follow the conversion syntax. Diagnose a value
-- conflict only for a known constant and a supported destination.
-- A runtime conversion can intentionally discard high bits.
def castConflict (u : Frontend.Unit) (t : Tree) (callee : Part) (args : List Part) :
    Option Cause := do
  let .type dst := callee | none
  let ty ← Body.reprOf dst
  guard ((header t).wire.roles.lookup "ellipsis").isNone
  let some arg := castArgument t | return mismatch (site u t)
  let [.exact c] := args | none
  guard ((Resolved.Core.Scalars.integralType ty || ty == .flag) &&
    c.scalarValue.isSome && (c.convert dst).isNone)
  return mismatch (site u arg)

-- Only a positively identified value can rule out a call or unpack.
-- Leave nominal, indirect and unresolved forms to their own rules.
def noExpansion (v : Part) : Bool :=
  match v.known with
  | some (.dynamic ..) | some (.slice ..) | some (.map ..) => true
  | _ => Family.decidableInput v

-- An unsupported prototype cannot establish that a group is ambiguous.
def application (p : Site) (u : Frontend.Unit) (t : Tree) (callee : Part)
    (args : List Part) : Option Cause := do
  if let some cause := castConflict u t callee args then return cause
  if noCallee callee then return query p
  if let .family hs := callee then
    let cs ← Family.candidates u t args hs
    guard (Names.resolve cs).isNone
    return query p
  if let .mixed hs := callee then
    let cs ← Family.choices u t args hs
    guard (Names.resolve cs).isNone
    return query p
  let h ← callee.selected
  let actuals ← group t "args"
  let void := fun (x : Tree × Part) => match x.2 with
    | .applied [] _ => true
    | _ => false
  if let some (arg,_) := (actuals.zip args).find? void then
    return mismatch (← Direct.argument u arg 0).1
  let complete := Family.comparableHead h && args.all Family.decidableInput
  let .mk head fills .. := h
  guard (complete || (fills.isEmpty && !head.inputs.any (·.param.variadic) &&
    ((header t).wire.roles.lookup "ellipsis").isNone && args.all (·.width == 1)))
  let some c := Direct.route u t (← child t "callee") (args.map Part.width) head fills
    | return query p
  conflict c args complete

-- Propagate only through forms with the same lexical environment.
-- In particular, a static choice checks just the selected alternative.
def below (read : Tree → Option Part) (t : Tree) (xs : Parts (Option Cause)) : Option Cause := do
  let k := (header t).kind
  if k == "WhenExpr" then
    let take ← (← (← read (← child t "cond")).scalar).flag?
    return ← role t xs (if take then "x" else "y")
  guard (["Call","Paren","Binary","Unary","Ternary","Selector","FieldValue","Compound",
    "Index","Slice","Deref","PointerType","MapType","ArrayType","DynamicArrayType"].contains k)
  xs.findSome? Prod.snd

-- Being in a type suppresses execution. It does not make a wrapper
-- into a call, or a read of runtime storage into a constant. Leave
-- unresolved providers and expressions without a known phase open.
def runFault (u : Frontend.Unit) (read : Tree → Option Part) (t : Tree) : Option Cause := do
  guard (Operand.marker t == some true)
  let refused := fun x => Cause.mk "check" "phase-run" (site u x) []
  let [call] ← group t "args" | none
  if (header call).kind != "Call" || (Operand.marker call).isSome then return refused t
  if let some (.type _) := (child call "callee").bind read then
    if (read call).isSome then return refused t
  if let some (.applied rs _) := read call then
    if rs.length != 1 then return refused t
    for node in ← group call "args" do
      let actual ← if (header node).kind == "FieldValue" then child node "value" else some node
      let x ← ungroup actual
      if Operand.marker x == some false then return refused x
      if (header x).kind == "Ident" then
        if let some (.value _) := read x then return refused x
  none

-- A result type chosen in an earlier slot can determine which field
-- is meaningful in a later query. Require a complete field inventory,
-- including promoted fields. Never infer absence from a failed read.
def missingField (lookup : Lookup) (ty : Ground) (name : String) : Bool :=
  match ty with
  | .aggregate "struct" fs => (fs.lookup name).isNone
  | .declared _ => (exposed lookup ty).any fun fields =>
      ((Names.Using.paths [] fields).lookup name).isNone
  | _ => false

def argument (lookup : Lookup) (p : Site) (u : Frontend.Unit) (read : Tree → Option Part) :=
  fold fun t xs => do
    guard (read t).isNone
    if let some e := below read t xs then return e
    if (header t).kind == "Unary" && (header t).op == "**" then
      guard (noExpansion (← read (← child t "expr")))
      return query p
    if (header t).kind == "Selector" && (header t).op == "." then
      let field ← child t "field"
      guard ((header field).kind == "Ident")
      let base ← read (← child t "expr")
      guard (missingField lookup (← base.known) (header field).name)
      return mismatch (site u field)
    if (header t).kind == "Index" then
      let index ← child t "index"
      let base ← read (← child t "expr")
      let .error () ← indexElement base (← read index) none | none
      return mismatch (site u index)
    guard ((header t).kind == "Call")
    if (Operand.marker t).isSome then return ← runFault u read t
    application p u t (← read (← child t "callee")) (← (← group t "args").mapM read)

-- One query has one syntactic operand, never a variadic argument
-- list. Placement (including spreads) *within* that call is ordinary.
-- A checked operand can supply an application, something which is not
-- an application, or a specific error. An absent judgment is none.
abbrev Checked := Option (Except Cause Part)

def project (p : Site) : Part → Checked
  | v@(.applied rs _) =>
    if rs.isEmpty || !decide (Application.fields rs |>.map Prod.fst).Nodup then
      some (.error (query p))
    else
      -- Inconsistent callback metadata is a missing premise. The
      -- successful answer must be precisely the ordinary type reader's.
      (Types.inspect [v]).map Except.ok
  | _ => some (.error (query p))

def decideQuery (p : Site) (t : Tree) (checked : Tree → Checked) : Checked :=
  match queryCall t with
  | none => some (.error (query p))
  | some call => match checked call with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok v) => project p v

-- Only a completed application, conversion, or type formation settles
-- the operand. A value type alone need not describe a call's results.
def operand (lookup : Lookup) (p : Site) (u : Frontend.Unit) (read : Tree → Option Part)
    (call : Tree) : Checked := do
  let some v := read call | (argument lookup p u read call).map Except.error
  if let .applied .. := v then return .ok v
  let f ← read (← child call "callee")
  if let .query := f then return .ok v
  guard f.ground.isSome
  return .ok v

def atSource (lookup : Lookup) (u : Frontend.Unit) (read : Tree → Option Part) (t : Tree) :=
  decideQuery (site u t) t (operand lookup (site u t) u read)

def inspect (lookup : Lookup) (u : Frontend.Unit) (read : Tree → Option Part) (t : Tree) : Option Cause := do
  guard ((header t).kind == "Call" && (read t).isNone)
  let f ← child t "callee"
  -- A local scalar may shadow an imported package. Its member
  -- selection already fails, before the call can be an intrinsic.
  if (header f).kind == "Selector" then
    if let some r := (child f "expr").bind read then
      if r.known.any Family.comparable then return mismatch (site u f)
  let callee ← read f
  if let .type _ := callee then
    return ← castConflict u t callee (← (← group t "args").mapM read)
  let .query := callee | none
  let .error cause ← atSource lookup u read t | none
  return cause

theorem noConflict (lookup) {u t x} {read : Tree → Option Part} (ok : read t = some x) :
    inspect lookup u read t = none := by
  simp [inspect,ok,guard]

-- This characterization does not depend on how a signature was
-- selected. Nonempty outputs with distinct names return exactly the
-- selected type, provided nested callback metadata agrees with it.
theorem selected {u t call rs cb} (kind : (header t).kind = "Call") (shape : queryCall t = some call)
    (consistent : ∀ ty, Application.query rs = some ty → (viewed ty cb).ground = some ty) :
    (∃ value, applyAt u t .query [.applied rs cb] = some value) ↔
      rs ≠ [] ∧ ((Application.fields rs).map Prod.fst).Nodup := by
  simp [applyAt,kind,Types.inspect,shape,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨labels,_,_,hit,_⟩
    exact ⟨by intro empty; rw [empty] at hit; contradiction,labels⟩
  · rintro ⟨nonempty,labels⟩
    obtain ⟨ty,hit⟩ : ∃ ty, Application.query rs = some ty := by
      cases rs with
      | nil => contradiction
      | cons r rest => cases rest <;> exact ⟨_,rfl⟩
    exact ⟨labels,_,ty,hit,consistent ty hit,rfl⟩

-- Recover the source of a failed compile-time argument from the
-- original placement. An explicit type belongs to the caller. Only
-- an omitted type can have a failed operand in the defining header.
-- This diagnostic never participates in overload choice.
def constantFailure (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (read : Tree → Option Part) (t : Tree) : Option Cause := do
  guard ((header t).kind == "Call" && (read t).isNone)
  let .generic g ← read (← child t "callee") | none
  let ns ← group t "args"
  let args ← ns.mapM read
  let slots ← g.route u t args
  let verdict := g.prepare slots
  guard (!verdict.join.any (·.enabled))
  let d ← declared s a g.key
  let (sig,_) ← d.routine
  let reader := signatureReader s a d.unit (definitions s a) (constants s a a)
  let mut x : Progress := {}
  let fs ← Types.formals sig
  guard (!g.valuePorts.isEmpty || fs.any fun f => typeParameter f && (child f "default").isSome)
  for f in fs do
    let step := advance reader d.unit slots x f
    let some y := step.join | do
      let dependent := typeParameter f && (child f "default").isSome
      if dependent then
        let expr ← child f "default"
        if let some (.error bad) := queryBinding reader x.bindings expr then
          return ⟨"check","call-type",site d.unit bad,[]⟩
      if dependent && (slots.lookup x.cursor).isNone then
        let expr ← ungroup (← child f "default")
        return ← inspect reader.lookup d.unit (reader.atPrefix x.bindings) expr
      guard (verdict.isSome && verdict.join.isNone && step.isSome &&
        (dependent || g.valuePorts.contains x.cursor))
      let placed ← g.groups u t args
      let (node,_) ← (ns.zip placed.args).find? fun (_,r) => r.positions == [x.cursor]
      let pos := (← Direct.argument u node 1).1
      if dependent then return ⟨"check","call-type",pos,[]⟩
      return mismatch pos
    x := y
  guard (verdict.join.isSome && !g.valuePorts.isEmpty)
  for clause in ← group d.value "where" do
    let (v,_) ← reader.read x.bindings clause
    if !(← (← v.scalar).flag?) then return mismatch (site d.unit clause)
  none

def terms (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (env : Lexical)
    (xs : List Tree) : Option Cause :=
  let check := inScope (α := Cause) u (fun outer t parts =>
    let result := readPart s a u outer.frames outer.lookup env.value t parts
    let read := readScoped s a u outer.frames outer.lookup env.value
    let issue := if (header t).kind == "Call" && result.isNone then
      inspect outer.lookup u read t <|> constantFailure s a u read t else none
    (result,issue.toList)) ⟨env.frames,env.atUse,false⟩
  xs.findSome? fun x => (check x).evidence.head?

def declaration (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (env : Lexical)
    (t : Tree) : Option Cause := do
  guard ((header t).kind == "Declaration")
  let xs ← group t "values"
  -- An enclosing declaration does not own diagnostics from a nested body.
  guard (!xs.any fun x => (header x).kind == "Procedure")
  terms s a u env ((child t "type").toList ++ xs)

-- A sibling such as a slice or element may require ordinary placement
-- to expose its type. Do not assign a width to an unresolved operand.
def argumentType (c : Body.Context) (env : Lexical) (t : Tree) : Option Part :=
  Body.readType c env t <|> do
    let term@(.series ..) ← Body.expression c env t | none
    let ty ← term.known
    let _ : Body.Plan c ← Operand.complete [c.head.key] term [] (site c.unit t,[(ty,.value)])
    return .value ty

-- An absent runtime representation does not make an independently
-- impossible header conversion legal. Inside the type, a value
-- parameter has only its written interface. Do not apply this to
-- outer slots, which may have an immutable provider in the body.
def portFailure (u : Frontend.Unit) (ty : Tree) (r : Types.Reading Mention) : Option Cause := do
  guard (r.value.isSome)
  (r.evidence.flatMap (·.transfers)).findSome? fun edge => do
    let .localSlot k := edge.origin | none
    guard (k.1.1 == path u && ty.span.1 ≤ k.1.2.1 && k.1.2.2 ≤ ty.span.2)
    return ⟨"check","binding-slice",edge.atUse,[k.1]⟩

def localDeclaration (c : Body.Context) (env : Lexical) (t : Tree) : Option Cause := do
  guard ((header t).kind == "Declaration")
  if let some ty := child t "type" then
    if let some cause := terms c.src c.answers c.unit env [ty] then return cause
    let r := formation c.src c.answers c.unit env.frames env.atUse env.value ty
    if let some cause := portFailure c.unit ty r then return cause
  let read := argumentType c env
  let xs := (child t "type").toList ++ (← group t "values")
  xs.findSome? (fold fun x parts =>
    inspect env.atUse c.unit read x <|> below read x parts <|> constantFailure c.src c.answers c.unit read x)

-- A signature follows the same ordered formation as its successful
-- judgment, including on an unused procedure or a nested callback.
def signature (s : Universe) (a : Catalog.Answers) (d : Decl) : Option Cause := do
  let (sig,_) ← d.routine
  guard (!hasPoly sig && (Types.signature s a d.binder.entry.site).isNone)
  terms s a d.unit (outermost s a) [sig]

end Production.Standard.General.Source.Raw.QueryFault
