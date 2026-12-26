import P3GeneralCore
import P3GeneralUntyped
import P3GeneralImportScope
import P3GeneralSourceFiles
import P3GeneralConstantGroups
import P3GeneralNotices
import P3Clauses

/- The source reader and the body checker use the same declared types.
   Build the whole table before looking at any body, including the
   uncalled ones. A header keeps the original file and parameter sites.
   Failure of this partial grammar does not constitute a rejection. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

abbrev Terms := List Calls.Node

-- The old record/callback catalogue has a narrower type universe.
-- Keep scalar aliases here so they cannot be decoded as records or
-- silently replaced by the representation of a distinct type.
structure SourceTypes extends Calls.Catalogue where
  scalars : List (String × Abi) := []
  slots : InlineScalar.Table := []
  imports : Names.Frame := []

instance : Coe SourceTypes Calls.Catalogue := ⟨SourceTypes.toCatalogue⟩

def SourceTypes.occupied (c : SourceTypes) (k : String) :=
  (c.names.lookup k).isSome || (c.scalars.lookup k).isSome

def timeType (opened : Names.Frame) (xs : Terms) : Option Abi := do
  let (root,member) ← match xs with
    | [f] => some (f,none)
    | [f,dot,name] => do guard (dot.text == "."); pure (f,some name.text)
    | _ => none
  let decl ← Opened.resolve Opened.core opened root.text member
  guard (decl.site.1 == "core:time/Duration")
  return .duration

-- A predicate belongs to the declaration. Type alternatives are
-- resolved here so that a caller cannot change their meaning. Value
-- predicates keep the syntax until the actual constant slots exist.
inductive Restriction where
  | types (name : String) (neg : Bool) (entries : List Abi)
  | values (name : String) (neg : Bool) (rhs : Terms)

structure Header where
  symbol : String
  head : Linking.Head Abi
  opened : Names.Frame
  body : Terms
  weight : Nat
  catalogue : SourceTypes
  fills : List (String × Expr) := []
  staged : List String := []
  globals : Choice.Constants := []
  computed : List (String × Expr) := []
  variables : List String := []
  -- A hint from the first pass over resolved bodies. Formation checks
  -- every result again on the actual access-specialized graph.
  independent : Bool := false
  noAlloc : Option Site := none
  -- Preserve source positions only while routing a call. Type arguments
  -- bind variables but never occupy runtime parameter or value slots.
  typeLabels : List String := []
  genericFills : List (String × Terms) := []
  platform : String × String := ("","")
  promoted : List String := []
  constraints : List Restriction := []
  -- Extra instances demanded by type queries are checked at closure.
  -- These roots do not add execution edges to any procedure.
  queryRoots : List Callee := []
  contract : Option Contracts.Form := none

abbrev Table := List (String × Header)

def typeName : String → Option Abi
  | "Integer" => some (.big .integer)
  | "Rational" => some (.big .rational)
  | "f16" => some (.floating .half)
  | "f32" => some (.floating .single)
  | "f64" => some (.floating .double)
  | "int" => some (.base .int)
  | "string" => some (.base (.info .text))
  | "bool" => some (.base .bool)
  | key => (WordType.read key).map Abi.nativeWord

def binder (n : Calls.Node) := n.id && (typeName n.text).isNone

def extent (dim : Calls.Node) : Option Nat := do
  guard (dim.text == "[")
  let [count] := dim.body | none
  let n ← Blocks.number (ThorFrontResolve.spelling count.text)
  return n.toNat

-- Pointer projection can borrow an integer, a boolean or a structure of
-- plain inline fields. No hidden cleanup ticket or slice permission
-- can pass through this particular path.
def inlineTarget (c : SourceTypes) : Nat → Calls.Ty → Bool
  | _,.int | _,.bool => true
  | n+1,.record shape =>
    if (InlineScalar.resolve c.slots (.record shape)).isSome then true else
    (Records.fields c shape).any fun fs =>
      !fs.isEmpty && fs.all fun f => inlineTarget c n f.ty
  | _,_ => false

def addressTarget (c : SourceTypes) := inlineTarget c (c.records.length+1)

-- Read inner dimensions first. An omitted dimension denotes a slice,
-- never a zero-length fixed array. [?] is allowed only on literals.
def typeUsing (size : Calls.Node → Option Nat) (c : SourceTypes) : Terms → Option Abi
  | [] => none
  | [t] => typeName t.text <|> (c.names.lookup t.text).map Abi.base <|>
    c.scalars.lookup t.text <|> timeType c.imports [t]
  | dim::rest => do
    if let some t := timeType c.imports (dim::rest) then return t
    if let some a := c.arrow (dim::rest) then
      guard (!a.pureFn || a.result.isSome)
      return .base (.callback a)
    let elem ← typeUsing size c rest
    if dim.text == "^" then
      let .base ty := elem | none
      guard (addressTarget c ty)
      return .pointer ty
    if dim.text == "[" && dim.body.map Calls.Node.text == ["dynamic"] then
      guard (elem == .base .int)
      return .dynamicInts false
    if dim.text == "[" && dim.body.isEmpty then
      match elem with
      | .base .int => return .base .slice
      | .base .slice => return .rows 0 false
      | .rows n false => return .rows (n+1) false
      | _ => none
    return .fixed (← size dim) elem

def declaredType (c : SourceTypes) := typeUsing extent c

def parameter (c : SourceTypes) (xs : Terms) : Option (Linking.Formal Abi) := do
  let name::colon::ts := xs | none
  guard (binder name && colon.text == ":")
  return ⟨name.text,name.site,⟨← declaredType c ts,.inferred,none,false⟩⟩

-- Values here are checked at the declaration, before any call can
-- supply a different argument. A missing argument never resolves in
-- the caller's value environment. Automatic captures use the original
-- argument syntax and remain separate from ordinary value defaults.
abbrev Fills := List (String × Expr)
abbrev Params := List (Linking.Formal Abi)

def defaultNumber (target : Option Abi) (v : Untyped.Scalar) : Option (Abi × Expr) := do
  let t := target.getD (match v with
    | .whole _ => .base .int | .decimal .. => .floating .double | .flag _ => .base .bool)
  guard t.members.isNone
  let numeric ← match t.storage,v with
    | .nativeWord w,.whole i => do guard (w.fits i); pure (Item.nativeWord w i)
    | _,_ => do
      let k ← match t.storage with
        | .base .int => some Untyped.Target.integer
        | .base .bool => some .boolean
        | .floating w => some (.floating w)
        | _ => none
      Untyped.convert k v
  return (t,if t == t.storage then .literal numeric else
    .primitive ("#default",0,0) (.scalar (.relabel t.storage t)) [.literal numeric])

-- Only a member name or an explicit conversion can introduce an
-- enum constant. A numeric literal can initialize its backing integer
-- but cannot be assigned directly to an enum.
def enumConstant (t : Abi) (name : Calls.Node) : Option Expr := do
  guard name.id
  let n ← (← t.members).lookup name.text
  let (_,raw) ← defaultNumber (some t.storage) (.whole n)
  return .primitive name.site (.scalar (.relabel t.storage t)) [raw]

def defaultTerm (c : SourceTypes) (weight : Nat) (expected : Option Abi) (xs : Terms) :
    Option (Abi × Expr) := do
  if let [dot,name] := xs then
    if dot.text == "." then
      let t ← expected
      return (t,← enumConstant t name)
  if let [root,dot,name] := xs then
    if dot.text == "." then
      let t ← declaredType c [root]
      guard (expected.all (· == t))
      return (t,← enumConstant t name)
  if let [x] := xs then
    let cs := x.text.toList
    if cs.any (fun c => c == '.' || c == 'e' || c == 'E') then
      if let some d := Exact.decimal cs then
        guard (d.cycle.isEmpty && d.scale.natAbs ≤ 400 && d.polarity == 1)
        return ← defaultNumber expected (.decimal d.exact)
  match ← Choice.literalValue [] weight xs with
  | .integer n => defaultNumber expected (.whole n)
  | .flag b => defaultNumber expected (.flag b)
  | .text s => do
    let ty := Abi.base (.info .text)
    guard (expected.all (· == ty))
    return (ty,.literal (.data (Calls.textChunk s.bytes)))
  | .sequence a => do
    guard (a.outer == .array && a.elem == .number "int")
    let ty := Abi.fixed a.content.length (.base .int)
    guard (expected.all (· == ty))
    let es ← a.content.mapM fun x => do
      let .num n := x | none
      let v ← Untyped.defaultValue (.whole n)
      pure (Resolved.Tree.literal v)
    return (ty,.primitive (← Calls.region xs) (.construct es.length (.base .int)) es)

def addParameters (c : SourceTypes) (weight : Nat) (prev : Params × Fills)
    (group : Calls.Group) : Option (Params × Fills) := do
  let (before,fills) := prev
  let (ns,rhs) := group
  guard (ns.all binder)
  let plain := before.filter (·.param.supplied.isNone)
  if let some (.supplied locked what) := Calls.metadata (plain.map Linking.Formal.name) rhs then
    let [n] := ns | none
    guard (what != .location)
    let arg : Linking.Formal Abi :=
      ⟨n.text,n.site,⟨.base (.info .text),.inferred,some (locked,what),false⟩⟩
    return (before ++ [arg],fills)
  guard (plain.length == before.length)
  if let [raw,value] := Calls.split "=" rhs then
    let [n] := ns | none
    let written ← if raw.isEmpty then some none else (declaredType c raw).map some
    let (ty,v) ← defaultTerm c weight written value
    return (before ++ [⟨n.text,n.site,⟨ty,.inferred,none,false⟩⟩],(n.text,v)::fills)
  let t ← declaredType c rhs
  return (before ++ ns.map (fun n => ⟨n.text,n.site,⟨t,.inferred,none,false⟩⟩),fills)

def formals (c : SourceTypes) (weight : Nat) (xs : Terms) : Option (Params × Fills) := do
  let terms := Choice.elements xs
  if let some plain := terms.mapM (parameter c) then return (plain,[])
  let parts ← terms.mapM Calls.qualifiedParam
  let tags := parts.filterMap Prod.snd
  let groups ← Calls.groupParts (parts.map Prod.fst)
  let (args,fills) ← groups.foldlM (addParameters c weight) ([],[])
  let params ← args.mapM fun f => do
    let some mode := tags.lookup f.binder | return f
    guard (f.param.type == .base .slice && f.param.supplied.isNone &&
      !(fills.lookup f.name).isSome)
    let t := if mode == .readOnly then Abi.protectedSlice else .base .slice
    return {f with param := {f.param with type := t, permission := mode}}
  return (params,fills)

def resultTypes (c : SourceTypes) (ts : Terms) : Option (List (Result Abi)) := do
  if let [pack] := ts then
    if pack.text == "(" then
      let groups := Choice.elements pack.body
      guard (!groups.isEmpty)
      if pack.body.any (·.text == ":") then
        let rows ← (← Calls.groupParts groups).mapM fun (names,rhs) => do
          guard (names.all binder)
          let t ← declaredType c rhs
          return names.map fun x => Result.mk t (some (x.text,x.site))
        return rows.flatten
      return ← groups.mapM fun g => do return ⟨← declaredType c g,none⟩
  return [⟨← declaredType c ts,none⟩]

-- Value parameters enter the instance key in declaration order.
-- They have no runtime slot. Keep the pre-specialization formals
-- for routing positional and named arguments at the call site.
def Header.runtime (h : Header) : Params :=
  h.head.inputs.filter fun f => !h.staged.contains f.name

def Header.instantiated (h : Header) (key : Callee) : Linking.Head Abi :=
  {h.head with key, inputs := h.runtime}

def staticParameters (args : Terms) : Option (Terms × List String) := do
  let groups := Choice.elements args
  if !args.any (·.text == "$") then return (args,[])
  let mut names : List String := []
  for row in groups do
    let name::rest := row | none
    if name.text == "$" then
      let [key,colon,ty] := rest | none
      guard (binder key && colon.text == ":" && ["int","bool","string"].contains ty.text)
      names := key.text :: names
    else
      guard (!row.any (fun x => x.text == "$" || x.text == "#" || x.text == "="))
  return (args.filter (·.text != "$"),names.reverse)

structure Parameters where
  args : Params
  fills : Fills := []
  staged : List String := []
  vars : Calls.Types := []
  labels : List String := []
  defaults : List (String × Terms) := []

-- The leading dollar in '$T: typeid' binds a type at this position.
-- In 'x: $T' the type comes from x, and '$N: int' binds a constant.
-- Keep all three binder classes distinct through named association.
def genericParameters (c : SourceTypes) (ts : Terms) : Option Parameters := do
  let parts := Choice.elements ts
  let marked := parts.filterMap fun row => match row with
    | sigil::x::_ => if sigil.text == "$" then some x.site else none
    | _ => none
  let groups ← Calls.groupParts (parts.map fun row =>
    if row.head?.any (·.text == "$") then row.drop 1 else row)
  let mut vars : Calls.Types := []
  let mut staged := []
  let mut env : Calls.Env := []
  let mut explicit := false
  let mut defaults := []
  for (ns,rhs) in groups do
    guard (ns.all binder)
    if ns.any (fun n => marked.contains n.site) then
      let [x] := ns | none
      let [ty] := rhs | none
      if ty.text == "typeid" then
        guard (((vars ++ c.names).lookup x.text).isNone && !c.occupied x.text)
        vars := (x.text,.formal x.text)::vars
        explicit := true
        continue
      guard (["int","bool","string"].contains ty.text)
      staged := x.text::staged
    let ty ← match Calls.split "=" rhs with
      | [t] => pure t
      | [t,raw] => do
        let [x] := ns | none
        guard (!raw.isEmpty && !t.isEmpty)
        defaults := (x.text,raw)::defaults
        pure t
      | _ => none
    guard (ty.all (·.text != "#") &&
      (ty.head?.all (·.text != "$") || (ty.length == 2 && ty[1]?.any binder)))
    let (more,bound) ← Calls.formalGroup c (vars,env) (ns,ty)
    vars := more
    env := bound
  guard (!vars.isEmpty && (vars.map Prod.fst ++ env.map Prod.fst).Nodup)
  let args := env.map fun (name,b) =>
    Linking.Formal.mk name b.atName ⟨Abi.base b.ty,.inferred,b.ty.capture,false⟩
  let labels := if explicit then groups.flatMap (fun g => g.1.map (·.text)) else []
  return {args,staged := staged.reverse,vars := vars.reverse,labels,defaults := defaults.reverse}

def parameterBindings (c : SourceTypes) (weight : Nat) (ts : Terms) :
    Option Parameters := do
  if let some (plain,staged) := staticParameters ts then
    let (args,fills) ← formals c weight plain
    return {args,fills,staged}
  genericParameters c ts

-- Choose a candidate permission for each result separately. It is
-- checked, never trusted: formation must give every retained return
-- the selected types. For a direct parameter or subview use that
-- parameter's access. More complex expressions with a mix of protected
-- and writable return paths can be left open by this partial rule.
def viewResults (params : Params) (body : Terms) (outputs : List (Result Abi)) :
    List (Result Abi) :=
  if !outputs.any (·.type == .base .slice) then outputs else
  let statements := Choice.statements body
  let rhs := match statements.getLast? with
    | some (ret::args) => if ret.text == "return" then Calls.arguments args else []
    | _ => []
  let fallback := if params.any (·.param.type == .protectedSlice) then
    Abi.protectedSlice else .base .slice
  outputs.zipIdx.map fun (r,i) =>
    if r.type != .base .slice then r else
    let source : Option Abi := do
      let x::suffix ← rhs[i]? | none
      guard (x.id && suffix.all (·.text == "["))
      -- A terminal result can name a local immutable header. This is a
      -- permission candidate only. Even a correctly typed return can
      -- leave its target behind on the stack, which execution checks.
      for stmt in statements.dropLast do
        if let [lhs,tail] := Calls.split ":" stmt then
          if lhs.map Calls.Node.text == [x.text] then
            let sep ← tail.find? (fun tok => tok.text == ">" || tok.text == "=")
            return if sep.text == ">" then Abi.protectedSlice else .base .slice
      let f ← params.find? (fun (a : Linking.Formal Abi) => a.name == x.text)
      guard (f.param.type == .base .slice || f.param.type == .protectedSlice)
      return f.param.type
    {r with type := source.getD fallback}

def hasPointer : Abi → Bool
  | .pointer _ => true
  | .fixed _ t => hasPointer t
  | _ => false

-- A using marker applies to one formal. Keep the declaration order and
-- all original sites for source binding and named argument placement.
def usingInputs (ts : Terms) : Option (Terms × List String) := do
  if !ts.any (·.text == "using") then return (ts,[])
  let mut previous := ","
  let mut raw := []
  let mut promoted := []
  for node in ts do
    if node.text == "using" then
      guard (previous == ",")
    else
      if previous == "using" then
        guard (binder node)
        promoted := node.text::promoted
      raw := node::raw
    previous := node.text
  guard (previous != "using")
  return (raw.reverse,promoted.reverse)

def restrictions (c : SourceTypes) (types staged : List String) (xs : Terms) :
    Option (List Restriction) := do
  let kw::rest := xs | return []
  guard (kw.text == "where" && !rest.isEmpty)
  -- Split only top-level conjunctions. Logical operators inside a
  -- domain or an interval endpoint belong to that expression.
  let clauses := (Calls.arguments rest).flatMap (fun part => Calls.split "&&" (Choice.ungroup part))
  guard (!clauses.isEmpty)
  clauses.mapM fun clause => do
    let k::op::domain := Choice.ungroup clause | none
    guard (["in","not_in"].contains op.text && !domain.isEmpty)
    let neg := op.text == "not_in"
    if types.contains k.text then
      let [box] := Choice.ungroup domain | none
      guard (box.text == "[")
      let entries ← (Choice.elements box.body).mapM (declaredType c)
      return .types k.text neg entries
    guard (staged.contains k.text)
    return .values k.text neg domain

def header (c : SourceTypes) (opened : Names.Frame) (weight : Nat) (xs : Terms)
    (contracted : Bool := false) : Option Header := do
  let c := {c with imports := opened}
  let n::a::b::kind::args::tail := xs | none
  guard ((binder n || n.text == "main") && a.text == ":" && b.text == ":" &&
    ["proc","fn"].contains kind.text && args.text == "(")
  let (raw,promoted) ← usingInputs args.body
  let ⟨params,fills,staged,vars,labels,defaults⟩ ← parameterBindings c weight raw
  for x in promoted do
    let param ← params.find? (·.name == x)
    let shape ← match param.param.type with
      | .pointer (.record shape) | .base (.record shape) => some shape
      | _ => none
    guard (addressTarget c (.record shape) && !staged.contains x)
  guard (params.map Linking.Formal.name).Nodup
  let body ← tail.getLast?
  guard (body.text == "{")
  let outputTerms := tail.dropLast.takeWhile (·.text != "where")
  let constraints ← restrictions c (vars.map Prod.fst) staged (tail.dropLast.drop outputTerms.length)
  let outputs : List (Result Abi) ← match outputTerms with
    | [] => some []
    | arrow::ts => do
      guard (arrow.text == "->")
      resultTypes {c with names := vars ++ c.names} ts
  -- A borrowed scalar address can cross a helper boundary. Returning a
  -- pointer needs a separate origin and escape judgment.
  guard (!outputs.any (fun r => hasPointer r.type))
  if kind.text == "fn" then
    guard (!params.any (fun f => hasPointer f.param.type))
    -- A pure caller needs the recursive input and independent-result
    -- judgment before any row header can cross its boundary.
    let nested : Abi → Bool := fun t => match t with | .rows .. => true | _ => false
    guard (!params.any (fun f => nested f.param.type) && !outputs.any (fun r => nested r.type))
  -- A fn borrows its input even when the caller must supply writable
  -- storage. Preserve the declared permission for argument checking.
  if kind.text == "fn" then
    guard (!(params.any (·.param.type == .dynamicInts false) ||
             outputs.any (·.type == .dynamicInts false)))
  let params := if kind.text != "fn" then params else params.map fun f =>
    if f.param.type == .base .slice then
      {f with param := {f.param with type := .protectedSlice}}
    else f
  -- The name of a contracted result selects a component of the
  -- promise. Keep it even where the ordinary scalar evaluator cannot
  -- materialize a mutable result slot for a slice.
  guard ((contracted && kind.text == "proc") || outputs.all (fun r => r.type != .base .slice ||
    (r.binder.isNone && (kind.text == "proc" || outputs.length == 1))))
  -- A pure result must discharge the additional independent-result
  -- judgment on the resolved graph. It never inherits input permissions.
  let outputs := if kind.text == "fn" then outputs else viewResults params body.body outputs
  let named := outputs.filterMap fun r => r.binder.map Prod.fst
  guard ((params.map Linking.Formal.name ++ named ++ vars.map Prod.fst).Nodup)
  let pureFn := kind.text == "fn"
  guard (!pureFn || !outputs.isEmpty)
  guard (n.text != "main" || (!pureFn && params.isEmpty && vars.isEmpty && outputs.isEmpty))
  return ⟨n.text,⟨(n.site,[]),pureFn,"odin",params,outputs⟩,opened,body.body,weight,c,fills,staged,[],[],vars.map Prod.fst,false,none,labels,defaults,("",""),promoted,constraints,[],none⟩

structure Row where
  opened : Names.Frame
  weight : Nat
  terms : Terms
  raw : ThorInput.Bytes
  noAlloc : Option Site := none
  nativeBounds : Bool := false
  contract : Option Contracts.Form := none

-- The marker is a comment, so its position is recoverable only before
-- discarding the package identifier. Inspect the original suffix, not
-- the file name of the caller or the first file in the package.
def fileParts (file : String) (raw : ThorInput.Bytes) : Option (List Terms × List Terms × Bool) := do
  let tokens ← Calls.tokens file raw
  let parts ← if tokens.any (·.text == "@") then do
    pure ((← Notices.sections raw (tokens.length+1) tokens).map Prod.fst)
  else some (Calls.split ";" tokens)
  let pkg::rest := parts | none
  guard (pkg.map Calls.Node.text == ["package","main"])
  let uses := rest.takeWhile Notices.isImport
  let rows := rest.drop uses.length
  let decls := if rows.getLast?.any List.isEmpty then rows.dropLast else rows
  guard (!decls.isEmpty)
  return (uses,decls,Packages.marked raw (← pkg.getLast?).site.2.2)

def callable (r : Row) := Notices.procBody r.terms

structure Page where
  rows : List Row
  promises : Terms
  tags : Attributes.Policies

def imports (modules : Opened.Modules) (uses : List Terms) :
    Option (Names.Frame × Attributes.Policies) := do
  let annotated ← uses.mapM (Notices.annotate true)
  let opened ← Opened.file modules (annotated.map (·.body))
  return (opened,annotated.flatMap (·.tags))

-- Keep the clause and the original span on the same declaration that
-- supplies the typed body. Never route a contract through an import,
-- local, constant, main, fn or a procedure type.
def annotatedProcedure (xs : Terms) : Option (Notices.Annotated × Option Contracts.Form) := do
  let (attrs,body) ← Attributes.peel xs {}
  let a ← Notices.policyFor true attrs.policy body
  if attrs.contract.isEmpty then return (a,none)
  let [atSign,form] := attrs.contract | none
  let name::_::_::kind::_ := body | none
  guard (atSign.text == "@" && Notices.procBody body && name.text != "main" &&
    kind.text == "proc" && (← Notices.names body).length == 1)
  return (a,some (← Contracts.annotation form))

def fileDeclaration (opened : Names.Frame) (unit : Selection.Unit) (native : Bool) (xs : Terms) :
    Option (Row × Terms × Attributes.Policies) := do
  let raw := unit.original.raw
  let (a,contract) ← annotatedProcedure xs
  guard (!Notices.isImport a.body)
  let result ← Notices.inside raw a.body
  let r : Row := ⟨opened,raw.length+1,result.body,raw,a.policy.free <|> unit.noAlloc,native,contract⟩
  guard (a.policy.free.isNone || callable r)
  let promised := if a.policy.unused.isSome then a.targets else []
  return (r,promised,a.tags ++ result.tags)

def page (modules : Opened.Modules) (unit : Selection.Unit) : Option Page := do
  let (uses,decls,native) ← fileParts (Origins.key unit.original.dir unit.original.name) unit.body
  let (opened,tags) ← imports modules uses
  let data ← decls.mapM (fileDeclaration opened unit native)
  return ⟨data.map Prod.fst,data.flatMap (·.2.1),tags ++ data.flatMap (·.2.2)⟩

def fileHeaders (modules : Opened.Modules) (unit : Selection.Unit) : Option (List Row) :=
  (page modules unit).map (·.rows)

-- A package promise covers all active siblings, including uncalled
-- procedures and definitions appearing before the marked declaration.
-- No caller can pick a different set of policies for the same sources.
def checkedPages (host : Platform) (input : Origins.Prepared) : Option (List Page) := do
  let fs ← Selection.sources host input
  let modules := Opened.available (Packages.context host input)
  let pages ← fs.mapM (page modules)
  let targets := pages.flatMap Page.promises
  guard ((pages.flatMap Page.tags).map Prod.fst).Nodup
  guard (targets.isEmpty || pages.all fun p => p.rows.all fun row =>
    Notices.unmentioned row.weight targets [row.terms])
  return pages

def sourcePolicies (host : Platform) (input : Origins.Prepared) : Option Attributes.Policies :=
  (checkedPages host input).map (·.flatMap Page.tags)

-- Resolve only nonrecursive plain layouts. A type alias keeps the
-- original identity. Unresolved fields wait for another round, so
-- changing file order cannot make a cycle into a finite layout.
-- Initializers are evaluated in declaration order. The last value
-- determines the next implicit code, even after aliases or a reset.
-- An earlier member shadows a package constant with the same name.
def enumFields (w : WordType) (env : Choice.Constants) (weight : Nat) (body : Terms) :
    Option EnumLayout.Fields := do
  let mut known := env
  let mut next : Int := 0
  let mut specs := []
  for field in Choice.elements body do
    let k::tail := field | none
    guard (k.id && k.text != "_")
    let explicit ← if tail.isEmpty then some none else do
      let eq::rhs := tail | none
      guard (eq.text == "=" && !rhs.isEmpty)
      let .integer n ← Choice.literalValue known weight rhs | none
      pure (some n)
    let value := explicit.getD next
    known := (k.text,Choice.Scalar.integer value)::known
    next := value+1
    specs := (k.text,explicit)::specs
  EnumLayout.make w specs.reverse

def enumDeclaration (c : SourceTypes) (known : Choice.Constants) (weight : Nat)
    (key : String) (ts : Terms) : Option Abi := do
  let body ← ts.getLast?
  guard (body.text == "{")
  let t ← if ts.length == 1 then some (Abi.base .int) else declaredType c ts.dropLast
  let w ← match t with
    | .base .int => some (WordType.mk true 64)
    | .nativeWord w => some w
    | _ => none
  let members ← enumFields w known weight body.body
  return .named (.enumeration key members) (← t.reprOf)

-- Install auxiliary field layouts alongside their enclosing record.
-- A field type reached by two different aliases must use one descriptor.
def recordDeclaration (c : SourceTypes) (name key : String) (body : Terms) : Option SourceTypes := do
  let mut acc := c
  let mut fields := []
  for (names,ts) in ← Calls.groupParts (Choice.elements body) do
    let (field,scalar) ← if let some t := Records.memberType c ts then some (t,none) else do
      let ty ← declaredType c ts
      let descriptor ← InlineScalar.layout ty
      pure (Calls.Ty.record descriptor,some (descriptor,ty))
    if let some (descriptor,ty) := scalar then
      let identity := descriptor.layout.identity
      if let some previous := acc.slots.lookup identity then
        guard (previous == ty)
      else
        acc := {acc with records := descriptor::acc.records, slots := (identity,ty)::acc.slots}
    for n in names do fields := (n.text,field)::fields
  let shape ← Records.recordLayout key fields.reverse
  return {acc with names := (name,.record shape)::c.names,records := shape::acc.records}

def addType (c : SourceTypes) (row : Row) (known : Choice.Constants) : Option SourceTypes := do
  let name::a::b::rhs := row.terms | none
  guard (binder name && a.text == ":" && b.text == ":" && !c.occupied name.text)
  if let some a := c.arrow rhs then
    guard (a.bound && (!a.pureFn || a.result.isSome))
    return {c with names := (name.text,.callback a)::c.names}
  if rhs.head?.any (·.text == "enum") then
    let t ← enumDeclaration c known row.weight name.text rhs.tail
    return {c with scalars := (name.text,t)::c.scalars}
  if rhs.head?.any (·.text == "struct") then
    let [_,body] := rhs | none
    guard (body.text == "{")
    let added ← recordDeclaration {c with imports := row.opened} name.text name.text body.body
    return {added with imports := c.imports}
  -- A second 'distinct' always introduces a fresh identity. By
  -- contrast a type alias retains its defining name, even over files.
  let fresh := rhs.head?.any (·.text == "distinct")
  let ts := if fresh then rhs.drop 1 else rhs
  if let some t := declaredType {c with imports := row.opened} ts then
    if fresh then
      let key := match t.members with
        | some fields => Identity.enumeration name.text fields
        | none => Identity.localName name.text
      let ty := Abi.named key (← t.reprOf)
      return {c with scalars := (name.text,ty)::c.scalars}
    if t.reprOf.isSome && (c.simple rhs).isNone then
      return {c with scalars := (name.text,t)::c.scalars}
  guard (!fresh)
  let t ← c.simple rhs
  guard (Records.supported t || t.callable)
  return {c with names := (name.text,t)::c.names}

structure Globals where
  types : SourceTypes := {}
  values : Choice.Constants := []

-- In the plain request domain no -define option is in effect. A config
-- key is a spelling, not a reference to a declaration of the same name.
def constantTerm (known : Choice.Constants) (weight : Nat) (xs : Terms) :
    Option Choice.Scalar := do
  if let [hash,name,group] := xs then
    if hash.text == "#" && name.text == "config" && group.text == "(" then
      let [[key],fallback] := Calls.arguments group.body | none
      guard (key.id && !fallback.isEmpty)
      return ← Choice.eval known weight fallback
  let chosen ← StaticGroup.select known (Choice.eval known weight) weight xs
  Choice.eval known weight chosen

def install (known : Globals) (r : Row) : Option Globals := do
  let name::a::b::rhs := r.terms | none
  guard ((binder name || name.text == "_") && a.text == ":" && b.text == ":" &&
    !known.types.occupied name.text && (known.values.lookup name.text).isNone)
  if name.text != "_" then
    if let some added := addType known.types r known.values then return {known with types := added}
  let value ← constantTerm known.values r.weight rhs
  if let .sequence _ := value then none
  -- A discard still demands a constant. It never introduces a binding.
  if name.text == "_" then return known
  return {known with values := (name.text,value)::known.values}

-- Expand only the chosen result syntax. Keep the original file,
-- import scope and binder positions. Later passes may interleave
-- these declarations with forward references in other files.
def expandRow (known : Globals) (row : Row) : Option (List Row) := do
  let g ← StaticGroup.parse row.terms
  let parts ← StaticGroup.expand known.values (Choice.eval known.values row.weight) row.weight g
  return parts.map fun terms => {row with terms}

def pendingCost := StaticGroup.budget Row.terms

-- A pass must consume a declaration or open a group. Cycles and dangling
-- references cannot introduce an arbitrary value through the work list.
def pass (c : Globals) (rows : List Row) :=
  rows.foldl (fun (known,rest) row =>
    match install known row with
    | some updated => (updated,rest)
    | none => match expandRow known row with
      | some parts => (known,parts.reverse ++ rest)
      | none => (known,row::rest)) (c,([] : List Row))

-- Stop at the first fixed point. A remaining row might depend on a
-- function body, so do not discard it or invent a default value.
def resolveTypes : Nat → Globals → List Row → Option (Globals × List Row)
  | _,c,[] => some (c,[])
  | 0,_,_ => none
  | k+1,c,rows => do
    let (next,pending) := pass c rows
    if pendingCost pending.reverse < pendingCost rows then resolveTypes k next pending.reverse
    else return (next,pending.reverse)

structure Demand where
  name : Option String
  explicitRun : Bool
  rhs : Terms
  origin : Row

-- A directive without a binder must still be discharged. The explicit
-- #run policy belongs to one call and must not authorize its siblings.
def demand (r : Row) : Option Demand := do
  if let [hash,kw,args] := r.terms then
    if hash.text == "#" && kw.text == "assert" && args.text == "(" then
      guard (hash.site.2.2 == kw.site.2.1 && !args.body.isEmpty)
      return ⟨none,false,args.body,r⟩
  let name::a::b::rest := r.terms | none
  guard (binder name && name.text != "_" && a.text == ":" && b.text == ":")
  let x::_ := rest | none
  if x.text == "#" then
    let _::run::body := rest | none
    guard (run.text == "run" && x.site.2.2 == run.site.2.1)
    match body with
    | [f,args] => guard (binder f && args.text == "(")
    | [root,dot,f,args] =>
      guard (root.id && dot.text == "." && f.id && args.text == "(")
    | _ => none
    return ⟨some name.text,true,body,r⟩
  guard (!["proc","fn","struct","union","enum","distinct","bit_field","bit_set","typeid"].contains x.text)
  return ⟨some name.text,false,rest,r⟩

def sourceHeader (c : SourceTypes) (r : Row) : Option Header := do
  let h ← header {c with source := r.raw, odinBounds := r.nativeBounds} r.opened r.weight r.terms r.contract.isSome
  -- Concrete instantiations alone cannot justify a promise about
  -- every future type or compile-time value of an annotated template.
  guard ((r.noAlloc.isNone && r.contract.isNone) || (h.staged.isEmpty && h.variables.isEmpty))
  return {h with noAlloc := r.noAlloc,contract := r.contract}

def assembleHeaders (host : Platform) (families : List (List Row)) (g : Globals)
    (pending : List Demand) : Option Table := do
  let procs := families.flatten.filter callable
  let hs ← procs.mapM (sourceHeader g.types)
  let names := hs.map Header.symbol ++ g.types.names.map Prod.fst ++ g.types.scalars.map Prod.fst ++ g.values.map Prod.fst ++ pending.filterMap Demand.name
  -- An imported binding lives in this file alone. An actual conflict
  -- with a package declaration cannot be settled by declaration order.
  guard (families.all fun rows => rows.head?.all fun r =>
    r.opened.all fun b => !names.contains b.1)
  guard (names.Nodup && names.contains "main" &&
    hs.all (fun f => (f.head.inputs.all fun p => !names.contains p.name) &&
      f.head.outputs.all fun r => r.binder.all fun b => !names.contains b.1))
  return hs.map fun f => (f.symbol,{f with globals := g.values,platform := host.host})

-- The default Odin convention makes a local copy up to 16 bytes.
-- For larger aligned integer arrays a direct reference to a local may
-- survive into the callee. Only apply that layout on modeled targets.
def transport (platform : String × String) (ty : Abi) : Option Abi := do
  if let .dynamicInts _ := ty then
    guard (["linux","darwin","macos"].contains platform.1 &&
      ["amd64","arm64","aarch64"].contains platform.2)
    return ty
  let .fixed n (.base .int) := ty | return ty
  if 8*n ≤ 16 then return ty
  guard (["linux","darwin","macos"].contains platform.1 &&
    ["amd64","arm64","aarch64"].contains platform.2)
  return .indirectInts n

def Header.transported (h : Header) (platform : String × String) : Option Header := do
  let inputs ← h.head.inputs.mapM fun i => do
    let ty ← transport platform i.param.type
    pure {i with param := {i.param with type := ty}}
  return {h with head := {h.head with inputs},platform}

def callingConvention (platform : String × String) (hs : Table) : Option Table :=
  hs.mapM fun (name,h) => do return (name,← h.transported platform)

theorem declared {c xs f} (ok : parameter c xs = some f) :
    ∃ name colon ts, xs = name::colon::ts ∧ binder name ∧ colon.text = ":" ∧
      f.name = name.text ∧ f.binder = name.site ∧ declaredType c ts = some f.param.type := by
  unfold parameter at ok
  split at ok
  · rename_i name colon t
    obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ty,chosen,val⟩ := Option.bind_eq_some_iff.mp rest
    cases val
    simp [guard,failure] at valid
    exact ⟨name,colon,t,rfl,valid.1,valid.2,rfl,rfl,chosen⟩
  · contradiction

end Production.Standard.General.Reference.Surface
