import P3GeneralSourceFormats
import P3GeneralSourceArguments

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

namespace Operand

-- Slot matching still checks both operands against the selected type.
-- For a constant pair no target width is introduced by this constructor.
def runtimeOp (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) :
    Option Operand := do
  if (header t).kind == "Binary" && ["in","not_in"].contains (header t).op then
    return ← member u t (← role t xs "left") (← role t xs "right")
  let (op,sites,args) ← scalarForm known scalar u t xs
  if op.inputs.any (fun ty => (numberKind ty).isSome) then
    if let some x ← evaluateNumeric op (args.map scalar) then return .exact x
  return .compute op sites args

def explicitJob : Operand → Bool
  | .unwrap _ x xs => explicitJob x || xs.any explicitJob
  | .directive _ forced x => forced || explicitJob x
  | .dispatch _ _ _ x args => explicitJob x || args.any explicitJob
  | .choice _ args _ | .series _ _ args | .compute _ _ args | .call _ args => args.any explicitJob
  | _ => false

-- Lexical selection is required even for a predeclared constant.
-- A name from the procedure shadows an outer constant. A reference to
-- a global initializer then uses the declaration's own lexical scope.
def constructor (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (lookup : Types.Lookup) (t : Tree) : Option Ground := do
  let f ← child t "callee"
  match ← binding s a u f bs with
  | .inl name =>
    if let some ty := Types.primitive name then return ty
    guard (ThorFrontParse.thorMode u.file.name false)
    return numericType (← Numbers.Kind.read name)
  | .inr e => (← lookup e.site).ground

def castAt (u : Frontend.Unit) (t : Tree) (dst : Ground) (xs : Parts (Option Operand)) :
    Option Operand := do
  let arg ← castArgument t
  let x ← (← part xs arg.span)
  if let some c := x.scalar then return .exact (← c.convert dst)
  let (op,extra) ← conversion (site u t) (← x.known) dst
  return .compute op (site u arg :: List.replicate extra.length (site u t)) (x :: extra.map Operand.exact)

theorem castNotCall {u t dst xs c args} : castAt u t dst xs ≠ some (.call c args) := by
  intro ok
  simp only [castAt,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,choice⟩ := ok
  split at choice <;> simp [Option.bind_eq_some_iff] at choice

-- Only the zero-width callee introduced by the interpolation grammar
-- carries the original format token. A user declaration with that
-- spelling has ordinary arguments, including their original sites.
def formatted (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) :
    Option (Slot.Op × List Site × List Operand) := do
  let f ← child t "callee"
  guard ((header f).name == "__thor_interpolation" && f.span == (t.span.1,t.span.1))
  let args ← named t xs "args"
  let sites := (← group t "args").map (site u)
  let types ← args.mapM fun a => do
    let [ty] ← a.inferred | none
    pure ty
  let r ← Slot.Print.read (.mk (← spelling u t) (site u t) []) sites types
  return (⟨site u t,.format r,some (.native "string")⟩,sites,args)

def fromScope (checked : Bool) (params : List (Callee × Ground)) (writable : List Callee) (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : PartC.Site → Option Constant) (lookup : Types.Lookup)
    (t : Tree) (xs : Parts (Option Operand)) : Option Operand := do
  match (header t).kind with
  | "Compound" => literal s a u bs read lookup t xs
  | "Deref" =>
    let x ← role t xs "expr"
    referent lookup (site u t) (site u (← child t "expr")) (← x.known) x
  | "Index" => subscript u t xs
  | "Slice" => view u t xs
  | "Call" =>
    if let some (op,sites,args) := formatted u t xs then return .series op sites args
    if let some (op,sites,args) := nativeCall s a u bs t xs then return .series op sites args
    if let some dst := constructor s a u bs lookup t then
      let some k := numberKind dst | return ← castAt u t dst xs
      let (raw,swap) ← numericArguments t
      let args ← named t xs "args"
      let op ← ScalarOp.construct (site u t) k (args.map known) swap
      if let some x ← evaluateNumeric op (args.map scalar) then return .exact x
      return .compute op (raw.map (site u)) args
    if let some (op,sites,terms) := growthCall s a u bs read lookup t xs params writable then
      return .series op sites terms
    if let some (op,sites,terms) := bufferCall s a u bs read lookup t xs then return .series op sites terms
    if let some force := marker t then
      let [x] ← named t xs "args" | none
      return .directive (site u t) force x
    if let some args := named t xs "args" then
      if let some (op,sites,terms) := columnCall s a u bs t args then return .series op sites terms
      if let some op := lengthOf s a u bs t args then
        return .series op (((group t "args").getD []).map (site u)) args
      if let some c := Direct.select s a u bs t (args.map width) then return .call c args
    resolveCall checked s a u bs read lookup t xs fun p => do
      let (k,ty) ← params.find? (·.1.1 == p)
      guard (writable.contains k)
      return ty
  | "FieldValue" => role t xs "value"
  | "Paren" => role t xs "expr"
  | "WhenExpr" =>
    let b ← (← (← role t xs "cond").scalar).flag?
    role t xs (if b then "x" else "y")
  | "Ident" | "Selector" | "Literal" | "Binary" | "Unary" | "Ternary" =>
    if (header t).kind == "Unary" && (header t).op == "&" then
      let base ← role t xs "expr"
      guard (base.indirect || base.root?.any writable.contains)
      let ty ← base.known
      let carrier ← Types.representation lookup ty
      return .series ⟨site u t,.address ty carrier,some (.pointer false ty)⟩
        [site u (← child t "expr")] [base]
    if (header t).kind == "Selector" then
      if let some base := role t xs "expr" then
        let n ← child t "field"
        guard ((header t).op == "." && (header n).kind == "Ident")
        if base.known == some (numericType .rational) then
          let op ← ScalarOp.part (site u t) (header n).name
          if let some x := base.scalar then return .exact (← Constant.apply op [x])
          return .compute op [site u (← child t "expr")] [base]
        if let some (.aggregate "soa[]" row) := base.known then
          let i ← row.findIdx? (·.1 == (header n).name)
          return ← columnAt (site u t) (site u (← child t "expr")) base row i
        if let some (.aggregate "soa.row" row) := base.known then
          let i ← row.findIdx? (·.1 == (header n).name)
          return ← rowMember (site u t) (site u (← child t "expr")) base row i
        let path ← Types.routeAt lookup (site u (← child t "expr")) (← base.known) (header n).name
        return ← project lookup (site u t) (site u (← child t "expr")) base path
    -- A package selector without a value receiver can select the
    -- same live slot as an unqualified opening of that declaration.
    if ["Ident","Selector"].contains (header t).kind then
      if let some (.inr entry) := binding s a u t bs then
        if let some (key,ty) := params.find? (·.1.1 == entry.site) then return .input key ty
        if let some (.promoted select) := lookup entry.site then
          let ⟨key,ty,path,_⟩ ← select entry.name
          guard (params.contains (key,ty))
          return ← project lookup (site u t) (site u t) (.input key ty) path
    let parts := xs.map fun (x,item) => (x,item.bind scalar)
    if let some value := constantIn bs s a a u read t parts then
      -- Keep exact arithmetic visible to the allocation policy even
      -- when the comparison folds to an ordinary boolean.
      if (header t).kind == "Binary" && value.type? == some ScalarOp.boolean &&
          parts.any (fun x => ((x.2.bind Constant.type?).bind numberKind).isSome) then
        let (op,sites,args) ← scalarForm known scalar u t xs
        return .compute op sites args
      return .exact value
    runtimeOp u t xs <|> callbackPair s a u bs (Types.readScoped s a u bs lookup read) t xs
  | _ => none

def within (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : PartC.Site → Option Constant) :=
  fromScope false [] [] s a u bs read (Types.definitions s a)

def atPath (s : Universe) (sel : Selection) (file : String) (indices : List Nat) :
    Option Operand := do
  let (u,t) ← Reference.Surface.Opened.unique s.files (fun f => path f.1 == file)
  let (x,bs) ← descend u sel t [] indices
  Body.Switch.elaborate u (within s sel.global u bs (constants s sel.global sel.global)) x

theorem nested {s a u bs read t xs c args}
    (kind : (header t).kind = "Call")
    (ok : within s a u bs read t xs = some (.call c args)) :
    (named t xs "args" = some args ∧ Direct.select s a u bs t (args.map width) = some c) ∨
      chosen s a u bs read (Types.definitions s a) t xs = some (c,args) := by
  simp only [within,fromScope,kind,Bind.bind,Option.pure_def] at ok
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  split at ok
  · split at ok
    · simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨pair,_,res⟩ := ok
      cases pair
      simp only at res
      obtain ⟨_,_,_,_,v,_,result⟩ := res
      cases v <;> simp at result
    · exact False.elim (castNotCall ok)
  split at ok
  · simp at ok
  split at ok
  · simp at ok
  split at ok
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨as,_,res⟩ := ok
    split at res <;> simp at res
  split at ok
  · rename_i ys lit
    split at ok
    · simp at ok
    split at ok
    · simp at ok
    split at ok
    · cases ok
      exact .inl ⟨lit,by assumption⟩
    · exact .inr (directOnly ok)
  · exact .inr (directOnly ok)

-- Context chooses representation only after exact arithmetic. These
-- conversions preserve the declared integer width. Machine int uses
-- the existing 64-bit target.
open Resolved.Core Control

def materialize (x : Constant) : Wiring.Pack → Option Item
  | [(ty,.value)] => x.asType ty
  | _ => none

open Equations Layout
abbrev Bound (files : List Frontend.Unit) (cmd : Argv.Command) :=
  Layout.Checked (Activation Item) Item files cmd

-- The current invocation selects the live slot of the resolved key.
-- Value reads here have no address-taking or implicit write access.
def incoming (p : Site) (key : Callee) (ty : Ground) (asPlace : Bool)
    (env : Activation Item) : Term Item :=
  match Resolved.read env.locals key with
  | some x => if asPlace then values [x] else Slot.read p ty x
  | none => Resolved.malformed "missing binding"

-- Every use is elaborated at its original operand site. The parent
-- partitions results before supplying a target type to each operand.
abbrev Port := Site × Wiring.Pack

def ports (c : Direct) : Option (List Port) := do
  guard (c.bundle.all (fun b => ((c.element b).bind Slot.inlineType).isSome))
  let ps ← c.inputs
  guard (ps.length == c.written.length)
  return (c.written.map Prod.fst).zip ps

variable {files : List Frontend.Unit} {cmd : Argv.Command}

-- A job receipt substitutes the complete application, including its
-- operands. Never evaluate a replaced argument again at runtime.
def useCall (c : Direct) (env : Activation Item) (args : List (Term Item)) : Term Item :=
  match env.early.lookup c.atCall with
  | some out => values out
  | none => c.invoke args

theorem storedCall {c : Direct} {env : Activation Item} {out}
    (hit : env.early.lookup c.atCall = some out) (args) :
    useCall c env args = values out := by simp [useCall,hit]

-- Only an ordinary whole-RHS assignment supplies places. All other
-- contexts, including subexpressions of an assignment, use value mode.
def choicePlan (ks : List Callee) (s : Body.Switch.Shape) (want : Wiring.Pack)
    (plans : List (Port → Option (Bound files cmd))) (dst : List (Bound files cmd)) :
    Option (Bound files cmd) := do
  let writing := !dst.isEmpty
  guard (!writing || dst.length == want.length)
  let ports ← s.inputs want writing
  let actuals ← applyPacks plans ports
  let out := if writing then [] else want
  let tag := if writing then "switch-skip" else "switch-result"
  compose ks s.atUse (.extension tag) (dst ++ actuals) out (fun _ _ terms =>
    Body.Switch.evaluate s (terms.take dst.length) (terms.drop dst.length))

theorem switchInputs {ks s want plans dst body}
    (ok : choicePlan ks s want plans dst = some (body : Bound files cmd)) :
    ∃ ports, s.inputs want (!dst.isEmpty) = some ports ∧ ports.length = plans.length := by
  simp only [choicePlan,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ports,hit,_,done,_⟩ := ok
  exact ⟨ports,hit,(partition done).1.symm⟩

-- A switch arm sees the same destinations as the entire switch.
-- Selector and case operands have no discard context. Preserve source
-- widths so a single multi-result call can occupy multiple positions.
def maskRow (mask : List Bool) : Body.Switch.Payload → List (List Bool)
  | .keep => []
  | .yield ps => (ps.foldl (fun (rest,out) (_,n) =>
      (rest.drop n,(rest.take n)::out)) (mask,[])).2.reverse

def masked (s : Body.Switch.Shape) (mask : List Bool)
    (children : List (List Bool → Port → Option (Bound files cmd))) :=
  let n := s.selector.toList.length + s.tests.length
  let masks := List.replicate n [] ++ s.rows.flatMap (fun row => maskRow mask row.2)
  applyPacks (children.map fun f m => some (f m)) masks

-- Read the target once before any argument. Placement (including
-- defaults) finishes before the indirect event or checked nil trap.
def dispatchCall (checked : Bool) (c : Direct) : List (Term Item) → Term Item
  | [] => Resolved.malformed "missing callback expression"
  | x :: args => Control.indirect checked operations.target x c.atCall
      [Application.applyTo (c.slots.zip args) c.arity c.omitted values]

def receiving (ks : List Callee) (x : Operand) (read : Port → Option (Bound files cmd))
    (port : Port) : Option (Bound files cmd) := do
  let (p,want) := port
  let some (source,types) := (match x with
    | .input k t => some (Layout.Origin.localSlot k,[t])
    | .call c _ | .dispatch _ c .. => some (.result c.atName,c.head.signature.results)
    | .compute op .. => some (.result op.atUse,[op.output])
    | _ => none) | return ← read port
  if types == want.map Prod.fst || !want.any (fun a => match a.1 with
      | .callable .. => true
      | _ => false) then return ← read port
  guard (types.length == want.length)
  let copies ← (types.zip want).mapM fun (src,dst,role) => do
    guard (role == .value)
    transfer p source src dst
  let body ← read (p,types.map (·,Wiring.Role.value))
  let out ← compose ks p (.inheritOdin .coercion) [body] want (fun _ _ => Control.ordered)
  return {out with transfers := out.transfers ++ copies.flatten}

def placeAt (ks : List Callee) : Operand → List Bool → Port → Option (Bound files cmd)
  | .choice s args _,mask,(_,want) => do
    choicePlan ks s want (← masked s mask (args.map (fun arg mask => receiving ks arg (placeAt ks arg mask)))) []
  | .unwrap s x args,mask,(_,want) => do
    guard (want = s.result)
    let ports ← s.ports mask
    let plans := receiving ks x (placeAt ks x []) :: args.map (fun arg => receiving ks arg (placeAt ks arg []))
    let actuals ← applyPacks plans ports
    compose ks s.atUse s.rule actuals want (fun env _ => s.run env)
  | .directive atUse force x,mask,port => do
    let sub ← receiving ks x (placeAt ks x mask) port
    compose ks atUse (.extension (if force then "phase-run" else "phase-policy"))
      [sub] port.2 fun _ _ ts => Control.ordered ts
  | .exact x,_,(p,want) => do
    let v ← materialize x want
    let rule := if want.any (fun x => (numberKind x.1).isSome) then Source.Rule.extension "number-big"
      else .inheritOdin .coercion
    compose ks p rule [] want (fun _ _ _ => values [v])
  | .input key ty,_,(p,want) => do
    let [(t,role)] := want | none
    if t != ty then
      let .callable q conv ps rs := ty | none
      guard (role == .value && Slot.forwards ⟨q,conv,ps,rs⟩ t)
    if Columns.structural ty then guard (role == .value)
    let asPlace ← match role with
      | .value => some false
      | .place true _ => some true
      | _ => none
    compose ks p (.inheritOdin .lookup) [] want (fun env _ _ => incoming p key ty asPlace env)
  | .series op sites args,_,(_,want) => do
    let mode ← FileRules.atSite files op.pos
    let goals ← op.ports want sites (mode.nativeBounds (cmd.has "--odin-compatible"))
    let operands ← applyPacks (args.map (fun arg => receiving ks arg (placeAt ks arg []))) goals
    compose ks op.pos op.rule operands want (fun env owner terms =>
      let action := op.run want owner (!cmd.flags.contains "-no-bounds-check") terms
      match op.form with
      | .format _ => Slot.Print.record env.locals op.pos action
      | _ => action)
  | .compute op sites args,_,(_,want) => do
    guard (want = [(op.output,.value)] ∧ sites.length = op.inputs.length)
    let goals := sites.zip (op.inputs.map fun ty => [(ty,Wiring.Role.value)])
    let operands ← applyPacks (args.map (fun arg => receiving ks arg (placeAt ks arg []))) goals
    let rule := if (op.output :: op.inputs).any (fun t => (numberKind t).isSome)
      then Source.Rule.extension "number-big" else .inheritOdin .operation
    compose ks op.atUse rule operands want (fun _ _ => ScalarOp.run op)
  | .dispatch checked c _ target args,_,(_,want) => do
    guard (want = c.output ∧ c.bundle.isNone)
    let x ← placeAt ks target [] (c.atName,[(c.head.signature.key,.value)])
    let goals ← ports c
    let actuals ← applyPacks (args.map (fun arg => receiving ks arg (placeAt ks arg []))) goals
    compose ks c.atCall (.inheritOdin .call) (x :: actuals) want (fun _ _ => dispatchCall checked c)
  | .call c args,_,(_,want) => do
    guard (want = c.output)
    let targets ← ports c
    let actuals ← applyPacks (args.map (fun arg => receiving ks arg (placeAt ks arg []))) targets
    compose ks c.atCall (.inheritOdin .call) actuals want (fun env _ => useCall c env)

def plan (ks : List Callee) (x : Operand) := placeAt (files := files) (cmd := cmd) ks x []

-- Only an anonymous argument contributes a cleanup obligation. A
-- conditional passes its surrounding role to the selected result.
-- Argument order is postorder, so inner temporaries survive outer
-- calls and release after the later arguments, including on early exit.
def temporaries : Operand → Bool → List Site
  | .dispatch _ _ _ x args,_ => temporaries x true ++ args.flatMap (fun v => temporaries v true)
  | .call _ args,_ => args.flatMap (fun x => temporaries x true)
  | .series op _ args,used =>
    let nested := args.flatMap (fun x => temporaries x true)
    match op.form with
    | .length .. => []
    | .format r => if used && !r.manual then nested ++ [op.pos] else nested
    | _ => nested
  | .choice _ args _,used => args.flatMap fun x => temporaries x used
  | .compute _ _ args,_ => args.flatMap fun x => temporaries x false
  | .unwrap _ value args,used =>
    temporaries value false ++ args.flatMap (fun x => temporaries x used)
  | .directive _ _ x,used => temporaries x used
  | _,_ => []

def enclose (ks : List Callee) (p : Site) (x : Operand) (code : Bound files cmd) :
    Option (Bound files cmd) :=
  match temporaries x false with
  | [] => some code
  | ps => compose ks p (.extension "format-life") [code] code.val.result fun env _ _ =>
    Slot.Print.lifetime ps env (instantiate code)

def staged (ks : List Callee) (x : Operand) (mask : List Bool) (port : Port) :
    Option (Bound files cmd) := do
  enclose ks port.1 x (← receiving ks x (placeAt ks x mask) port)

-- Jobs outside a checked body cannot silently discharge a transfer.
def complete (ks : List Callee) (x : Operand) (mask : List Bool) (port : Port) :
    Option (Bound files cmd) := do
  let built ← staged ks x mask port
  guard built.transfers.isEmpty
  return built

theorem noRetype {ks c args p wanted body}
    (hit : plan ks (.call c args) (p,wanted) = some (body : Bound files cmd)) :
    wanted = c.output := by
  rw [plan,placeAt] at hit
  simp only [guard] at hit
  split at hit
  · assumption
  · contradiction

theorem contextual {ks c args p wanted body}
    (hit : plan ks (.call c args) (p,wanted) = some (body : Bound files cmd))
    (o : Occurrence) (here : o.atSource = c.atCall) :
    ∃ packs actuals, c.inputs = some packs ∧
      applyPacks (args.map fun x => receiving ks x (plan (cmd := cmd) (files := files) ks x))
        ((c.written.map Prod.fst).zip packs) = some actuals ∧
      Equations.Defined c.equation (.inherited .call) o packs wanted ∧
      ∀ terms : List (Term Item), terms.length = actuals.length →
        c.equation (.inherited .call) o packs wanted terms = some (c.invoke terms) := by
  have same := noRetype hit
  subst wanted
  simp only [plan,placeAt,ports,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,⟨_,_,packs,inputs,_,len,rfl⟩,actuals,ready,_⟩ := hit
  have size : packs.length = c.written.length := by simpa [guard] using len
  have arity : packs.length = c.slots.length := by simp [Direct.slots,size]
  have count : actuals.length = packs.length := by simpa [size] using (partition ready).2
  refine ⟨_,_,inputs,ready,Direct.allTerms c o packs here inputs arity,?_⟩
  intro terms length
  simp [Direct.equation,here,inputs,arity,length,count]

end Operand
end Production.Standard.General.Source.Raw
