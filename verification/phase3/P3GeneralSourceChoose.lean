import P3GeneralSourceArraySurface
import P3GeneralSourceSpecialize

namespace Production.Standard.General.Source.Raw.Operand
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

-- A runtime operand supplies just a type pack for inference. A literal
-- keeps its exact value until inference chooses a target representation.
def supplies : Operand → Option Types.Part
  | .exact x => some (.exact x)
  | .directive _ _ x => supplies x
  | .dispatch _ d .. | .call d _ => some (.applied d.head.outputs none)
  | x => do
    let ts ← x.inferred
    match ts with
    | [t] => return .value t
    | _ => return .expanded ts

structure Actual where
  info : Types.Part
  term : Option Operand
  notes : List Types.Mention

-- A callable port does not establish that its target is known. Only
-- an actual declaration with the same signature permits direct dispatch.
def concrete (s : Universe) (a : Catalog.Answers) (h : Types.Prototype) := do
  if !h.head.key.2.isEmpty then
    let d ← declared s a h.head.key.1
    guard (Types.inlineParent s a d).isSome
    return h.head
  let head ← Types.signature s a h.head.key.1
  guard (Types.passes head.signature h.head.signature.key)
  return head

def actual (s : Universe) (a : Catalog.Answers) (read : Tree → Types.Reading Types.Mention)
    (node : Tree) (v : Option Operand) : Option Actual := do
  if let some x := v then
    if let .input _ ty@(.callable ..) := x then
      let .target h ← (read node).value | none
      guard (h.head.signature.key == ty)
      return ⟨.target h,some x,[]⟩
    let info ← supplies x
    if let .applied [r] _ := info then
      if let .callable .. := r.type then
        let .applied [_] (some h) ← (read node).value | none
        guard (h.head.signature.key == r.type)
        return ⟨.applied [r] (some h),some x,[]⟩
    return ⟨info,some x,[]⟩
  -- A type expression contributes no runtime term. Do not silently
  -- erase a failed ordinary argument, including a failed function call.
  let formation := read node
  let p ← formation.value
  if let .target h := p then
    let head ← concrete s a h
    return ⟨p,some (.exact (.typed head.signature.key (.callback (some head.key)))),formation.evidence⟩
  if let .family _ := p then return ⟨p,none,formation.evidence⟩
  if let .contextual _ := p then
    -- A contextual compound is not a null callback. Resolution above
    -- must actually have identified the builtin at this use.
    let written ← if (header node).kind == "FieldValue" then child node "value" else some node
    let arg ← Types.ungroup written
    guard ((header arg).kind == "Ident" && (header arg).name == "nil")
    return ⟨p,none,formation.evidence⟩
  guard p.ground.isSome
  return ⟨p,none,formation.evidence⟩

def overloaded (u : Frontend.Unit) (t : Tree) (args : List Operand)
    (hs : List Types.Prototype) : Option Direct := do
  let best ← Types.Family.select u t (← args.mapM supplies) hs
  return best.data.1

-- The value-level edge and the unevaluated call have the same winning
-- declaration, with its named results and optional callback interface.
theorem sameOverload {u t args hs c} (ok : overloaded u t args hs = some c) :
    ∃ ps x, args.mapM supplies = some ps ∧ Types.Family.select u t ps hs = some x ∧
      c = x.data.1 ∧ Types.applyAt u t (.family hs) ps = some (.applied c.head.outputs x.data.2) := by
  simp only [overloaded,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ps,actuals,x,selected,rfl⟩ := ok
  exact ⟨ps,x,actuals,selected,rfl,Types.familyAnswer selected⟩

-- Materialize only after routing. A group is a value, even though
-- (like an erased type) it did not have a term during inference.
def realize (s : Universe) (a : Catalog.Answers) (c : Direct) (args : List (Site × Actual)) :
    Option (List Operand) := do
  let mut values := []
  for (pos,x) in args do
    if let some provider := c.constantReads.lookup pos then
      -- An input slot is still a runtime read, even in a context
      -- that happens to know which procedure the slot will contain.
      match x.term with
      | some (.exact (.typed _ (.callback (some key)))) => guard (key == (provider,[]))
      | none => guard x.info.isCallback
      | _ => none
    else if !(c.written.any (·.1 == pos)) && x.term.isSome then
      -- Only a literal or a folded constant can disappear. A runtime
      -- read, call or directive cannot be dropped on type evidence.
      let some (.exact v) := x.term | none
      let spec ← c.selection
      guard (spec.values.any fun (_,saved) =>
        ScalarInput.bind (.native saved.ty) v == some saved)
    else if let .contextual fits := x.info then
      let [i] ← c.written.lookup pos | none
      let ty := (← c.head.inputs[i]?).param.type
      let .callable .. := ty | none
      guard (fits ty && x.term.isNone)
      values := (pos,{x with term := some (.exact (.typed ty (.callback none)))}) :: values
    else if x.term.isSome || x.info.isCallback then
      values := (pos,x) :: values
  let kept := values.reverse
  guard (kept.length == c.written.length)
  (kept.zip c.written).mapM fun ((p0,x),p1,slots) => do
    guard (p0 == p1)
    if !x.info.isCallback then return ← x.term
    let [i] := slots | none
    let p ← c.head.inputs[i]?
    let h ← x.info.atPort p.param.type
    let cb ← (← c.selection).fixed.lookup p.binder
    if let some (.input ..) := x.term then return ← x.term
    let head ← concrete s a h
    guard (cb.target == some head.key.1)
    return .exact (.typed p.param.type (.callback (some head.key)))

abbrev Receiver := Types.Scheme ⊕ List Types.Alternative
abbrev Actuals := List (Site × Actual)

def writtenAt (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (read : Tree → Types.Reading Types.Mention) (t : Tree) (xs : Parts (Option Operand)) :
    Option Actuals := do
  (← group t "args").mapM fun x => do
    let arg ← actual s a read x (← part xs x.span)
    return ((← Direct.argument u x arg.info.width).1,arg)

def selectActuals (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (t : Tree) (args : Actuals) (receiver : Receiver) : Option (Direct × List Operand) := do
  let inputs := args.map (·.2.info)
  let call ← match receiver with
    | .inl g => Types.execution s a u t g inputs
    | .inr hs => do
      let x ← Types.Family.pick u t inputs hs
      match ← Types.Family.provider hs x with
      | .inl _ => pure x.data.1
      | .inr g => Types.execution s a u t g inputs
  let terms ← realize s a call args
  guard (terms.map width == call.slots.map List.length)
  -- Erased type operands still have to form at the call site. Their
  -- obligations belong to this call, never to a cached instance key.
  let notes := args.flatMap fun arg => arg.2.notes
  return ({call with headerNotes := notes ++ call.headerNotes},terms)

def selected (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (read : Tree → Types.Reading Types.Mention) (t : Tree) (xs : Parts (Option Operand))
    (receiver : Receiver) : Option (Direct × List Operand) := do
  selectActuals s a u t (← writtenAt s a u read t xs) receiver

-- A contextual literal or procedure group gets its only type from
-- the destination. Never turn a computed target into a fixed provider.
def provider (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : Tree → Option Types.Part) (t : Tree) (expected : Option Ground) :
    Option Operand := do
  let node ← Types.ungroup t
  if let some (.inl "nil") := binding s a u node bs then
    let some ty@(.callable ..) := expected | none
    return .exact (.typed ty (.callback none))
  let info ← read node
  let ty ← expected <|> info.known
  let h ← info.atPort ty
  let body ← concrete s a h
  return .exact (.typed ty (.callback (some body.key)))

-- Reuse scalar placement for comparisons and runtime choices. A
-- missing operand may only be supplied by a typed callback value.
def callbackPair (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : Tree → Option Types.Part) (t : Tree) (xs : Parts (Option Operand)) :
    Option Operand := do
  let (left,right) ← match (header t).kind with
    | "Binary" => do
      guard (["==","!="].contains (header t).op)
      pure ("left","right")
    | "Ternary" => some ("x","y")
    | _ => none
  let l ← child t left
  let r ← child t right
  let prepare := fun node => (part xs (ThorFrontParse.Tree.span node)).join <|> provider s a u bs read node none
  let x := prepare l
  let y := prepare r
  let ty@(.callable ..) ← x.bind known <|> y.bind known | none
  let fill := fun node v => v <|> provider s a u bs read node (some ty)
  let terms := xs.map fun (node,v) =>
    (node,if node.span == l.span then fill l x else if node.span == r.span then fill r y else v)
  let (op,sites,args) ← scalarForm known scalar u t terms
  return .compute op sites args

def runtimeArgs (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : Tree → Option Types.Part) (t f : Tree) (xs : Parts (Option Operand))
    (head : Linking.Head Ground) (defaults : List (Site × Item)) :
    Option (Direct × List Operand) := do
  let written ← group t "args"
  let es ← written.mapM fun w => do
    let node ← if (header w).kind == "FieldValue" then child w "value" else some w
    return (node,← part xs w.span)
  let call ← Direct.route u t f (es.map fun e => (e.2.map width).getD 1) head defaults
  let ports ← call.inputs
  guard (ports.length == es.length)
  let args ← (es.zip ports).mapM fun ((node,term),pack) => do
    if let some value := term then return value
    let [(ty,.value)] := pack | none
    provider s a u bs read node (some ty)
  guard (args.any fun v => match v with
    | .exact (.typed _ (.callback none)) => true
    -- A fixed procedure with different immediate access modes uses
    -- the receiving interface. Its body still owes the #ro check.
    | .exact (.typed ty (.callback (some k))) =>
      (Types.signature s a k.1).any fun h =>
        Slot.shaped h.signature ty && !Types.passes h.signature ty
    | .exact _ => false
    | _ => match v.known with | some (.callable ..) => true | _ => false)
  return (call,args)

def chosen (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (vals : Site → Option Constant) (lookup : Types.Lookup)
    (t : Tree) (xs : Parts (Option Operand)) (place : Site → Option Ground := fun _ => none) :
    Option (Direct × List Operand) := do
  guard ((header t).kind == "Call")
  let f ← child t "callee"
  let read := Types.readScoped s a u bs lookup vals
  -- Only a runtime input can recover a fixed code target from its
  -- specialization. Keep the interface and its names from the slot.
  let dispatch := fun info => match info with
    | Types.Part.target h =>
      if bs.any (fun b => b.earlier.any (·.site == h.head.key.1)) then
        match lookup h.head.key.1 with
        | some (.target origin) =>
          if origin.head.signature.key == h.head.signature.key then Types.Part.target origin else info
        | _ => info
      else info
    | _ => info
  let formed := fun t =>
    let result := Types.formationAt s a u bs lookup vals t place
    {result with value := result.value.map dispatch}
  let callee := dispatch (← read f)
  match callee with
  | .generic g => selected s a u formed t xs (.inl g)
  | .mixed hs => selected s a u formed t xs (.inr hs)
  | .family hs =>
    -- A named procedure has a signature before we choose a receiver.
    -- Prefer the evaluated term when present. Do not pick a member of
    -- an argument group or infer a nil type from a guessed winner.
    let args ← (← group t "args").mapM fun w => do
      if let some v := (← part xs w.span) then return v
      let n ← if (header w).kind == "FieldValue" then child w "value" else some w
      provider s a u bs read n none
    return (← overloaded u t args hs,args)
  | .target h@(.mk h' defaults ..) =>
    let original ← concrete s a h
    if Types.receivesCallback original then
      -- No type variables. The same ordered ports still determine the
      -- callback targets, including their views for named arguments.
      let d ← declared s a original.key.1
      let (sig,_) ← d.routine
      guard (!Types.hasPoly sig && h'.inputs.map (·.name) == original.inputs.map (·.name))
      let r := Types.signatureReader s a d.unit (Types.definitions s a) (constants s a a) true
      let g ← Types.scheme r d.unit original.key.1 sig []
      if let some pair := selected s a u formed t xs (.inl g) then return pair
      -- A runtime callback cannot become a fixed specialization. A
      -- monomorphic receiver may instead consume it as a normal value.
      return ← runtimeArgs s a u bs read t f xs original defaults
    let args ← named t xs "args"
    -- A callback type can rename inputs. Place by its interface,
    -- dispatch by the defining procedure's original identity.
    let call ← Direct.route u t f (args.map width) h' defaults
    let indirect := match (← part xs f.span) with
      | some (.input _ (.callable ..)) => true
      | _ => false
    return ({call with head := original, indirect},args)
  | _ => none

-- A resolved call already established the signature used to route
-- its arguments. Its return interface does not depend on their runtime
-- values or on a second, type-only reading of their syntax.
def callbackView (s : Universe) (a : Catalog.Answers)
    (read : Tree → Option Types.Part) (node : Tree) (value : Operand) : Option Types.Prototype := do
  if let .call c _ := value then
    -- A monomorphic callback receiver can have a provider key too.
    -- Its result still has exactly the declared interface.
    if let some (.target (.mk h _ _ (some view))) := Types.definitions s a c.head.key.1 then
      guard (h.signature.key == c.head.signature.key && value.known == some view.head.signature.key)
      return view
  (← read node).selected

-- The target is evaluated only for a runtime call. The same signature
-- supplies names and omitted arguments to a query with no such read.
def dispatchAt (checked : Bool) (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (vals : Site → Option Constant) (lookup : Types.Lookup)
    (t : Tree) (xs : Parts (Option Operand)) : Option Operand := do
  guard ((header t).kind == "Call")
  let f ← child t "callee"
  let value ← role t xs "callee"
  let ty ← value.known
  let view ← callbackView s a (Types.readScoped s a u bs lookup vals) f value
  let h := view.head
  let defaults := match view with | .mk _ ds .. => ds
  guard (h.signature.key == ty && (Slot.arrow ty).isSome && (!checked || h.pureFn))
  let args ← named t xs "args"
  let c ← Direct.route u t f (args.map width) h defaults
  guard c.bundle.isNone
  return .dispatch checked {c with indirect := true} (Slot.candidates s a ty) value args

def resolveCall (checked : Bool) (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (vals : Site → Option Constant) (lookup : Types.Lookup)
    (t : Tree) (xs : Parts (Option Operand)) (place : Site → Option Ground := fun _ => none) :
    Option Operand := do
  if let some (c,args) := chosen s a u bs vals lookup t xs place then return .call c args
  dispatchAt checked s a u bs vals lookup t xs

theorem directOnly {checked s a u bs vals lookup t xs place c args}
    (ok : resolveCall checked s a u bs vals lookup t xs place = some (.call c args)) :
    chosen s a u bs vals lookup t xs place = some (c,args) := by
  unfold resolveCall at ok
  split at ok
  · cases ok
    assumption
  · simp [dispatchAt,bind,Option.bind_eq_some_iff] at ok


end Production.Standard.General.Source.Raw.Operand
