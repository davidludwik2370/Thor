import P3GeneralSourceFeatures
import P3GeneralUsing

namespace Production.Standard.General.Source.Raw.Types
open ThorFrontParse (Tree txt)
open PartC (Site)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

-- Signature equality erases binder names. Queries need the declaration
-- metadata even through callback parameters, aliases and returned
-- callbacks. Keep it separately, at exactly those ports.
inductive Prototype where
  | mk (head : Linking.Head Ground) (defaults : List (Site × Item))
      (parameters : List (Site × Prototype)) (result : Option Prototype)

def Prototype.head : Prototype → Linking.Head Ground
  | .mk h .. => h

def Prototype.bindAt : Prototype → Site → Prototype
  | .mk h ds ps r,k => .mk {h with key := (k,[])} ds ps r

-- A grouped field introduces one port per name. A placeholder that
-- represents an unnamed argument still occupies a position. An unnamed
-- result consumes a position without introducing a result variable.
structure Field where
  name : String
  pos : Site
  type : Ground
  access : Calls.Permission
  fill : Option Item
  -- The immediate callback or the element of a callback table. The
  -- declared type decides which operation can consume this interface.
  callable : Option Prototype
  variadic : Bool

def Field.callback (p : Field) : Option Prototype :=
  match p.type with
  | .callable .. => p.callable
  | _ => none

def tableElement : Ground → Option Ground
  | .fixed _ t | .slice t | .dynamic t => some t
  | _ => none

def Field.input (x : Field) : Linking.Formal Ground :=
  ⟨x.name,x.pos,⟨x.type,x.access,none,x.variadic⟩⟩

def Field.output (x : Field) : Result Ground :=
  ⟨x.type,if x.name == "_" then none else some (x.name,x.pos)⟩

-- Evidence at each original argument position. Type arguments never
-- satisfy value parameters, including a value whose type is typeid.
-- Preserve the interface of a supplied callback without evaluating it.
inductive Supplied where
  | type (ty : Ground) (signature : Option Prototype)
  | value (ty : Ground) (signature : Option Prototype)
  | constant (x : Constant)
  | contextual (check : Ground → Bool)
  | elements (first : Option Ground) (check : Ground → Bool)
  | predicate

-- Keep the actual type choices and their defining positions separate
-- from a runtime key. Two instances of one declaration can disagree
-- even if all their type-only arguments have disappeared.
structure Instance where
  declaration : Site
  choices : List (Names.Entry × Ground)
  erased : List Nat
  constants : List (Nat × Field)
  values : List (Nat × Site × PartC.Value)
  inputs : List Field
  outputs : List Field
  result : Option Prototype
  notes : List Mention

-- A checked false constraint rules out this member. A missing
-- derivation of its header or constraint does not.
structure Trial where
  enabled : Bool
  instanceOf : Instance
  signature : Prototype

def Trial.accept (x : Trial) := if x.enabled then some x.instanceOf else none

structure Scheme where
  key : Site
  names : List String
  rest : Option Nat
  required : List Nat
  -- Missing evidence, a proved mismatch, or a completed header.
  prepare : List (Nat × Supplied) → Option (Option Trial)
  -- Only constrained type variables at a parameter root get the native preference.
  specialized : Bool
  -- Written positions whose eligibility can depend on a staged value.
  valuePorts : List Nat

def Scheme.instantiate (g : Scheme) (slots : List (Nat × Supplied)) :=
  (g.prepare slots).join.bind Trial.accept

abbrev Alternative := Prototype ⊕ Scheme

def memberSite : Alternative → Site
  | .inl h => h.head.key.1
  | .inr g => g.key

-- A field keeps its declaration identity even when promoted. Only
-- direct fields participate in positional construction and unpacking.
structure Column where
  name : String
  pos : Site
  type : Ground
  exposed : List Names.Using.Member
  carrier : Option Calls.Ty
  containsPointer : Bool

structure Row where
  columns : List Column
  layout : Option Calls.Shape

-- Delay recursive layout until it is needed. A known field error
-- survives the same query that ordinary selection and publication use.
abbrev Definition := Unit → Option (Except Site Row)

def admitted (d : Definition) := (d ()).bind Except.toOption

-- A field may expose several names. For example x and r are two
-- spellings of coordinate zero. The spelling is part of lookup, while
-- the resulting path identifies storage without relying on spelling.
structure Opening where
  receiver : PartC.Callee
  base : Ground
  route : Names.Using.Path
  type : Ground

-- A procedure type can occur inside a parameter, result, aggregate
-- or another procedure type. Only the declaration retains port names.
inductive Part where
  | type (ty : Ground)
  | fields (xs : List Field)
  | generic (scheme : Scheme)
  | record (key : PartC.Callee) (layout : Definition)
  | promoted (select : String → Option Opening)
  | contextual (check : Ground → Bool)
  | expanded (xs : List Ground)
  | typeList (items : List Ground)
  | numbers (items : List Int)
  | procedure (signature : Prototype)
  -- Signature keys forget names. Keep the declared element interface
  -- when the receiver is a table of callbacks, without selecting a
  -- concrete provider or reading the table.
  | tableType (ty : Ground) (element : Prototype)
  | tableValue (ty : Ground) (element : Prototype)
  -- The type fold descends through a result query's operand. A
  -- procedure type, a procedure value and a call with one result
  -- remain distinct even when the same Ground occurs in all three.
  | target (signature : Prototype)
  | query
  | exact (x : Constant)
  | value (ty : Ground)
  | applied (outputs : List (Result Ground)) (callback : Option Prototype)
  | family (members : List Prototype)
  | mixed (members : List Alternative)
  | predicate

def Part.ground : Part → Option Ground
  | .type t | .tableType t _ => some t
  | .record k _ => some (.declared k)
  | .procedure (.mk h [] ..) => some h.signature.key
  | _ => none

def Part.alias : Part → Bool
  | .query | .target .. | .generic .. | .family .. | .mixed .. => true
  | x => x.ground.isSome

def Part.ports : Part → Option (List Field)
  | .fields xs => some xs
  | _ => none

abbrev Children := Parts (Option Part)
def arg (t : Tree) (xs : Children) (name : String) :=
  (role t xs name).bind Part.ground

-- Directives preceding a field are outside the Field span. Read the
-- tokens between the delimiter and the field. Never infer a writable
-- or read-only mode by looking at the spelling of another parameter.
def modifier (u : Frontend.Unit) (t : Tree) : Option Calls.Permission := do
  let before := (u.pieces.takeWhile (·.pos < t.span.1)).reverse
  match before with
  | gt :: minus :: _ => if txt gt == ">" && txt minus == "-" then return .inferred
  | _ => pure ()
  match before with
  | delim :: _ =>
    if ["(",",",";","->"].contains (txt delim) then return .inferred
    let tag :: hash :: start :: _ := before | none
    guard (["(",",",";"].contains (txt start) && txt hash == "#" &&
      hash.pos + 1 == tag.pos)
    match txt tag with
    | "ro" => return .readOnly
    | "mut" => return .writable
    | _ => none
  | _ => none

-- Read the shared type and the individual names before deciding
-- whether the declared access modes fit. A missing type or modifier
-- remains unknown. Only a resolved mismatch supplies a refusal.
def parametersAt (read : Tree → Option Constant) (u : Frontend.Unit) (t : Tree) (xs : Children) :
    Option (List Field) := do
  let ms ← group t "names"
  let rest := (child t "type").any (fun v => (header v).kind == "Ellipsis")
  if rest then
    guard (ms.length ≤ 1 && !(details t).promoted && ((header t).wire.roles.lookup "default").isNone)
  if (details t).promoted then
    guard (ms.length == 1 && ((header t).wire.roles.lookup "default").isNone)
  let (ty,fill) ← if ((header t).wire.roles.lookup "default").isSome then do
      guard (ms.length == 1)
      let x ← read (← child t "default")
      let ty ← if ((header t).wire.roles.lookup "type").isSome then
          arg t xs "type"
        else some x.defaultType
      pure (ty,some (← x.asType ty))
    else pure (← arg t xs "type",none)
  let cb := (role t xs "type").bind fun
    | .procedure h | .tableType _ h => some h
    | _ => none
  if ms.isEmpty then
    guard ((← modifier u t) == .inferred)
    return [⟨"_",site u t,ty,.inferred,none,cb,rest⟩]
  -- The type is shared by the group. A slice directive belongs only
  -- to the following name, including names after the first comma.
  ms.mapM fun n => do
    guard ((header n).kind == "Ident")
    let mode ← if (details t).promoted then do
        let usingTk :: sep :: _ := (u.pieces.takeWhile (·.pos < n.span.1)).reverse | none
        guard (txt usingTk == "using" && ["(",",",";"].contains (txt sep))
        pure Calls.Permission.inferred
      else modifier u n
    return ⟨(header n).name,site u n,ty,mode,fill,cb,rest⟩

def badAccess (f : Field) : Bool :=
  f.access != .inferred && match f.type with | .slice _ => false | _ => true

def field (read : Tree → Option Constant) (u : Frontend.Unit) (t : Tree) (xs : Children) :
    Option Part := do
  let fs ← parametersAt read u t xs
  guard (fs.find? badAccess).isNone
  return .fields fs

theorem refusedAccess {read u t xs fs f}
    (resolved : parametersAt read u t xs = some fs) (bad : fs.find? badAccess = some f) :
    f ∈ fs ∧ badAccess f = true ∧ field read u t xs = none := by
  refine ⟨List.mem_of_find?_eq_some bad,List.find?_some bad,?_⟩
  unfold field
  rw [resolved]
  change (do
    guard (fs.find? badAccess).isNone
    pure (Part.fields fs)) = none
  rw [bad]
  rfl

-- Only top-level procedure-value ports are classified here. A pure
-- receiver cannot recover purity from the argument's provider.
def callbackEligible : Ground → Bool
  | .callable pureFn .. => pureFn
  | _ => true

def prototype (u : Frontend.Unit) (t : Tree) (ps rs : List Field) : Option Prototype := do
  guard ((Features.occurrence t).isNone || Features.enabled u)
  let pureFn ← pureKind u t
  guard ((!pureFn || (ps ++ rs).all (callbackEligible ·.type)) &&
    rs.all fun r => r.access == .inferred && r.fill.isNone && !r.variadic)
  let tail := ps.dropWhile (!·.variadic)
  guard (tail.drop 1 |>.all fun p => !p.variadic && p.fill.isSome)
  guard (((ps ++ rs).map Field.name).filter (· != "_")).Nodup
  let defaults := ps.filterMap fun p => p.fill.map (p.pos,·)
  let h := Linking.Head.mk (site u t,[]) pureFn (convention t) (ps.map Field.input) (rs.map Field.output)
  let params := ps.filterMap fun p => p.callback.map (p.pos,·)
  let output := match rs with | [r] => r.callback | _ => none
  return .mk h defaults params output

def procedure (u : Frontend.Unit) (t : Tree) (xs : Children) : Option Part := do
  let ps ← (← role t xs "params").ports
  let rs ← if ((header t).wire.roles.lookup "results").isSome then do
      (← role t xs "results").ports
    else some []
  return .procedure (← prototype u t ps rs)

theorem order (ps rs : List Field) (k pureFn conv) :
    let h : Linking.Head Ground := ⟨k,pureFn,conv,ps.map Field.input,rs.map Field.output⟩
    (h.signature.arguments.map Parameter.type = ps.map Field.type) ∧
    (h.signature.arguments.map Parameter.permission = ps.map Field.access) ∧
    h.signature.results = rs.map Field.type := by
  simp [Linking.Head.signature,Function.comp_def,Field.input,Field.output]

end Production.Standard.General.Source.Raw.Types
