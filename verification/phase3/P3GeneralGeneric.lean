import P3GeneralHeaders
import P3GeneralCollection
import P3GeneralTyped

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

-- Type witnesses are tagged separately from a $value formal. Both
-- kinds of specialization keep the original declaration site. Never
-- use an order of inference or a type alias spelling as the identity.
abbrev Substitution := List (String × Abi)

-- Distinct tags for arbitrary-precision instances. A package record
-- or a user-defined type with the same final spelling is never a tag.
def bigWitness : String → Option Abi
  | "#big.Integer" => some (.big .integer)
  | "#big.Rational" => some (.big .rational)
  | _ => none

def baseVars (vs : Substitution) : Calls.Types :=
  vs.filterMap fun (name,t) => match t with
    | .base a => some (name,a)
    | _ => none

def typeWitness (c : SourceTypes) (name : String) : Option Abi :=
  bigWitness name <|> (if name == "#sdk.core:time/Duration" then some Abi.duration else none) <|> (do
    let some original := name.dropPrefix? "#package." | none
    let t ← c.scalars.lookup original.toString
    let k ← match t with
      | .named (.localName k) _ | .named (.enumeration k _) _ => some k
      | _ => none
    guard (k == original.toString)
    pure t) <|> (do
    let some tail := name.dropPrefix? "#scalar." | none
    let value ← typeName tail.toString
    match value with
    | .nativeWord _ | .floating _ | .base (.info .text) => return value
    | _ => none) <|> (c.canonical name).map Abi.base

def spelling (c : SourceTypes) (t : Abi) : Option String := do
  let key ← match t with
    | .named (.localName k) _ | .named (.enumeration k _) _ => pure ("#package." ++ k)
    | .named .duration _ => pure "#sdk.core:time/Duration"
    | .base (.info .text) => pure "#scalar.string"
    | .base ty => pure ty.name
    | .nativeWord w => pure ("#scalar." ++ (if w.signed then "i" else "u") ++ toString w.width)
    | .floating .half => pure "#scalar.f16"
    | .floating .single => pure "#scalar.f32"
    | .floating .double => pure "#scalar.f64"
    | .big .integer => pure "#big.Integer"
    | .big .rational => pure "#big.Rational"
    | _ => none
  guard (typeWitness c key == some t)
  return key

-- Canonicalize types in binder order. Value parameters follow in
-- their own declaration order. They never double as type witnesses.
def typeKey (h : Header) (vars : Substitution) (known : List (String × Value) := []) :
    Option Callee := do
  guard (!h.variables.isEmpty && known.map Prod.fst == h.staged)
  let pairs ← h.variables.mapM fun name => do
    let key ← spelling h.catalogue (← vars.lookup name)
    return ("$" ++ name,Value.mk key [] [])
  return (h.head.key.1,pairs ++ known)

def replaceBase (vars : Substitution) (t : Abi) : Option Abi := do
  -- A fn header has already turned each concrete []int input
  -- into a protected slice. It has no substitutable component.
  -- Keep that permission while specializing other parameters.
  if let .protectedSlice := t then return t
  if let .big _ := t then return t
  if t.reprOf.isSome then return t
  let .base ty := t | none
  if let .formal name := ty then return ← vars.lookup name
  let result ← Calls.replaceTy (baseVars vars) ty
  guard result.concrete
  return .base result

-- Specialize the body for the protected inputs used at a direct
-- call. Keys describe an ordered subset of the declaration's inferred
-- slice formals. They never contain addresses, values or source text
-- from the caller. The ordinary body is still checked independently.
def viewTags (h : Header) (locked : List String) : List (String × Value) :=
  h.head.inputs.filterMap fun f =>
    if f.param.type == .base .slice && f.param.permission == .inferred &&
        locked.contains f.name then some ("#ro." ++ f.name,⟨"[]int",[],[]⟩)
    else none

def Header.viewInstance (h : Header) (key : Callee) : Option Header := do
  guard (h.staged.isEmpty && h.variables.isEmpty && !h.head.pureFn &&
    h.head.key.1 == key.1 && h.head.key.2.isEmpty && !key.2.isEmpty)
  let tags := key.2.map Prod.fst
  let locked := h.head.inputs.filterMap fun f =>
    if tags.contains ("#ro." ++ f.name) then some f.name else none
  guard (key.2 == viewTags h locked)
  let args := h.head.inputs.map fun f =>
    if locked.contains f.name then {f with param := {f.param with type := .protectedSlice}}
    else f
  let results := if h.independent then h.head.outputs else viewResults args h.body h.head.outputs
  return {h with head := {h.head with key,inputs := args,outputs := results},staged := tags}

-- Decode the compile-time arguments from the same key used to
-- reconstruct the body, never by looking up a value in the caller.
def constantSlots (h : Header) (key : Callee) : Option Choice.Constants :=
  h.staged.mapM fun name => do
    let f ← h.head.inputs.find? (·.name == name)
    let .base t := f.param.type | none
    match ← Calls.decode t (← key.2.lookup name) with
    | .number n => return (name,.integer n.toInt)
    | .flag b => return (name,.flag b)
    | .record value => do
      guard (t == .info .text)
      return (name,.text ⟨← Calls.chunk (.record value),some "string"⟩)
    | _ => none

def Restriction.accepts (h : Header) (key : Callee) : Restriction → Option Bool
  | .types name neg domain => do
    let actual ← key.2.lookup ("$" ++ name)
    Collection.constraint neg (typeWitness h.catalogue actual.ty) (domain.map some)
  | .values name neg domain => do
    let env ← constantSlots h key
    let x ← env.lookup name
    let resolve := fun ts => do
      let v ← Choice.literalValue (env ++ h.globals) h.weight ts
      if let .integer n := v then guard (-(2^63) ≤ n ∧ n < 2^63)
      pure v
    return (← Choice.membership resolve x domain) != neg

def Header.allAllowed (h : Header) (key : Callee) : Bool :=
  h.constraints.all fun c => c.accepts h key == some true

-- Reconstruct the same concrete signature in the body, in the
-- referring scope and in the final graph. Reject missing, forged or
-- out-of-order bindings even if an unused parameter hides the error.
def Header.atKey (h : Header) (key : Callee) : Option Header := do
  guard (key.1 == h.head.key.1)
  guard (h.allAllowed key)
  if h.variables.isEmpty then
    if h.staged.isEmpty && !key.2.isEmpty then return ← h.viewInstance key
    guard (key.2.map Prod.fst == h.staged)
    return h
  let vars ← (h.variables.zip key.2).mapM fun (name,_,raw) => do
    return (name,← typeWitness h.catalogue raw.ty)
  guard (typeKey h vars (key.2.drop h.variables.length) == some key)
  let args ← h.head.inputs.mapM fun f => do
    let t ← replaceBase vars f.param.type
    let ty := if h.head.pureFn && t == .base .slice then Abi.protectedSlice else t
    return {f with param := {f.param with type := ty}}
  let results ← h.head.outputs.mapM fun f => do
    return {f with type := ← replaceBase vars f.type}
  let fills ← h.genericFills.mapM fun (name,raw) => do
    let param ← args.find? (·.name == name)
    let (_,expr) ← defaultTerm h.catalogue h.weight (some param.param.type) raw
    return (name,expr)
  return {h with
    head := {h.head with key, inputs := args, outputs := results}
    catalogue := {h.catalogue with names := baseVars vars ++ h.catalogue.names}
    variables := []
    typeLabels := []
    genericFills := []
    fills := fills ++ h.fills
    staged := key.2.map Prod.fst}

def Header.specialize (h : Header) (vars : Substitution) (known : List (String × Value) := []) :
    Option Header := do
  h.atKey (← typeKey h vars known)

-- A table entry stores the enclosing specialization, never a runtime
-- environment. Each descent adds one level to every inherited label.
-- Inner formals keep their original labels, followed by the enclosing
-- suffix. The declaration site still identifies the source occurrence.
def enclosing (key : Callee) : List (String × Value) :=
  key.2.map fun (k,v) => ("#up." ++ k,v)

def hereOnly (h : Header) : Header :=
  if h.head.key.2.isEmpty then h else
    {h with head := {h.head with key := (h.head.key.1,[])}}

def anchored (h : Header) (localKey : Callee) : Callee :=
  if h.head.key.2.isEmpty then localKey else (localKey.1,localKey.2 ++ h.head.key.2)

def localKey (h : Header) (key : Callee) : Option Callee := do
  guard (key.1 == h.head.key.1)
  if h.head.key.2.isEmpty then return key
  let here := (key.1,key.2.take (key.2.length - h.head.key.2.length))
  guard (anchored h here == key)
  return here

def resolveInstance (h : Header) (key : Callee) : Option Header := do
  if h.head.key.2.isEmpty then return ← h.atKey key
  let spec ← (hereOnly h).atKey (← localKey h key)
  return {spec with head := {spec.head with key}, staged := key.2.map Prod.fst}

-- Type witnesses are searched inside out. Each own type slot is
-- exactly $name, inherited slots end with .$name. Staged values,
-- access markers and substrings of another name cannot match.
def boundType (key : Callee) (name : String) : Option Value :=
  (key.2.find? fun (k,_) => k == "$" ++ name ||
    (k.startsWith "#up." && k.endsWith (".$" ++ name))).map Prod.snd

-- In separate instances of the same outer declaration, the same
-- nested source site can have different types and record layouts.
def Header.matchesContext (h : Header) (key : Callee) : Bool :=
  h.head.key.1 == key.1 &&
  h.head.key.2 == key.2.filter (fun row => row.1.startsWith "#up.")

def signatureAt (hs : Table) (key : Callee) : Option (Signature Abi) := do
  let (_,h) ← hs.find? (fun row => row.2.matchesContext key)
  return ((← resolveInstance h key).instantiated key).signature

-- An expected arrow can select a generic declaration as a value.
-- Resolve inputs before inspecting results. A matching
-- result alone cannot select a different specialization or purity.
def candidate (goal : Option Calls.Arrow) (h : Header) : Option Header := do
  guard (h.staged.isEmpty && h.typeLabels.isEmpty)
  if h.variables.isEmpty then return h
  else
    let a ← goal
    guard (a.inputs.length == h.head.inputs.length)
    let vars ← (h.head.inputs.zip a.inputs).foldlM (fun env (f,x) => do
      let .base t := f.param.type | none
      Calls.unify env (t,x.type)) []
    h.specialize (vars.map fun (k,t) => (k,Abi.base t))

def targetFor (goal : Option Calls.Arrow) (h : Header) : Option Callee := do
  let selected ← candidate goal h
  let a ← arrow selected.head.signature
  guard (goal.all (· == a))
  return selected.head.key

def enclosedTarget (goal : Option Calls.Arrow) (h : Header) : Option Callee :=
  (targetFor goal (hereOnly h)).map (anchored h)

-- Whatever order the caller supplied arguments in, an accepted type
-- instance has exactly the original declaration identity and the
-- canonical list of substitutions. This excludes extra key payloads.
theorem reconstructed {h : Header} {key g} (generic : h.variables ≠ [])
    (ok : h.atKey key = some g) :
    g.head.key = key ∧ g.head.key.1 = h.head.key.1 ∧
    ∃ env, typeKey h env (key.2.drop h.variables.length) = some key ∧
      g.catalogue.names = baseVars env ++ h.catalogue.names := by
  unfold Header.atKey at ok
  obtain ⟨_,site,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp only [generic,List.isEmpty_iff,↓reduceIte] at rest
  obtain ⟨vars,_,next⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,same,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp next
  cases result
  simp [guard,failure] at site same
  exact ⟨rfl,site,vars,same,rfl⟩

-- An expected signature constrains all argument and result ports and
-- the purity promise. Matching arity alone is insufficient.
theorem selectedSignature {a h key} (ok : targetFor (some a) h = some key) :
    ∃ g : Header, g.head.key = key ∧ arrow g.head.signature = some a ∧
      candidate (some a) h = some g := by
  unfold targetFor at ok
  obtain ⟨g,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sig,form,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,same,result⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  simp [guard,failure] at same
  exact ⟨g,rfl,by rw [same,form],hit⟩

end Production.Standard.General.Reference.Surface
