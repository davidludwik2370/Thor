import ThorFrontArguments
import ThorFrontRead

namespace ThorFrontCatalog
open ThorInput (Token)
open ThorFrontInfer
structure Output where
  label : Option Token
  ty : Ty
  deriving DecidableEq, Repr

end ThorFrontCatalog

namespace ThorFrontCallable
open ThorFrontCatalog
open ThorFrontFiles ThorFrontInfer ThorFrontDispatch ThorFrontRead
open ThorInput (Token Tokens identifier)

-- The signature site is stable even when a local is assigned another
-- compatible value. Result names describe projection, not type identity.
-- A path [i,j] names the j-th callback input of callback input i.
-- Keep slot types structured so generic substitution reaches every depth.
structure Layer where
  path : List Nat
  pureFn : Bool
  inputs : List Ty
  results : List Ty
  deriving Repr, DecidableEq

structure Handler where
  site : Location
  pureFn : Bool
  inputs : List Ty
  outputs : List Output
  nested : List Layer := []
  deriving Repr, DecidableEq

def Handler.input (h : Handler) := h.inputs.headD (.atom "void" false)
def Handler.output (h : Handler) := (h.outputs.map Output.ty).headD (.atom "void" false)
def inferred (h : Handler) := if h.outputs.isEmpty then "?" else render h.output

-- Candidate filtering only. Encoding rendered type variables in a string
-- would freeze T and U before substitution. The first operand remains
-- visible to ordinary inference. A successful call or write must also
-- compare every specialized slot with sameInterface. Ties stay unresolved.
def shape (h : Handler) : Ty :=
  let kind := if h.pureFn then "fn:" else "proc:"
  .wrap (kind ++ toString h.inputs.length ++ "->" ++ toString h.outputs.length) h.input

def layout (h : Handler) : List Layer :=
  ⟨[],h.pureFn,h.inputs,h.outputs.map Output.ty⟩ :: h.nested

def packed (args : List (Option Handler)) : List Layer :=
  args.zipIdx.flatMap fun (opt,i) =>
    match opt with
    | none => []
    | some child => (layout child).map fun l => {l with path := i::l.path}

def acceptsChildren (h : Handler) (args : List (Option Handler)) : Bool :=
  decide (h.nested = packed args)

theorem child {h args} (ok : acceptsChildren h args) {i v}
    (atArg : args[i]? = some (some v)) {l} (mem : l ∈ layout v) :
    {l with path := i::l.path} ∈ h.nested := by
  rw [show h.nested = packed args from of_decide_eq_true ok]
  apply List.mem_flatMap.mpr
  refine ⟨(some v,i),?_,List.mem_map.mpr ⟨l,mem,rfl⟩⟩
  exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,atArg]⟩

def sameInterface (a b : Handler) : Bool :=
  decide (a.pureFn = b.pureFn ∧ a.inputs = b.inputs ∧
    a.outputs.map Output.ty = b.outputs.map Output.ty ∧ a.nested = b.nested)

theorem replacement {a b : Handler} (ok : sameInterface a b = true) :
    a.pureFn = b.pureFn ∧ a.inputs = b.inputs ∧
    a.outputs.map Output.ty = b.outputs.map Output.ty ∧ a.nested = b.nested := of_decide_eq_true ok

def layer (env : Bindings) (l : Layer) : Option Layer := do
  return {l with inputs := ← l.inputs.mapM (substitute env),
                 results := ← l.results.mapM (substitute env)}

def specialize (env : Bindings) (h : Handler) : Option Handler := do
  let a ← h.inputs.mapM (substitute env)
  let b ← h.outputs.mapM fun o => do return {o with ty := ← substitute env o.ty}
  let ls ← h.nested.mapM (layer env)
  return {h with inputs := a, outputs := b, nested := ls}

theorem preserves {env h v} (ok : specialize env h = some v) :
    v.site = h.site ∧ v.pureFn = h.pureFn ∧ h.inputs.mapM (substitute env) = some v.inputs ∧
    h.outputs.mapM (fun o => do return {o with ty := ← substitute env o.ty}) = some v.outputs ∧
    h.nested.mapM (layer env) = some v.nested := by
  simp [specialize,Option.bind_eq_some_iff] at ok
  obtain ⟨_,a,_,b,_,ls,rfl⟩ := ok
  exact ⟨rfl,rfl,a,b,ls⟩

def matchesArgs : List Ty → List Actual → Bool
  | [],[] => true
  | t::ts,a::more => a.label.isNone && !a.spread && (concrete t a.ty).isSome && matchesArgs ts more
  | _,_ => false

theorem operands {ts args} (ok : matchesArgs ts args = true) :
    ts.length = args.length ∧ ∀ (i : Nat) (t : Ty) (a : Actual),
      ts[i]? = some t → args[i]? = some a →
      a.label = none ∧ a.spread = false ∧ (concrete t a.ty).isSome := by
  induction ts generalizing args with
  | nil => cases args <;> simp_all [matchesArgs]
  | cons t ts ih =>
    cases args with
    | nil => contradiction
    | cons a rest =>
      simp [matchesArgs] at ok
      obtain ⟨len,each⟩ := ih ok.2
      refine ⟨by simp [len],?_⟩
      rintro (_|i) x y h j
      · simp at h j; subst x y; exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩
      · exact each i x y h j

-- A variadic signature has a final ".." slot. A spread supplies
-- a whole slice, never an additional element of a nonempty pack.
def packType (h : Handler) : Option Ty :=
  match h.inputs.getLast? with
  | some (.wrap ".." t) => some t
  | _ => none

def packOK (t : Ty) (args : List Actual) : Bool :=
  args.all fun a => a.label.isNone &&
    if a.spread then args.length == 1 && (concrete (.wrap "[]" t) a.ty).isSome
    else (concrete t a.ty).isSome

def applicable (h : Handler) (args : List Actual) : Bool :=
  match packType h with
  | none => matchesArgs h.inputs args
  | some t =>
    let fixed := h.inputs.dropLast
    matchesArgs fixed (args.take fixed.length) && packOK t (args.drop fixed.length)

def positions (h : Handler) (args : List Actual) :=
  let each := fun (xs : List Actual) => xs.map fun a => [a.site]
  if (packType h).isSome then
    let n := h.inputs.dropLast.length
    each (args.take n) ++ [(args.drop n).map Actual.site]
  else each args

theorem allPositions (h args) : (positions h args).flatten = args.map Actual.site := by
  have each (xs : List Actual) : (xs.map fun a => [a.site]).flatten = xs.map Actual.site := by
    induction xs <;> simp_all
  unfold positions
  split
  · simp only [List.flatten_append,each,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [← List.map_append,List.take_append_drop]
  · exact each _

theorem spreadOnly {t xs a} (ok : packOK t xs) (hit : a ∈ xs) (spread : a.spread) :
    xs.length = 1 ∧ (concrete (.wrap "[]" t) a.ty).isSome := by
  have m := List.all_eq_true.mp ok a hit
  simp [spread] at m
  exact m.2

def invoke (h : Handler) (env : List (String × String)) (atUse symbol : Location)
    (args : List Actual) : Option Observation := do
  guard (applicable h args)
  return ⟨atUse,some symbol,[⟨h.site,env,positions h args⟩],inferred h⟩

theorem invocation {h env pos sym args o} (ok : invoke h env pos sym args = some o) :
    o.callSite = pos ∧ o.symbol = some sym ∧
    o.plans = [⟨h.site,env,positions h args⟩] ∧ applicable h args = true ∧
    o.inferred = inferred h := by
  simp [invoke,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨good,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,good,rfl⟩

structure Lift where
  handler : Handler
  params : List Token
  keyword : Token
  body : Tokens

-- Keep the nested closing brace for the ordinary statement reader.
def block : Nat → Tokens → Option (Tokens × Tokens)
  | _,[] => none
  | depth,t::ts => do
    if tok t "}" && depth == 0 then return ([t],ts)
    let k := if tok t "{" then depth+1 else if tok t "}" then depth-1 else depth
    let (part,tail) ← block k ts
    return (t::part,tail)

def frame (bindings : Params) : ThorFrontScope.Scope := ⟨[],bindings⟩

theorem isolated {bindings name t}
    (hit : ThorFrontScope.resolve (frame bindings) name = some t) :
    (name,t) ∈ bindings := by
  simp [frame,ThorFrontScope.resolve,ThorFrontScope.visible] at hit
  induction bindings with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨n,v⟩ := pair
    by_cases eq : name = n
    · subst n; simp [List.lookup] at hit; simp [hit]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at hit
      exact List.mem_cons_of_mem _ (ih hit)

structure Query where
  name : String
  callback : String
  args : List String
  result : Ty

def derived (q : Query) (bs : Bindings) : Option Bindings := do
  let t ← substitute bs q.result
  return [(q.name,t)]

theorem dependent {q bs extra} (ok : derived q bs = some extra) :
    ∃ t, substitute bs q.result = some t ∧ extra = [(q.name,t)] := by
  simp [derived,Option.bind_eq_some_iff] at ok
  obtain ⟨t,h,rfl⟩ := ok
  exact ⟨t,h,rfl⟩

end ThorFrontCallable
