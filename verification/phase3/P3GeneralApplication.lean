import P3GeneralNames

namespace Production.Standard.General.Application
open PartC Control Linking
set_option autoImplicit false
variable {α β : Type} {p : Project α}

-- The key for a type query is the independently selected declaration,
-- never a matching spelling. Typecheck first. No argument term or
-- execution environment is an input to this computation.
def fields (results : List (Result β)) : List (String × β) :=
  results.zipIdx.map fun (r,i) =>
    ((r.binder.map Prod.fst).getD ("v" ++ toString i),r.type)

def query (outputs : List (Result Ground)) : Option Ground :=
  match outputs with
  | [] => none
  | [r] => some r.type
  | _ => some (.aggregate "struct" (fields outputs))

theorem positions (results : List (Result β)) :
    (fields results).map Prod.snd = results.map Result.type := by
  unfold fields
  rw [List.map_map]
  change results.zipIdx.map (Result.type ∘ Prod.fst) = _
  rw [← List.map_map,List.zipIdx_map_fst]

def checkedQuery (ty : Signature Ground) (args : List Ground) (outputs : List (Result Ground)) :
    Ground → Prop :=
  fun t => ty.arguments.map Parameter.type = args ∧ ty.results = outputs.map Result.type ∧
    query outputs = some t

theorem noValue (ty args t) : ¬checkedQuery ty args [] t := by simp [checkedQuery,query]

-- Type defaults refer only to the established prefix of the declaration.
-- Dependency indices are formal positions. Inputs to inference include
-- only compile-time substitutions and resolved signatures, never values
-- read from executable argument terms.
inductive Default where
  | literal (ty : Ground)
  | parameter (index : Nat)
  -- Actual types in formal order, after expansion and conversions.
  | resultOf (index : Nat) (args : List Ground)
  | arrayOf (size : Nat) (item : Default)
  | sliceOf (item : Default)
  | mapOf (key item : Default)

-- A callable supplies one resolved signature. Obtain both its type
-- and the query results from that same head. A plain value cannot
-- carry an arbitrary result witness.
inductive Binding where
  | plain (type : Ground)
  | procedure (decl : Head Ground)

def Binding.type : Binding → Ground
  | .plain t => t
  | .procedure head => head.signature.key

-- A query sees the same interface for both argument checking and
-- result labels. Comparing canonical types is a mathematical test.
noncomputable def Binding.probe (args : List Ground) : Binding → Option Ground
  | .plain _ => none
  | .procedure head => by
    letI : DecidableEq Ground := Classical.typeDecidableEq _
    exact if head.signature.arguments.map Parameter.type = args then query head.outputs else none

theorem probeIff (decl : Head Ground) (args : List Ground) (t : Ground) :
    Binding.probe args (.procedure decl) = some t ↔
      checkedQuery decl.signature args decl.outputs t := by
  simp only [Binding.probe,checkedQuery]
  split <;> simp_all [Head.signature]

noncomputable def infer (prior : List Binding) : Default → Option Ground
  | .literal t => some t
  | .parameter i => prior[i]?.map Binding.type
  | .resultOf i args => prior[i]?.bind (Binding.probe args)
  | .arrayOf n d => (infer prior d).map (.fixed n)
  | .sliceOf d => (infer prior d).map Ground.slice
  | .mapOf k v => do return .map (← infer prior k) (← infer prior v)

noncomputable def supply (prior : List Binding) (explicit : Option Ground) (d : Default) :=
  explicit.orElse fun _ => infer prior d

noncomputable def complete : List Binding → List (Option Ground × Default) → Option (List Binding)
  | prior,[] => some prior
  | prior,(explicit,d)::tail => do
    let chosen ← supply prior explicit d
    complete (prior ++ [.plain chosen]) tail

theorem fromCall {prior : List Binding} {i : Nat} {decl : Head Ground}
    (found : prior[i]? = some (.procedure decl)) {args t}
    (checked : checkedQuery decl.signature args decl.outputs t) :
    supply prior none (.resultOf i args) = some t := by
  simpa [supply,infer,found] using (probeIff _ _ _).mpr checked

theorem overrideType (prior t d) : supply prior (some t) d = some t := rfl

theorem noForward {prior : List Binding} {i} (args) (absent : prior.length ≤ i) :
    supply prior none (.parameter i) = none ∧ supply prior none (.resultOf i args) = none := by
  simp [supply,infer,List.getElem?_eq_none absent]

-- A helper's generic dependencies must be inferable from its own
-- inputs. Nonlocal references are resolved at the defining site.
-- An explicit nil value is an actual argument, not omission.
structure Inline where
  declaration : Site
  dependencies : List Site
  inputBinders : List Site
  capturesRuntime : List Site

def Inline.allowed (h : Inline) :=
  h.capturesRuntime.isEmpty && h.dependencies.all (h.inputBinders.contains ·)

def callback (actual : Option α) (direct : Bool) (helper : Inline)
    (instanceAt : Site → Option α) : Option α :=
  actual.orElse fun _ =>
    if direct && helper.allowed then instanceAt helper.declaration else none

theorem override (value : α) (direct h derive) :
    callback (some value) direct h derive = some value := rfl

theorem omission {direct h derive} {v : α}
    (made : callback none direct h derive = some v) :
    direct ∧ h.allowed ∧ derive h.declaration = some v := by
  simp [callback] at made
  exact ⟨made.1.1,made.1.2,made.2⟩

-- Native canonical source spelling is attached to written operands
-- before helper synthesis. The index is the formal, not the argument's
-- evaluation position. Caller defaults are not written operands.
structure Origin where
  site : Site
  canonical : String
  written : List (Nat × String)

inductive Metadata where
  | location (site : Site)
  | expression (canonical : String)
  deriving DecidableEq

def capture (atCall : Origin) (ordinary : Nat) : Calls.Capture → Option Metadata
  | .location => some (.location atCall.site)
  | .call => some (.expression atCall.canonical)
  | .argument i =>
    if i < ordinary then some (.expression ((atCall.written.lookup i).getD "")) else none

def allowed (ordinary : Nat) (native foreignOrEntry : Bool)
    (targets : List (String × Calls.Capture)) (supplied : List Nat) :=
  targets.isEmpty || (native && !foreignOrEntry &&
    decide (targets.map Prod.fst).Nodup && supplied.all (· < ordinary) &&
    targets.all fun (name,what) => name != "_" && match what with
      | .argument i => decide (i < ordinary)
      | _ => true)

-- Each entry consumes one written expression. It can distribute several
-- results over distinct formal positions. A type or compile-time value
-- actual has no runtime entry. Reorder values only after evaluation.
def place : List (List Nat) → List (List α) → Option (List (Nat × α))
  | [],[] => some []
  | ns::rest,xs::tail => do
    guard (ns.length = xs.length)
    return ns.zip xs ++ (← place rest tail)
  | _,_ => none

def reorder (positions : List (List Nat)) (got : List (List α))
    (arity : Nat) (extra : List (Nat × α)) : Option (List α) := do
  let all := (← place positions got) ++ extra
  guard (all.length = arity ∧ (all.map Prod.fst).Nodup)
  (List.range arity).mapM fun i => all.lookup i

def applyTo (args : List (List Nat × Term α)) (arity : Nat) (extra : List (Nat × α))
    (resume : List α → Term α) : Term α :=
  collect (args.map Prod.snd) fun result =>
    match reorder (args.map Prod.fst) result arity extra with
    | some vs => resume vs
    | none => Resolved.malformed "invalid argument placement"

theorem writtenOrder {args : List (List Nat × Term α)} {h n xs parts k j size extra vs ys r t l}
    {resume : List α → Term α}
    (first : Arguments p (args.map Prod.snd) h n xs parts k j)
    (ok : reorder (args.map Prod.fst) parts size extra = some vs)
    (call : Runs p (resume vs) k j ys r t l) :
    Runs p (applyTo args size extra resume) h n (xs ++ ys) r t l := by
  unfold applyTo
  apply first.thenRun
  simpa [ok] using call

end Production.Standard.General.Application

