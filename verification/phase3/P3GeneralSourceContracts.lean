import P3GeneralSourceActions
import P3GeneralSourceContractPorts
import P3GeneralSourceContractScope

/- Use one set of keys for explicit clauses, inferred forwarders and
   calls. Every active body participates, including private helpers.
   Empty or unprojectable signatures never supply an assumed summary. -/
namespace Production.Standard.General.Source.Raw.Check.Ownership
open PartC (Callee Site)
open Sequence.Fold Reference.Surface.Ownership
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command}

def headerOf (h : Linking.Head Ground) (symbol : String) (extent : Site) :
    Option Calls.Header := do
  guard (!h.pureFn)
  let params ← h.inputs.mapM fun p => do
    guard (!p.param.variadic)
    return (p.name,Calls.Binding.mk (← Actions.flat p.param.type) p.binder true p.param.permission none false)
  let result ← match h.outputs with
    | [] => some none
    | [r] => do pure (some (← Actions.flat r.type))
    | _ => none
  let resultAt := (h.outputs.head?.bind (·.binder.map Prod.snd)).getD h.key.1
  return {symbol,decl := h.key.1,extent,params,result,pureFn := false,fmt := false,body := [],
          weight := extent.2.2 - extent.2.1 + 2,resultAt}

def context (names : Targets) (h : Linking.Head Ground) : Reference.Surface.Ownership.Context :=
  ⟨names,h.outputs.head?.bind (·.binder.map Prod.snd),h.key,[]⟩

-- Use the declared permission even if a procedure never writes. Only
-- a write borrow may narrow to read at a protected formal.
def effective (h : Calls.Header) (summary : Contracts.Summary) : Option Contracts.Summary := do
  let result := permissions h summary
  guard (result.demands.all fun req => h.params.any fun (_,arg) =>
    arg.atName == req.input.binder && (arg.permission != .readOnly || req.clause.kind == .read))
  return result

def definition (a : Catalog.Answers) (names : Targets) (m : Member s cmd)
    (r : Body.Routine s cmd) : Option (String × Contracts.Spec) := do
  let h := r.proc.head
  guard (h.key.1 == m.key)
  let key ← names.lookup h.key
  let d ← declared s a m.key
  let (_,body) ← d.routine
  let block := site d.unit body
  let header ← headerOf h key block
  let steps ← Actions.project (context names h) r.actions
  let locked := (Actions.locks r.actions).map fun p => (p,[p])
  let f : Calls.Function := ⟨header,steps,[],false,locked,[]⟩
  let some summary ← Written.resolveAt m h | return (key,⟨f,none,block,block⟩)
  let form ← Contracts.annotation (← m.tags.contract[1]?)
  return (key,⟨f,some (← effective header summary),block,form.site⟩)

-- Index the concrete instances by their full keys. A template lacking
-- any selected substitution is still owed a declaration check.
def instances (ms : Members s cmd) :=
  ms.flatMap fun m => (allRows [m]).map fun r => (m,r)

def namesOf (ms : Members s cmd) : Targets :=
  (instances ms).zipIdx.map fun ((_,r),i) => (r.key,toString i)

def finish (known : Contracts.Table) (row : String × Contracts.Spec) :
    Option (String × Contracts.Spec) := do
  if anchored row.2 then return row
  let some inferred := (← known.lookup row.1).contract | none
  return (row.1,{row.2 with contract := some inferred})

-- For an unannotated Thor leaf, test one input at a time, from the
-- least permission to an unconditional release. No answer at a partial
-- interface licenses a call. Resolve and recheck the whole signature.
def proposed (f : Contracts.Spec) (p : Contracts.Component) : Option Contracts.Clause :=
  [Contracts.Kind.read,.write,.consume].findSome? fun kind => do
    let clause : Contracts.Clause := ⟨kind,[p.name],none,p.binder⟩
    let single : Contracts.Summary := ⟨[⟨p,clause,none⟩],[]⟩
    let .ok () := Contracts.verify [] {f with contract := some single} | none
    return clause

def independentLeaf (f : Contracts.Spec) : Option Contracts.Spec := do
  guard (!anchored f && !f.func.head.pureFn && ThorFrontParse.thorMode f.func.head.decl.1 false)
  let shape := Contracts.interface f.func.head none
  guard (!shape.inputs.isEmpty && shape.outputs.isEmpty)
  let terms ← shape.inputs.mapM (proposed f)
  let summary ← effective f.func.head (← Contracts.resolve shape terms)
  let result := {f with contract := some summary}
  let .ok () := Contracts.verify [] result | none
  return result

def suggest (row : String × Contracts.Spec) :=
  (row.1,(independentLeaf row.2).getD row.2)

theorem independent {f candidate} (ok : independentLeaf f = some candidate) :
    f.contract = none ∧ candidate.func = f.func ∧
    Contracts.verify [] candidate = .ok () := by
  unfold independentLeaf at ok
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,enable,_,_,_,_,_,_,_,_,done⟩ := ok
  split at done
  · rename_i verified
    cases done
    refine ⟨?_,rfl,verified⟩
    cases hc : f.contract with
    | none => rfl
    | some _ => simp [guard,anchored,hc] at enable
  · contradiction

def table (a : Catalog.Answers) (ms : Members s cmd) : Option Contracts.Table := do
  guard (ms.all fun m => m.tags.contract.isEmpty || !(allRows [m]).isEmpty)
  let names := namesOf ms
  guard ((names.map Prod.fst).Nodup && (names.map Prod.snd).Nodup)
  let initial ← (instances ms).mapM (fun (m,r) => definition a names m r)
  let (anchors,rest) := (initial.map suggest).partition (anchored ·.2)
  let known ← Contracts.complete anchors rest rest.length
  initial.mapM (finish known)

def inspect (env : Contracts.Table) (row : String × Contracts.Spec) : Preflight :=
  match Contracts.verify env row.2 with
  | .ok () => .ready
  | .error (some cause) => .invalid cause []
  | .error none => .incomplete

def required (ms : Members s cmd) := ms.any fun m => !m.tags.contract.isEmpty

def check (a : Catalog.Answers) (ms : Members s cmd) : Preflight :=
  if required ms then
    if !supported ms then .incomplete else
    match table a ms with
    | none => .incomplete
    | some env => Static.combine (inspect env) env
  else .ready

theorem supportedAt {a ms} (need : required (s := s) (cmd := cmd) ms)
    (ok : check a ms = .ready) : supported ms := by
  cases h : supported ms
  · simp [check,need,h] at ok
  · rfl

theorem verified {a ms} (need : required (s := s) (cmd := cmd) ms)
    (ok : check a ms = .ready) :
    ∃ env, table a ms = some env ∧ ∀ row ∈ env, Contracts.verify env row.2 = .ok () := by
  have supported := supportedAt need ok
  simp [check,need,supported] at ok
  split at ok
  · contradiction
  · rename_i env found
    refine ⟨env,found,?_⟩
    intro row mem
    have yes := Static.all.mp ok row mem
    unfold inspect at yes
    split at yes <;> first | assumption | contradiction

end Production.Standard.General.Source.Raw.Check.Ownership
