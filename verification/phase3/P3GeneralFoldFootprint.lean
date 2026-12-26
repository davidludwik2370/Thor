import P3GeneralFoldOrigin
import P3GeneralAllocation
import P3GeneralEntry

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- Work on the resolved body after static choices, before specializing
-- to the current runtime argument values. These are source effects.
-- A slot backing a local is not a request to the user's allocator.
inductive Dependency where
  | uses (kind : Staging.Effect)
  | invokes (target : Callee)
  | through (site : Site)
  deriving DecidableEq

-- Primitive operations inherited from the host are identified at
-- resolution. Verified helpers have bodies and use ordinary call edges.
inductive Primitive where
  | core (op : Resolved.Core.Operation)
  | mutableGlobal
  | randomness
  | uncheckedForeign

def coreUse (op : Resolved.Core.Operation) : List Dependency :=
  match op with
  | .runtimeBarrier => [.uses .barrier]
  | .println | .printText | .present .. => [.uses .io]
  | .release | .disposeField .. => [.uses .allocation]
  | .scopedOwner => []
  | _ => match Resolved.Core.Allocation.classify op with
    | .allocate | .mayAllocate => [.uses .allocation]
    | .nonAllocating | .reporting => []
    -- An unresolved allocation classification is insufficient for
    -- automatic proc folding. Explicit scratch execution is separate.
    | .unresolved => [.uses .allocation]
    | .target k => [.invokes k]

def primitiveUse : Primitive → List Dependency
  | .core op => coreUse op
  | .mutableGlobal => [.uses .global]
  | .randomness => [.uses .random]
  | .uncheckedForeign => [.uses .uncheckedForeign]

-- This is a fold on resolved terms, not another evaluator. Include
-- deferred code, both runtime arms and loop posts. Compile-time-only
-- queries and discarded arms are already absent. Collect dependencies
-- before following edges so recursive bodies stay finite.
variable {α op : Type}
mutual
def needs (leaf : op → List Dependency) (decode : List α → Option Callee) :
    Resolved.Tree α op → List Dependency
  | .literal _ | .name _ | .leave .. | .again .. | .fall .. | .trapAt .. => []
  | .list xs | .ret _ xs => siblings leaf decode xs
  | .primitive _ tag xs => leaf tag ++ siblings leaf decode xs
  | .gather _ _ _ lo hi _ row =>
    .uses .allocation :: (needs leaf decode lo ++ needs leaf decode hi ++ needs leaf decode row)
  | .direct _ k xs => .invokes k :: siblings leaf decode xs
  | .callback site checked target xs =>
    let selected := match target with
      | .literal v => decode [v]
      | _ => none
    -- A checked call can receive a known fn through an aggregate or
    -- parameter. Follow the saved target at dispatch, after arguments.
    let edge := (selected.map Dependency.invokes).getD
      (if checked then .through site else .uses .unknownTarget)
    edge :: (needs leaf decode target ++ siblings leaf decode xs)
  | .statementSwitch _ arms => branches leaf decode arms
  | .select _ arms f => branches leaf decode arms ++ needs leaf decode f
  | .assign _ lhs rhs | .namedReturn _ lhs rhs => siblings leaf decode lhs ++ siblings leaf decode rhs
  | .thenDo a b | .local _ a b | .ensure a b => needs leaf decode a ++ needs leaf decode b
  | .conditional a b c | .loop _ a b c => needs leaf decode a ++ needs leaf decode b ++ needs leaf decode c
  | .label _ body => needs leaf decode body
def siblings (leaf : op → List Dependency) (decode : List α → Option Callee) :
    List (Resolved.Tree α op) → List Dependency
  | [] => []
  | x::xs => needs leaf decode x ++ siblings leaf decode xs
def branches (leaf : op → List Dependency) (decode : List α → Option Callee) :
    List (Option (Resolved.Tree α op) × Resolved.Tree α op) → List Dependency
  | [] => []
  | (none,b)::xs => needs leaf decode b ++ branches leaf decode xs
  | (some t,b)::xs => needs leaf decode t ++ needs leaf decode b ++ branches leaf decode xs
end

-- Interpreter and dependency extraction refer to exactly the same
-- declaration, including its substitutions and callback decoder.
-- Use the prepared source expressions for every permitted initial
-- context. Only the linked declarations determine the body table.
structure EntryPoints where
  rules : Rules Value
  domain : PartC.Context → Prop
  bodies : Entries Value
  ready : Prepared rules domain bodies

-- Read the parsed source groups once per declaration, before specialization.
-- None means the declaration has not been accounted for. Some [] is a
-- known declaration without a contract. Native and advisory attributes
-- do not contribute clauses. A malformed group is never an empty group.
def writtenClauses : Option (List Contracts.Form) → Option (Option Contracts.Annotation)
  | some [] => some none
  | some [form] => if form.terms.isEmpty then none else some (some form.terms)
  | _ => none

-- Retain each member of every directly attached group, in written
-- order. The key is the parsed identifier, independent of its spelling
-- in any value expression. Only a contract carries ownership syntax.
structure Attribute where
  name : String
  atMember : Site
  terms : Option Contracts.Annotation

def attached (binder : Site) : List Attribute → Option (List Contracts.Form)
  | [] => some []
  | m :: rest => do
    let pos := m.atMember
    guard (pos.1 = binder.1 ∧ pos.2.1 < pos.2.2 ∧ pos.2.2 ≤ binder.2.1)
    if m.name != "contract" then
      guard m.terms.isNone
      attached binder rest
    else
      let some cs := m.terms | none
      guard (cs.all fun c =>
        c.atClause.1 == pos.1 && pos.2.1 ≤ c.atClause.2.1 &&
        c.atClause.2.1 < c.atClause.2.2 && c.atClause.2.2 ≤ pos.2.2)
      return ⟨cs,pos⟩ :: (← attached binder rest)

structure Retained where
  initial : EntryPoints
  layout : Incoming.Layout
  groups : Site → Option (List (List Attribute))
  clauses : Callee → Incoming.Clauses
  vocabulary : Origin.Vocabulary Primitive
  files : List (List (Resolved.Declaration Value (Origin.Leaf vocabulary) Ground))
  operations : Resolved.Operations Value Primitive
  width : Nat
  positive : 0 < width

def Retained.attributes (r : Retained) (d : Site) :=
  (r.groups d).bind fun groups => attached d groups.flatten

def Retained.modules (r : Retained) :=
  Resolved.graph (Origin.adapt r.vocabulary r.operations) r.files

def Retained.base (r : Retained) : Control.Project Value :=
  ⟨r.width,r.positive,Linking.table r.modules,fun _ => none,id⟩

def Retained.project (r : Retained) := evaluateAll r.base r.initial.bodies

def Retained.runtime (r : Retained) (api : Public)
    (must : PartC.Context → Observation → Prop) : Runtime Value :=
  ⟨r.initial.rules,r.initial.domain,r.initial.bodies,r.initial.ready,r.base,api,must⟩

theorem Retained.same (r : Retained) (api must) :
    selected (r.runtime api must) = r.project :=
  agreeAll r.initial.ready r.base

-- Discovery determines the entry domain. No later command can drop
-- an initial context with an inconvenient callback argument.
theorem Retained.admitted (r : Retained) (i : PartC.Context) :
    r.initial.domain i ↔ ∃ q, Flow.enter r.project.machine i = some q := by
  rw [r.initial.ready.exactDomain]
  cases h : r.initial.bodies i <;>
    simp [Flow.enter,Retained.project,evaluateAll,Control.Project.machine,h]

theorem Retained.outcome (r : Retained) (api must cfg w log) :
    Flow.resolve w log (plan cfg (.done (r.runtime api must))) =
      some (.valid (Flow.behavior r.project.machine api must log)) ∧
    (Flow.behavior r.project.machine api must log).memory = Flow.memory r.project.machine := by
  change Flow.resolve w log ((selected (r.runtime api must)).plan api must) = _ ∧ _
  rw [r.same]
  exact Control.Project.delivery _ _ _ _ _

def Retained.mentions (r : Retained) (k : Callee) (dep : Dependency) :=
  ∃ d ∈ r.files.flatten, d.head.key = k ∧
    dep ∈ needs (primitiveUse ∘ Origin.Leaf.operation) r.operations.target d.body

-- A retained leaf cannot be classified as one operation for effects
-- and executed as another, even if reached through aliases.
theorem samePrimitive (r : Retained) (leaf : Origin.Leaf r.vocabulary) {op}
    (chosen : Origin.Meaning r.vocabulary leaf.form op) (p args xs) :
    (Origin.adapt r.vocabulary r.operations).prim p leaf args = r.operations.prim p op args ∧
    needs (primitiveUse ∘ Origin.Leaf.operation) r.operations.target
      (.primitive p leaf xs) =
      primitiveUse op ++ siblings (primitiveUse ∘ Origin.Leaf.operation) r.operations.target xs := by
  refine ⟨Origin.evaluate _ _ chosen _ _,?_⟩
  rw [needs,Function.comp_apply,Origin.single leaf.resolved chosen]

-- The observed effects range over every admissible input to this
-- specialization, including writes via aliases of incoming storage.
def possible (b : Functions.Body) (e : Staging.Effect) :=
  ∃ entry, b.inputs entry ∧ ∃ q trace, Vetting.Reach (fromEntry entry) q trace ∧
    ∃ step, Flow.Tried b.machine q step ∧ Observed entry.1 q step e

-- A job may not be justified by a body relation that omits its own
-- entry. The same condition applies to every admissible invocation.
def Admits {m : Flow.Machine} (p : Functions.Program) (k : Callee) (entry : Flow.Config m) :=
  ∃ b, p.body k = some b ∧ b.machine = m ∧ ∃ startAt, b.inputs startAt ∧ HEq startAt entry

-- Include the initialized program alongside the standalone entries.
-- Program initialization can be active before any function is called.
def Retained.root (r : Retained) (p : Functions.Program) (entry : Flow.Config r.project.machine) :=
  (∃ k, Admits p k entry) ∨ (∃ i, Flow.enter r.project.machine i = some entry)

theorem publicPrefixes {r : Retained} (p : Functions.Program)
    {q : (Flow.memory r.project.machine).State} {log}
    (path : Vetting.Reach (Flow.memory r.project.machine) q log) :
    ∃ entry, r.root p entry ∧ ∃ keys, Active r.project entry q log keys := by
  induction path with
  | start h =>
    obtain ⟨args,stdin,_,yes⟩ := h
    exact ⟨_,.inr ⟨_,yes⟩,[],.start⟩
  | next _ step ok ih =>
    obtain ⟨entry,start,keys,prior⟩ := ih
    exact ⟨entry,start,_,.next prior step ok⟩

-- A checked nil traps before dispatch. Attribute each call to the
-- specialization currently executing, even if the root invocation is
-- its caller. A recursive call can execute the same site with a
-- different callback. Its actual stack and store remain in scope.
def Retained.dispatch (r : Retained) (p : Functions.Program) (k j : Callee) :=
  ∃ site, r.mentions k (.through site) ∧
    ∃ entry, r.root p entry ∧
      ∃ h vs fs n log rest, Active r.project entry
        (Control.config r.project h (.action (.indirect site j.1 (.call j site vs))) fs n)
        log (k :: rest)

def Retained.graph (r : Retained) (p : Functions.Program) : Staging.Graph where
  direct k e := r.mentions k (.uses e) ∨ ∃ b, p.body k = some b ∧ possible b e
  calls k j := r.mentions k (.invokes j) ∨ r.dispatch p k j

structure Summarizes (r : Retained) (p : Functions.Program) : Prop where
  entries : ∀ k, p.head k = (Linking.resolve r.modules k).map Linking.Definition.header
  indexed : ∀ d ∈ r.files.flatten, p.head d.head.key = some d.head
  declared : ∀ k, (p.body k).isSome → (p.head k).isSome
  inspected : ∀ k i, p.permissions.inspected k i →
    ∃ h, p.head k = some h ∧ ∃ f ∈ h.inputs, f.binder = i
  -- Reject a malformed declaration before quantifying over entries.
  -- In particular, a writer marked #ro cannot empty its input domain.
  readOnly : ∀ k header, p.head k = some header → ∀ f ∈ header.inputs,
    f.param.permission = .readOnly → ∀ route,
      ¬Lifetime.NeedsWrite p.permissions.uses ⟨k,f.binder,route⟩
  -- Every active body, including an unused one, carries exactly its
  -- source clauses. Only the resolved interface varies with substitution.
  attached : ∀ k, (p.head k).isSome →
    writtenClauses (r.attributes k.1) = some ((r.clauses k).map Prod.snd)
  annotations : ∀ k api terms, r.clauses k = some (api,terms) →
    (∃ s, Contracts.resolve api terms = some s) ∧
    ∃ h, p.head k = some h ∧ Incoming.Ports.Matches r.layout.types h api
  codec : ∀ key, (∀ k, key = some k → (p.head k).isSome) →
    r.operations.target [r.layout.callback key] = key ∧
      Scope.bytes (r.layout.callback key).bits ∧ (r.layout.callback key).references = []
  bodies : ∀ k header, p.head k = some header →
    ∃ b, p.body k = some b ∧ b.machine = r.project.machine ∧
      ∀ q, b.inputs q ↔ Incoming.Entry r.layout (r.clauses k) r.project p header b q
  closed : ∀ k j, (r.graph p).calls k j → (p.head j).isSome
  callbacks : ∀ k j, r.dispatch p k j → ∃ h, p.head j = some h ∧ h.key = j ∧ h.pureFn
  direct : ∀ k e, p.effects k e ↔ (r.graph p).direct k e
  edges : ∀ k j, (Functions.graph p).calls k j ↔ (r.graph p).calls k j

theorem requiredClauses {r p k h cs} (ok : Summarizes r p) (head : p.head k = some h)
    (declared : writtenClauses (r.attributes k.1) = some (some cs)) :
    ∃ api, r.clauses k = some (api,cs) ∧ Incoming.Ports.Matches r.layout.types h api ∧
      ∃ summary, Contracts.resolve api cs = some summary := by
  have same := Option.some.inj ((ok.attached k (by simp [head])).symm.trans declared)
  obtain ⟨⟨api,terms⟩,found,rfl⟩ := Option.map_eq_some_iff.mp same
  obtain ⟨valid,_,seen,ports⟩ := ok.annotations k api terms found
  cases Option.some.inj (head.symm.trans seen)
  exact ⟨api,found,ports,valid⟩

theorem noSubstitute {r p k h} (ok : Summarizes r p) (head : p.head k = some h) :
    r.clauses k = none ↔ r.attributes k.1 = some [] := by
  have same := ok.attached k (by simp [head])
  cases src : r.attributes k.1 with
  | none => simp [src,writtenClauses] at same
  | some xs =>
    cases xs with
    | nil => simpa [src,writtenClauses] using same.symm
    | cons f fs =>
      cases fs <;> simp [src,writtenClauses] at same
      cases hit : r.clauses k <;> simp [hit] at same ⊢

theorem sameSource {r p k j} (ok : Summarizes r p)
    (one : (p.head k).isSome) (two : (p.head j).isSome) (same : k.1 = j.1) :
    (r.clauses k).map Prod.snd = (r.clauses j).map Prod.snd := by
  apply Option.some.inj
  rw [← ok.attached k one,← ok.attached j two,same]

theorem entireDomain {r p} (ok : Summarizes r p) {k header b}
    (selected : p.head k = some header) (found : p.body k = some b) (q) :
    b.inputs q ↔ Incoming.Entry r.layout (r.clauses k) r.project p header b q := by
  obtain ⟨other,same,_,all⟩ := ok.bodies k header selected
  cases Option.some.inj (found.symm.trans same)
  exact all q

theorem callbackKey {r p} (ok : Summarizes r p) {s fn cc args rs v parts}
    (ready : Incoming.encoded r.layout p s (.callable fn cc args rs) v parts) :
    let key := r.operations.target [v]
    v = r.layout.callback key ∧ Incoming.compatible p ⟨fn,cc,args,rs⟩ key := by
  rcases Incoming.activeCallback ready with eq | ⟨k,h,eq,found,id,fit⟩
  · subst v
    have nil := (ok.codec none (by simp)).1
    dsimp only
    rw [nil]
    exact ⟨rfl,trivial⟩
  · subst v
    have direct := (ok.codec (some k) (by simp [found])).1
    dsimp only
    rw [direct]
    exact ⟨rfl,h,found,id,fit⟩

theorem sameEffects {r p} (ok : Summarizes r p) (k e) :
    Staging.Has (Functions.graph p) k e ↔ Staging.Has (r.graph p) k e := by
  constructor
  · intro hit
    induction hit with
    | localEffect h => exact .localEffect ((ok.direct _ _).mp h)
    | inherits h _ ih => exact .inherits ((ok.edges _ _).mp h) ih
  · intro hit
    induction hit with
    | localEffect h => exact .localEffect ((ok.direct _ _).mpr h)
    | inherits h _ ih => exact .inherits ((ok.edges _ _).mpr h) ih

theorem dispatched {r p k j} (ok : Summarizes r p) (seen : r.dispatch p k j)
    {e} (callee : Staging.Has (Functions.graph p) j e) :
    Staging.Has (Functions.graph p) k e :=
  .inherits ((ok.edges _ _).mpr (.inr seen)) callee

theorem coversEntry {r p k} {m : Flow.Machine} {entry : Flow.Config m}
    (ok : Summarizes r p) (present : Admits p k entry) :
    Covers entry (Functions.graph p) k := by
  obtain ⟨b,body,rfl,first,valid,same⟩ := present
  cases eq_of_heq same
  intro q trace reach step tried e seen
  exact .localEffect ((ok.direct k e).mpr (.inr
    ⟨b,body,entry,valid,q,trace,reach,step,tried,seen⟩))

-- The effect may be in a different runtime branch or specialization.
-- The existing scheduler has to admit it even on a constant input.
theorem everyDependency {r p} (ok : Summarizes r p) {h : Header} {a mode debug need d e}
    (scheduled : Staging.schedule mode debug true need
      (work (Functions.graph p) h a) = .execute d)
    (present : Staging.Has (r.graph p) h.key e) :
    Staging.allowed mode (need == .explicitValue || need == .statement || h.pureFn) e := by
  exact Staging.transitive (allEffects _ _ _) scheduled ((sameEffects ok _ _).mpr present)

-- Preserve all child requirements under the two list-valued binders.
-- A call's arguments and a switch's guard/body pairs are not atomized.
theorem callChildren (leaf : op → List Dependency) (decode : List α → Option Callee)
    (loc k xs) (dep : Dependency) :
    dep ∈ needs leaf decode (.direct loc k xs) ↔
      dep = .invokes k ∨ dep ∈ siblings leaf decode xs := by
  rw [needs,List.mem_cons]

theorem switchChildren (leaf : op → List Dependency) (decode : List α → Option Callee)
    (label cases fallback) (dep : Dependency) :
    dep ∈ needs leaf decode (.select label cases fallback) ↔
      dep ∈ branches leaf decode cases ∨ dep ∈ needs leaf decode fallback := by
  rw [needs,List.mem_append]

end Production.Standard.General.Source.Sequence.Fold
