import P3GeneralSourceInterface

/- Initial data of a selected project. A variable is always a slot,
   even if its initial contents are calculable without executing a call.
   Keep values used while filling slots out of the constant environment. -/
namespace Production.Standard.General.Source.Raw.Startup.Data
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core Control
set_option autoImplicit false

structure Variable where
  unit : Frontend.Unit
  binder : Binder
  annotation : Option Tree
  initializer? : Option Tree
  width : Nat := 1

def Variable.key (v : Variable) := v.binder.entry.site

-- Strip grouping only while locating the outer form. A static arm
-- exposes ordinary independent initializers. A runtime choice keeps
-- one producer even when only one of its results is read.
def sources (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (n : Nat) (vs : List Tree) : Option (Nat × List Tree) := do
  if vs.isEmpty || vs.length == n then return (1,vs)
  let [t] := vs | none
  let root ← Types.ungroup t
  if (Body.Switch.feature "SwitchExpr" root).isSome then return (n,List.replicate n root)
  let arm ← Body.Switch.resolveArm u root (closedScalar s a a u)
  let terms ← Body.Switch.results arm
  guard (terms.length == n)
  return (1,terms)

def variables (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (t : Tree) : Option (List Variable) := do
  if (header t).kind != "Declaration" || !variableGroup t then return []
  let ns ← binders u t (← visibility u t)
  guard (!ns.isEmpty)
  let (width,vals) ← sources s a u ns.length (← group t "values")
  let explicit ← ((header t).wire.roles.lookup "type").mapM fun _ => child t "type"
  guard (explicit.isSome || !vals.isEmpty)
  guard ((details t).edits.all fun e => e.2.2 == "=")
  let attrs ← group t "attributes"
  let tags ← attrs.foldlM (Check.annotation u) {}
  guard (tags.hooks.isEmpty && tags.contract.isEmpty && tags.policy.free.isNone)
  return ns.map fun n => ⟨u,n,explicit,vals[n.slot]?,width⟩

def inventory (s : Universe) (a : Catalog.Answers) : Option (List Variable) := do
  let pages ← s.userFiles.mapM fun (u,t) => do
    let xs ← items u [] t []
    let groups ← xs.mapM fun x => do
      if ← Catalog.active a x.path then variables s a u x.item else pure []
    return groups.flatten
  return pages.flatten

structure Initial where
  key : Site
  type : Ground
  shape : Slot.Shape
  mutable : Bool
  value : Item
  discarded : Bool

abbrev Table := List Initial

-- This is a data image, not a schedule of effects. Only operations with
-- a closed value rule may use an earlier slot. Static tests and type
-- expressions still use the actual compile-time environment.
def value (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (known : Table) :=
  let read := constants s a a
  let prior := fun k => read k <|>
    (known.find? (fun x => x.key == k && !x.discarded)).map fun x => Constant.typed x.type x.value
  Body.Switch.visit (α := Operand) (fun t xs => do
    if (header t).kind == "Compound" then
      Operand.literal s a u [] read (Types.definitions s a) t xs
    else if (header t).kind == "WhenExpr" then
      let b ← (← closedScalar s a a u (← child t "cond")).flag?
      role t xs (if b then "x" else "y")
    else if (header t).kind == "Call" then (closedScalar s a a u t).map Operand.exact
    else
      let args := xs.map fun (x,v) => (x,v.bind Operand.scalar)
      (constantIn [] s a a u prior t args).map Operand.exact) fun t readBranch => do
      let arm ← Body.Switch.resolveArm u t (closedScalar s a a u)
      let [only] ← Body.Switch.results arm | none
      readBranch only

-- A literal cannot inspect the index mode. Reuse its ordinary width,
-- element type and contextual empty-array rule before packing the image.
def contents : Operand → Ground → Option Item
  | .exact x,ty => x.asType ty
  | .series op@⟨_,.literal ..,_⟩ sites args,ty => do
    let .fixed _ elem := ty | none
    let ports ← op.ports [(ty,.value)] sites false
    guard (ports.length == args.length)
    if args.isEmpty then (← Slot.inlineType ty).zero
    else return .array (← args.mapM fun x => contents x elem)
  | _,_ => none

def declaredType (s : Universe) (a : Catalog.Answers) (v : Variable) :=
  v.annotation.mapM (Slot.localType s a v.unit [] (constants s a a) (Types.definitions s a))

def cell (v : Variable) (ty : Ground) (val : Option Operand) : Option Initial := do
  let shape ← if ty == .native "string" then some Slot.Shape.text else Slot.inlineType ty
  let init ← match val with
    | some x => contents x ty
    | none => shape.zero
  return ⟨v.key,ty,shape,!(details v.binder.declaration).edits.any (·.2.2 == "="),init,v.binder.entry.name == "_"⟩

def materialize (s : Universe) (a : Catalog.Answers) (known : Table) (v : Variable) :
    Option Initial := do
  let declared ← declaredType s a v
  guard (v.width == 1)
  let val ← v.initializer?.mapM (value s a v.unit known)
  let ty ← declared <|> do
    let [ty] ← (← val).inferred | none
    pure ty
  cell v ty val

-- Resolve one dependency layer at a time. Every successful round must
-- remove at least one pending site. A cycle or a non-data initializer
-- cannot be treated as zero, or silently dropped as an unused variable.
def fillBy (derive : Table → Variable → Option Initial) : Nat → List Variable → Table → Option Table
  | _,[],done => some done
  | 0,_::_,_ => none
  | n+1,waiting@(_::_),done => do
    let next := waiting.filterMap (derive done)
    guard (!next.isEmpty)
    let rest := waiting.filter fun x => !next.any (·.key == x.key)
    fillBy derive n rest (done ++ next)

def fill (s : Universe) (a : Catalog.Answers) := fillBy (materialize s a)

def prepare (s : Universe) (a : Catalog.Answers) : Option Table := do
  let _ ← route (Body.dependencies s.project a) (s.project.units.map Catalog.Unit.path)
  let vars ← inventory s a
  let xs ← fill s a vars.length vars []
  guard ((xs.map Initial.key).Nodup && decide ((xs.map Initial.key).Perm (vars.map Variable.key)))
  return xs.filter (!·.discarded)

def build (s : Universe) : Option Table := do
  prepare s (Question.answers (← Question.solve s))

def scope (s : Universe) (a : Catalog.Answers) (xs : Table) : Lexical :=
  { outermost s a with
    types := xs.map fun x => ((x.key,[]),x.type)
    writable := (xs.filter (·.mutable)).map fun x => (x.key,[])
    frozen := (xs.filter (!·.mutable)).map fun x => (x.key,[]) }

-- A successful inventory accounts for every written, active slot once,
-- including checking (then discarding) an initializer bound to '_'.
theorem complete {s xs} (ok : build s = some xs) :
    ∃ ds vs ys, Question.solve s = some ds ∧
      inventory s (Question.answers ds) = some vs ∧
      fill s (Question.answers ds) vs.length vs [] = some ys ∧
      (ys.map Initial.key).Nodup ∧ (ys.map Initial.key).Perm (vs.map Variable.key) ∧
      xs = ys.filter (!·.discarded) := by
  simp only [build,prepare,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ds,solve,_,_,vs,selected,ys,done,_,all,rfl⟩ := ok
  simp [guard] at all
  exact ⟨ds,vs,ys,solve,selected,done,all.1,all.2,rfl⟩

theorem permissions (s a xs k) :
    (k ∈ (scope s a xs).writable ↔ ∃ v ∈ xs, v.mutable ∧ (v.key,[]) = k) ∧
    (k ∈ (scope s a xs).frozen ↔ ∃ v ∈ xs, v.mutable = false ∧ (v.key,[]) = k) := by
  simp [scope,List.mem_map,and_assoc]

theorem separate (s a xs) :
    (scope s a xs).value = constants s a a := rfl

-- Loading and running use the same control rules. The only transition
-- between them transfers the freshly allocated slots into the closure
-- environment. The program retains the cells through its finalizers.
def create (v : Initial) := v.shape.create v.key v.value

def retire (xs : Table) (vs : List Item) :=
  Control.ordered ((xs.zip vs).reverse.map fun (x,v) => operations.prim x.key .retire [v])

abbrev Storage := Resolved.Env Item

open Check Equations

/- A file variable is never a substitution for its initializer. Infer
   slots before taking any reads. Only *closed* initial bits may be
   installed during allocation. Even a bare copy of another variable
   has to see the writes made by earlier initializers. -/
def reader (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (base : Lexical)
    (t : Tree) (xs : Parts (Option Operand)) : Option Operand := do
  if (header t).kind == "Call" then
    if let some v := s.computed.lookup (site u t) then
      return .exact (← Constant.restore v.value)
  Operand.fromScope false base.types base.writable s a u [] base.value base.atUse t xs

def expression (s : Universe) (a : Catalog.Answers) (base : Lexical)
    (v : Variable) : Option Operand := do
  let t ← v.initializer?
  Body.Switch.elaborate v.unit (reader s a v.unit base) t

def seed (s : Universe) (a : Catalog.Answers) (known : Table) (v : Variable) :
    Option Initial := do
  if let some x := materialize s a [] v then return x
  let declared ← declaredType s a v
  let ty ← declared <|> do
    let ts ← (← expression s a (scope s a known) v).inferred
    guard (ts.length == v.width)
    ts[if v.width == 1 then 0 else v.binder.slot]?
  cell v ty none

def layout (s : Universe) (a : Catalog.Answers) (vs : List Variable) : Option Table := do
  let xs ← fillBy (seed s a) vs.length vs []
  guard ((xs.map Initial.key).Nodup && decide ((xs.map Initial.key).Perm (vs.map Variable.key)))
  return xs

-- Resolved slot identities account for both reads and places. The
-- auxiliary projections in a choice do not introduce further operands.
def inputs : Operand → List Callee
  | .exact _ => []
  | .dispatch _ _ _ x xs => inputs x ++ xs.flatMap inputs
  | .input k _ => [k]
  | .directive _ _ x => inputs x
  | .unwrap _ x xs => inputs x ++ xs.flatMap inputs
  | .choice _ xs _ | .call _ xs | .series _ _ xs | .compute _ _ xs => xs.flatMap inputs

variable {s : Universe} {cmd : Argv.Command}

-- Follow the routine graph (including recursive helpers), stopping at
-- each variable. A variable's own initializer supplies its next edges.
def through (rs : Body.Rows s cmd) (roots : List Callee) : List Callee :=
  let reached := roots.flatMap (Body.needed rs)
  rs.flatMap fun r =>
    if reached.contains r.key then r.uses.flatMap (fun u => inputs u.operand) else []

def globals (xs : Table) (uses : List Callee) :=
  xs.filterMap fun v => if !v.discarded && uses.contains (v.key,[]) then some v.key else none

structure Action where
  key : Site
  after : List Site
  direct : List Site
  write : Option (Storage → Storage → Term Item)
  shared : Bool

-- Slots are all allocated before evaluation. Never expose writable
-- destinations to the initializer. A discard still consumes its value.
def commit (pos : Site) (raw : Storage) (slots : Table) (items : List Item) : Term Item :=
  if slots.length != items.length then Resolved.malformed "global initializer width"
  else Control.ordered (slots.zipWith (fun slot item =>
    if slot.discarded then skip else
    match Resolved.read raw (slot.key,[]) with
    | some dst => Slot.write pos dst item
    | none => Resolved.malformed "global initializer without storage") items)

-- Form and check every expression before selecting live actions. Keep
-- the individual names in the dependency graph as projections of the
-- one producer. Reading either name therefore reaches the whole choice.
def actions (a : Catalog.Answers) (ms : Members s cmd) (xs : Table)
    (v : Variable) : Option (List Action) := do
  if (materialize s a [] v).isSome then return [⟨v.key,[],[],none,false⟩]
  let pos := site v.unit (← v.initializer?)
  let shared := v.width != 1
  if shared && v.binder.slot != 0 then return []
  let keys ← if shared then do
    let ns ← binders v.unit v.binder.declaration v.binder.entry.visibility
    pure (ns.map (·.entry.site))
  else pure [v.key]
  guard (keys.length == v.width && decide keys.Nodup)
  let slots ← keys.mapM fun k => xs.find? (·.key == k)
  let key := if shared then pos else v.key
  let x ← expression s a (scope s a xs) v
  let rs := allRows ms
  guard (!x.explicitJob && !Views.needsContext x &&
    x.targets.all fun d => d.head.convention == "contextless" &&
      (Body.choices rs d.head.key).length == 1 &&
      (!Stage.enabled (Stage.mode cmd) d.head.pureFn ||
        !(globals xs (through rs [d.head.key])).isEmpty))
  guard (Policy.mandatory (Check.tags ms) (x.targets.flatMap Check.references)).isEmpty
  let code ← Operand.complete (files := s.files.map Prod.fst) (cmd := cmd)
    [(key,[])] x [] (pos,slots.map (·.type,.value))
  -- A direct self-reference is a declaration cycle. An indirect read
  -- in the called procedure sees the slot already allocated at zero.
  guard (!keys.any fun k => (inputs x).contains (k,[]))
  let indirect := through rs (x.targets.map (·.head.key))
  let deps := inputs x ++ indirect.filter (· != (key,[]))
  let run := fun (raw env : Storage) => Term.fresh fun n =>
    .bind (Layout.instantiate code ⟨pos,env,n,[]⟩) (commit pos raw slots)
  let projections : List Action := if shared then
      keys.map fun k => ⟨k,[key],[key],none,false⟩
    else []
  return ⟨key,globals xs deps,globals xs (inputs x),some run,shared⟩ :: projections

-- Reconsider newly ready variables after each step. When no slot is
-- ready, the native startup queue gives priority to the fewest unmet
-- dependencies, breaking ties by source order (Odin 8169255). This
-- rule cannot legalize a declaration cycle. See 'scheduled' below.
def unmet (pending : List Action) (x : Action) :=
  (pending.filter fun y => x.after.contains y.key).length

def order : Nat → List Action → Option (List Action)
  | _,[] => some []
  | 0,_ :: _ => none
  | fuel+1,pending@(_ :: _) => do
    let n ← (pending.map (unmet pending)).min?
    let next ← pending.find? fun x => unmet pending x == n
    return next :: (← order fuel (pending.filter (·.key != next.key)))

def linearize (s : Universe) (a : Catalog.Answers) (steps : List Action) :
    Option (List Action) := do
  let paths ← route (Body.dependencies s.project a) (s.project.units.map Catalog.Unit.path)
  guard (steps.all fun x => rank s paths x.key.1 < paths.length)
  -- Within a file the backing computation of a result group follows
  -- ordinary independent variables. Dependencies still take priority.
  let xs ← order steps.length (steps.mergeSort fun x y =>
    if x.key.1 == y.key.1 && x.shared != y.shared then !x.shared
    else beforeSite s paths x.key y.key)
  let keys := xs.map Action.key
  guard (keys.Nodup && decide (keys.Perm (steps.map Action.key)))
  return xs

def precedes (xs : List Action) :=
  let keys := xs.map Action.key
  xs.all fun x => x.after.all fun k => keys.idxOf k < keys.idxOf x.key

def sorted (s : Universe) (a : Catalog.Answers) (steps : List Action) := do
  let xs ← linearize s a steps
  guard (precedes xs)
  return xs

theorem allSteps {a steps xs} (ok : linearize s a steps = some xs) :
    (xs.map Action.key).Nodup ∧ (xs.map Action.key).Perm (steps.map Action.key) := by
  simp only [linearize,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,perm,rfl⟩ := ok
  simpa [guard] using perm

theorem precedence {a steps xs} (ok : sorted s a steps = some xs) :
    (xs.map Action.key).Nodup ∧ (xs.map Action.key).Perm (steps.map Action.key) ∧
    ∀ x ∈ xs, ∀ k ∈ x.after, (xs.map Action.key).idxOf k < (xs.map Action.key).idxOf x.key := by
  simp only [sorted,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ys,formed,_,ready,rfl⟩ := ok
  have result : precedes ys = true := by simpa [guard] using ready
  exact ⟨(allSteps formed).1,(allSteps formed).2,by simpa [precedes,List.all_eq_true] using result⟩

-- Declaration checking looks through the signatures, not the bodies,
-- of procedures. No global-dependent signatures are admitted here.
-- Executable initialization also sees their bodies. A back edge
-- through a body can therefore read the zero value of a later slot.
def directOnly (steps : List Action) := steps.map fun x => {x with after := x.direct}

def scheduled (s : Universe) (a : Catalog.Answers) (steps : List Action) := do
  let xs ← linearize s a steps
  if !precedes xs then
    let _ ← sorted s a (directOnly steps)
  return xs

theorem cycleBoundary {a steps xs} (ok : scheduled s a steps = some xs) :
    linearize s a steps = some xs ∧
      (precedes xs ∨ ∃ ys, sorted s a (directOnly steps) = some ys) := by
  unfold scheduled at ok
  simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨ys,hit,branch⟩ := ok
  cases h : precedes ys with
  | true =>
    simp [h] at branch
    subst xs
    exact ⟨hit,Or.inl h⟩
  | false =>
    simp only [h,Bool.not_false,ite_true,Option.bind_eq_some_iff,Option.some.injEq] at branch
    obtain ⟨ts,hs,rfl⟩ := branch
    exact ⟨hit,Or.inr ⟨ts,hs⟩⟩

-- Keep precisely the dependencies of the entry and its hooks. With
-- a back edge, a single reverse sweep can miss a later live write.
inductive Reached (steps : List Action) (roots : List Site) : Site → Prop where
  | root {k} : k ∈ roots → Reached steps roots k
  | use {x k} : x ∈ steps → Reached steps roots x.key → k ∈ x.after → Reached steps roots k

def extendKeys (steps : List Action) (ks : List Site) :=
  (ks ++ steps.flatMap fun x => if ks.contains x.key then x.after else []).eraseDups

def live (steps : List Action) (roots : List Site) :=
  steps.foldl (fun ks _ => extendKeys steps ks) roots

theorem retainedRoot (steps : List Action) (roots : List Site) (k : Site)
    (root : k ∈ roots) : k ∈ live steps roots := by
  suffices ∀ rounds : List Action, k ∈ rounds.foldl (fun ks _ => extendKeys steps ks) roots from
    this steps
  intro rounds
  induction rounds generalizing roots with
  | nil => exact root
  | cons x xs ih =>
    apply ih
    simp [extendKeys,root]

def closedUnder (steps : List Action) (ks : List Site) :=
  steps.all fun x => !ks.contains x.key || x.after.all ks.contains

theorem retainedDependency {x : Action} {steps : List Action} {roots : List Site}
    (closed : closedUnder steps (live steps roots)) (hit : x ∈ steps)
    (used : x.key ∈ live steps roots) {k : Site} (dependency : k ∈ x.after) :
    k ∈ live steps roots := by
  have h := List.all_eq_true.mp closed x hit
  simp [used] at h
  exact h k.1 k.2.1 k.2.2 dependency

theorem exactReach {steps : List Action} {roots : List Site} (k : Site)
    (closed : closedUnder steps (live steps roots)) :
    k ∈ live steps roots ↔ Reached steps roots k := by
  constructor
  · suffices ∀ (rounds : List Action) (ks : List Site), (∀ j ∈ ks, Reached steps roots j) →
        k ∈ rounds.foldl (fun us _ => extendKeys steps us) ks → Reached steps roots k from
      this steps roots fun _ h => .root h
    intro rounds
    induction rounds with
    | nil => exact fun _ ok => ok k
    | cons x xs ih =>
      intro ks ok
      apply ih
      intro j found
      simp only [extendKeys,List.mem_eraseDups,List.mem_append,List.mem_flatMap] at found
      rcases found with h | ⟨p,h,mem⟩
      · exact ok j h
      split at mem
      · exact .use h (ok _ (List.contains_iff_mem.mp (by assumption))) mem
      · contradiction
  · intro h
    induction h with
    | root h => exact retainedRoot _ _ _ h
    | use p _ e ih => exact retainedDependency closed p ih e

def queue (a : Catalog.Answers) (ms : Members s cmd) (main : Callee) (vs : List Variable)
    (xs : Table) : Option (List Action) := do
  let steps ← scheduled s a (← vs.mapM (actions a ms xs)).flatten
  let keep := live steps (globals xs (through (allRows ms) (phases main ms).calls))
  guard (closedUnder steps keep)
  return steps.filter fun x => keep.contains x.key && x.write.isSome

-- A selected producer is scheduled exactly once by identity. Two
-- consumers of the same result group cannot duplicate the action.
theorem producers {a ms main vs xs selected}
    (ok : queue (s := s) (cmd := cmd) a ms main vs xs = some selected) :
    (selected.map Action.key).Nodup ∧
    ∃ rows steps, vs.mapM (actions a ms xs) = some rows ∧
      scheduled s a rows.flatten = some steps ∧
      ∀ x, x ∈ selected ↔ x ∈ steps ∧
      Reached steps (globals xs (through (allRows ms) (phases main ms).calls)) x.key ∧
      x.write.isSome := by
  simp only [queue,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨rows,grouped,steps,formed,_,check,rfl⟩ := ok
  simp only [guard] at check
  split at check <;> try contradiction
  rename_i closure
  have unique := (allSteps (cycleBoundary formed).1).1
  refine ⟨unique.sublist ((List.filter_sublist ..).map _), rows, steps, grouped, formed, ?_⟩
  intro x
  simp only [List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,exactReach x.key closure]

def assignGlobals (steps : List Action) (raw env : Storage) :=
  Control.ordered (steps.map fun x =>
    match x.write with
    | some run => run raw env
    | none => Resolved.malformed "global initializer without a producer")

structure Program where
  initial : Table
  actions : List Action
  table : Storage → Control.Table Item
  stages : Stages
  publicNames : PartC.Public

def Program.start (p : Program) : Control.State Item :=
  ⟨Control.ordered (p.initial.map create),[],0⟩

inductive Phase where
  | loading (st : Control.State Item)
  | running (cells : Storage) (st : Control.State Item)

-- Hand out a protected view for an immutable array. Retirement keeps
-- the original allocation, exactly as for a lexical array binding.
def expose (v : Initial) (x : Item) :=
  match v.mutable,x with
  | false,.backing w => Item.backing (Fixed.protect w)
  | _,_ => x

-- Creating a string cell may install a static byte image. Its frame
-- must remain below ordinary work until the hooks and slot retirement
-- are complete. Consuming it at the end of loading would release the
-- referent of the freshly constructed header.
def imageFrame : Control.Frame Item → Bool
  | .image .. => true
  | _ => false

def Program.launch (p : Program) (vs : List Item) (n : Nat)
    (images : List (Control.Frame Item)) : Flow.Instruction Phase :=
  if vs.length != p.initial.length then .stop (.failed "global slot width") else
  let keys := p.initial.map fun x => (x.key,[])
  let saved := p.initial.zipWith expose vs
  match Resolved.extend [] keys vs n, Resolved.extend [] keys saved n with
  | some raw, some env =>
    let enter := Control.ordered (p.stages.calls.map Equations.enterMain)
    let start := Control.sequence (assignGlobals p.actions raw env) enter
    .advance none none (.running env ⟨.ensure start (fun _ => retire p.initial vs),images,n+1⟩)
  | _, _ => .stop (.failed "global slot width")

def Program.step (p : Program) : Phase → Nat → Flow.Instruction Phase
  | .loading st@⟨.finish (.normal vs),fs,n⟩,choice =>
    if fs.all imageFrame then p.launch vs n fs else
      Calls.Mapping.embed Phase.loading (Control.step (fun _ => none) (fun _ => []) st choice)
  | .loading st,choice =>
    Calls.Mapping.embed Phase.loading (Control.step (fun _ => none) (fun _ => []) st choice)
  | .running cells st,choice =>
    Calls.Mapping.embed (Phase.running cells) (Control.step (p.table cells) (fun _ => []) st choice)

theorem carryImages (p : Program) (vs fs n choice env st) (ready : fs.all imageFrame)
    (started : p.step (.loading ⟨.finish (.normal vs),fs,n⟩) choice =
      .advance none none (.running env st)) :
    st.stack = fs ∧ st.serial = n+1 := by
  simp only [Program.step,ready,ite_true,Program.launch] at started
  split at started <;> try contradiction
  split at started <;> try contradiction
  cases started
  exact ⟨rfl,rfl⟩

def Program.machine (p : Program) : Flow.Machine where
  Control := Phase
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some (.loading p.start)
    | .invoke .. => none
  next := p.step

theorem persistent (p : Program) (cells st choice) :
    p.step (.running cells st) choice =
      Calls.Mapping.embed (Phase.running cells) (Control.step (p.table cells) (fun _ => []) st choice) :=
  rfl

-- Select and check bodies once. Supplying the runtime locations changes
-- no signature, call target or declaration identity. A template requiring
-- a new specialization must still pass the specialization rule.
def capture (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (base : Lexical) (k : Site) : Option (Storage → Member s cmd) := do
  let d ← declared s a k
  guard (!variableGroup d.binder.declaration)
  if (header d.value).kind != "Procedure" then
    let m ← member s a cmd k
    return fun _ => m
  let tags ← annotations d
  let routine ← Body.closure s a cmd k base
  return fun slots => ⟨k,tags,some (routine slots),[]⟩

structure Setup (s : Universe) (cmd : Argv.Command) where
  initial : Table
  actions : List Action
  rows : Storage → Body.Rows s cmd
  members : Members s cmd
  stages : Stages
  publicNames : PartC.Public

def Setup.program (p : Setup s cmd)
    (install : Body.Rows s cmd → Control.Table Item) : Program :=
  ⟨p.initial,p.actions,fun slots => install (p.rows slots),p.stages,p.publicNames⟩

-- Compute direct startup after any file-level computations. The public
-- surface describes the same set of modules, types and signatures as
-- ordinary programs. Variable slots are internal to the start context.
def assemble (s : Universe) (i : Origins.Prepared) :
    Option (Setup s (Requests.project i.command)) := do
  let a := Question.answers (← Question.solve s)
  let main ← entry i s a
  let cmd := Requests.project i.command
  let vars ← inventory s a
  guard (!vars.isEmpty)
  let data ← layout s a vars
  let names ← active s a
  guard names.Nodup
  let ordinary := names.filter fun k => !vars.any (·.key == k)
  let fs ← ordinary.mapM (capture s a cmd (scope s a data))
  let ms ← arrange a (fs.map fun f => f [])
  let .ready := enabledFiles s a i.command | none
  let .ready := Container.diagnose s a i (inspectMembers a ms) | none
  guard ((allRows ms).all (fun r => r.targets.all fun d =>
    r.proc.head.convention != "contextless" || d.head.convention == "contextless") &&
    assembled ms main)
  let steps ← queue a ms main vars data
  let api ← Process.expose a (← i.entries.head?).dir ms
  let rows := fun slots => allRows (fs.map fun f => f slots)
  return ⟨data.filter (!·.discarded),steps,rows,ms,phases main ms,api⟩

def runtime (s : Universe) (i : Origins.Prepared) : Option Program := do
  let p ← assemble s i
  guard (p.members.all Process.retained)
  return p.program (fun rs => Linking.table (Equations.linked (Body.bodies rs)))

-- The runtime cannot manufacture a different initial table or
-- schedule an unselected main just because a call needs storage.
theorem boot {s i p} (hit : assemble s i = some p) :
    ∃ ds vs xs ms e, ms = p.members ∧ Question.solve s = some ds ∧
      inventory s (Question.answers ds) = some vs ∧
      layout s (Question.answers ds) vs = some xs ∧ p.initial = xs.filter (!·.discarded) ∧
      queue (s := s) (cmd := Requests.project i.command) (Question.answers ds) ms
        p.stages.main vs xs = some p.actions ∧
      entry i s (Question.answers ds) = some p.stages.main ∧
      inspectMembers (s := s) (cmd := Requests.project i.command) (Question.answers ds) ms = .ready ∧
      assembled ms p.stages.main ∧ p.stages = phases p.stages.main ms ∧
      i.entries.head? = some e ∧ Process.expose (Question.answers ds) e.dir ms = some p.publicNames := by
  unfold assemble at hit
  simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at hit
  obtain ⟨ds,solve,k,root,vs,vars,_,_,xs,loaded,_,_,_,_,_,_,ms,_,hit⟩ := hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i validated
  simp only [Option.bind_eq_some_iff] at hit
  obtain ⟨_,closed,steps,plan,file,head,api,surface,e⟩ := hit
  cases Option.some.inj e
  simp [guard] at closed
  exact ⟨ds,vs,xs,ms,file,rfl,solve,vars,loaded,rfl,plan,root,Container.noAdmission.mp validated,
    closed.2,rfl,head,surface⟩


end Production.Standard.General.Source.Raw.Startup.Data
