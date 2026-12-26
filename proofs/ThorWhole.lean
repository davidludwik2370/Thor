import ThorPipeline
import ThorStaticInput
import ThorCheckedFn
import ThorServiceInput

/- A single certificate for a closed host build. The disjoint cases below
   expose different observations. A successful derivation always includes
   the entire original project and the independently observed Odin image.
   No emitter AST, frontend type assignment or producer rule is a premise. -/
namespace ThorWhole
open ThorInput (Bytes word)
open ThorPackage (File Output Hint Config)
open ThorDelivery

inductive Family where
  | linked | control | calls | owners | contracts | services | comptime | pipeline
  deriving DecidableEq, Repr

-- No candidate bytes or proposed hints participate in choosing semantics.
def classify (r : Request) : Option Family := Id.run do
  if (ThorPackage.read r.config r.files).any (ThorPackage.supported r.config) then
    return some .linked
  let zero := List.replicate 12 48
  if let [f] := r.files then
    if (ThorStructured.read f.raw zero).isSome then return some .control
    if ThorCallInput.supported f.raw then return some .calls
    if (ThorOwnerInput.derive f.raw).isSome then return some .owners
    if (ThorStaticInput.derive f.raw).isSome then return some .contracts
    if (ThorServiceInput.derive f.raw).isSome then return some .services
  let salts := r.files.map fun _ => zero
  let run := ThorRunPackage.read r.config r.files salts r.context.assets r.observations
  if run.any (fun p => ThorRunInput.supported r.context.env p.entry) then return some .comptime
  if (ThorPipeline.read r salts).any (fun p => (ThorPipeline.scalar r p).isSome) then
    return some .pipeline
  return none

structure Evidence where
  salts : List Hint
  calls : Bytes → ThorCallInput.Hints
  owners : Bytes → ThorOwnerInput.Hints
  helper : Bytes

def root (p : ThorPackage.Plan) :=
  p.unit.file.dir.isEmpty && p.procedures.any fun proc =>
    proc.name == word "main" && !proc.hasResult && !proc.events.any fun e =>
      match e.op with | .param .. => true | _ => false

def linked (r : Request) (os : List Output) (h : Evidence) :=
  ThorPackage.check r.config r.files os h.salts r.observations &&
    (ThorPackage.read r.config r.files).any fun b => (b.plans.filter root).length == 1

-- Package-level branches do not ignore an unconsumed sibling file.
def semantic (r : Request) (os : List Output) (h : Evidence) (k : Family) :=
  match k with
  | .pipeline => ThorPipeline.check r os h.salts
  | .linked => linked r os h
  | .comptime => ThorRunPackage.check r.context.env r.config r.files os h.salts
      r.context.assets r.observations h.helper
  | other => match r.files,os,h.salts,r.observations with
    | [f],[o],[s],[] =>
      match other with
      | .control => ThorStructured.packageCheck r.config [f] [o] [s] []
      | .calls => ThorCallInput.packageCheck r.config [f] [o] [s] [] r.context.home h.calls
      | .owners => ThorOwnerInput.packageCheck r.config [f] [o] [s] [] h.owners
      | .contracts => ThorStaticInput.packageCheck r.config [f] [o] [s] []
      | .services => ThorServiceInput.packageCheck r.config [f] [o] [s] []
      | _ => false
    | _,_,_,_ => false

-- Repeated calls use the same table of all providers, including when
-- different file-local names share a definition. Preserve the intermediate
-- state and any early stop across an arbitrary list of invocations.
open ThorEvaluation (Module unitOf bodyOf instruction statement Bounds Machine)
def series (engine : Machine) (m : Bounds) (mods : List Module) (depth : Nat) :
    List (Module × Bytes) → ThorSemantics.Cmd
  | [] => ThorSemantics.done ()
  | (u,n)::rest => ThorSemantics.seq (bodyOf engine m mods depth u n)
      (series engine m mods depth rest)

theorem sequence (mods : List Module) (m : Bounds) (depth : Nat)
    (jobs : List (Module × Bytes)) (known : ∀ j ∈ jobs, j.1 ∈ mods)
    (ok : ∀ u ∈ mods, ThorEvaluation.Preserved mods u) :
    series instruction m mods depth jobs = series statement m mods depth jobs := by
  induction jobs with
  | nil => rfl
  | cons j tail ih =>
    obtain ⟨u,n⟩ := j
    rw [series,series,ok u (known _ (List.mem_cons_self ..)) m depth n,
      ih (fun x hx => known x (List.mem_cons_of_mem _ hx))]

def Program (r : Request) (os : List Output) (h : Evidence) : Prop :=
  ∃ b entry, ThorPackage.read r.config r.files = some b ∧ b.plans.filter root = [entry] ∧
    ThorPackage.resources r.config b = r.observations ∧
    (∀ f o s, (f,o,s) ∈ r.files.zip (os.zip h.salts) → f.selected = true →
      f.dst = o.path ∧ ∃ p ∈ b.plans, p.unit.file = f ∧ ThorPackage.soundPlan p = true ∧
        ThorPackage.slots p = true ∧ ThorPackage.fresh p.unit = true ∧
        ThorPackage.spell r.config p s = some o.raw) ∧
    (∀ p ∈ b.plans, ThorEvaluation.CheckedChildren p.procedures ∧
      ∀ l ∈ p.links, ∃ u ∈ b.units, l.owner = u.file.src ∧ l.decl ∈ u.decls) ∧
    let mods := b.plans.map unitOf
    (∀ m depth, bodyOf instruction m mods depth (unitOf entry) (word "main") =
      bodyOf statement m mods depth (unitOf entry) (word "main")) ∧
    ∀ m depth jobs, (∀ j ∈ jobs, j.1 ∈ mods) →
      series instruction m mods depth jobs = series statement m mods depth jobs

theorem program {r os h} (pass : linked r os h) : Program r os h := by
  obtain ⟨ok,main⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨b,read,links,assets,_,valid⟩ := ThorEvaluation.package ok
  rw [read] at main
  simp only [Option.any_some,beq_iff_eq] at main
  obtain ⟨entry,only⟩ := List.length_eq_one_iff.mp main
  have entryMem : entry ∈ b.plans := (List.mem_filter.mp (only.symm ▸
    (List.mem_cons_self (a := entry) (l := [])) : entry ∈ b.plans.filter root)).1
  refine ⟨b,entry,read,only,assets,fun _ _ _ => ThorPackage.active_image ok read,?_,?_,?_⟩
  · exact fun p hp => ⟨(valid p hp).1,fun _ => ThorPackage.origin links hp⟩
  · exact fun m depth => (valid entry entryMem).2 m depth (word "main")
  · exact fun m depth jobs known => sequence _ m depth jobs known (by
      intro u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact (valid p hp).2)

def Phase (r : Request) (os : List Output) (h : Evidence) : Prop :=
  ∃ p o tail, ThorRunPackage.read r.config r.files h.salts r.context.assets r.observations = some p ∧
    os = o::tail ∧ r.context.env.target = ThorPackage.join r.config.system r.config.arch ∧
    p.path = o.path ∧ p.outputs = bytes tail ∧
    (∀ a, p.origin = some a → ∀ x, p.entry.plan.job.body.spec x = ⟨.scalar,[a.call x]⟩) ∧
    ThorRunInput.Bound r.context.env ⟨p.salt,h.helper⟩ p.entry p.units r.context.assets o.raw

def Ownership (f : File) (o : Output) (info : ThorOwnerInput.Hints) : Prop :=
  ThorOwnerInput.Bound f.raw o.raw info ∧
    ∃ plan out, ThorOwnerParse.read f.raw = some plan ∧
      ThorOwnerInput.render f.raw info plan = some o.raw ∧
      let ops := ThorOwnerParse.commands plan
      (∀ flags r, ThorLifetime.finish true (ThorLive.observe r) (ThorLive.translate r)
        ((ThorStatic.native flags (ops.map ThorStatic.required)).map Prod.snd) =
          some (out,ThorLifetime.blank)) ∧
      ∀ pre post dest slot a depth, ops = pre ++ ThorLifetime.Cmd.copy dest slot a depth :: post →
        ∃ s h, ThorLifetime.run false id id pre {} ThorLifetime.blank = some (s,h) ∧
          ThorCheckedFn.SafeEdge h s slot a depth

def Single (r : Request) (h : Evidence) (f : File) (o : Output) (s : Bytes) : Family → Prop
  | .control => ∃ u, ThorStructured.read f.raw s = some u ∧ u.expected = o.raw ∧
      ∀ ctx, ThorSteps.Equivalent u.mode (ThorSteps.source ctx u.mode u.statement)
        (ThorSteps.target ctx u.mode u.statement)
  | .calls => ∃ a, ThorCallInput.reconstruct
      ⟨f.raw,r.config.root ++ [47] ++ f.stem ++ word ".thor",r.context.home,h.calls s⟩ = some a ∧
      a.expected = o.raw ∧ ThorCalls.closed a.graph ∧ ThorFrames.agrees a.graph (ThorFrames.compile a.graph)
  | .owners => Ownership f o (h.owners s)
  | .contracts => ThorStaticInput.Bound f.raw o.raw s
  | .services => ThorServiceInput.Bound f.raw o.raw (ThorPackage.join r.config.root f.src) s
  | _ => False

def Preserves (r : Request) (os : List Output) (h : Evidence) (k : Family) : Prop :=
  match k with
  | .pipeline => ThorPipeline.Bound r os h.salts
  | .linked => Program r os h
  | .comptime => Phase r os h
  | other => ∃ f o s, r.files = [f] ∧ os = [o] ∧ h.salts = [s] ∧ r.observations = [] ∧
      f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
      ThorPackage.classify r.config f = some (true,0) ∧ f.dst = o.path ∧ Single r h f o s other

theorem preservation {r os h k} (ok : semantic r os h k) : Preserves r os h k := by
  cases k with
  | pipeline => exact ThorPipeline.composed ok
  | linked => exact program ok
  | comptime => exact ThorRunPackage.package_checked ok
  | _ =>
    simp only [semantic] at ok
    split at ok
    · rename_i f o s fs salts obs
      refine ⟨f,o,s,fs,rfl,salts,obs,?_⟩
      first
        | exact ThorStructured.package_checked ok
        | exact ThorCallInput.package_checked ok
        | exact ThorStaticInput.package_checked ok
        | exact ThorServiceInput.package_checked ok
        | obtain ⟨a,b,c,d,e,t⟩ := ThorOwnerInput.package_checked ok
          exact ⟨a,b,c,d,e,t,ThorCheckedFn.same_input (ThorCheckedFn.singleton ok)⟩
    · contradiction

-- Both the proposal and the separately enumerated invocation appear in
-- the acceptance test. Selecting a family from a target hint is forbidden.
def accepts (r : Request) (os : List Output) (h : Evidence) (k : Family) (call : Invocation) :=
  approved r && inventory r os && matchesCall r os call &&
  decide (classify r = some k) && semantic r os h k

def decode (call : Invocation) : List Output :=
  call.files.map (fun x => ⟨x.1,x.2⟩)

def Correct (r : Request) (call : Invocation) : Prop :=
  approved r ∧ Delivered r (decode call) call ∧
  ∃ k, classify r = some k ∧ ∃ h, Preserves r (decode call) h k

-- No good-candidate, matching-provider or correct-translation hypothesis.
-- The statement concerns the received bytes, with no producer witness in
-- the conclusion's parameters.
theorem sound {r os h k call} (ok : accepts r os h k call) : Correct r call := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨context,inventory⟩,same⟩,kind⟩,passed⟩ := ok
  have bound := delivery context inventory same
  have image : decode call = os := by
    apply injective
    simpa [decode,bytes,List.map_map,Function.comp_def] using bound.2.2.2.2.2.1
  unfold Correct
  rw [image]
  exact ⟨context,bound,k,kind,h,preservation passed⟩

theorem consistent {r os os' h h' k k' call}
    (a : accepts r os h k call) (b : accepts r os' h' k' call) :
    os = os' ∧ k = k' := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,matchesCall] at a b
  exact ⟨injective (a.1.1.2.2.symm.trans b.1.1.2.2),Option.some.inj (a.1.2.symm.trans b.1.2)⟩

theorem changed {r os h k a b} (pass : accepts r os h k a) (change : a ≠ b) :
    accepts r os h k b = false := by
  cases x : accepts r os h k b with
  | false => rfl
  | true =>
    simp only [accepts,Bool.and_eq_true] at pass x
    exact absurd (unique_call (delivery pass.1.1.1.1 pass.1.1.1.2 pass.1.1.2)
      (delivery x.1.1.1.1 x.1.1.1.2 x.1.1.2)) change

end ThorWhole
