import P3GeneralContexts
import P3GeneralDispatch
import P3GeneralPublication

/- Once discovery and elaboration have supplied entry bodies and
   specialized jobs, follow the same schedule for all ordinary commands.
   Each continuation sees the exact host reply, including the heap. -/
namespace Production.Standard.General.Source.Sequence
open PartC
set_option autoImplicit false
variable {α : Type}

structure Config where
  mode : Staging.Mode
  debug : Bool

structure Job where
  active : Bool
  need : Staging.Need
  facts : Staging.Call
  site : Site
  process : Host.Process

def policy (cfg : Config) (j : Job) :=
  Staging.schedule cfg.mode cfg.debug j.active j.need j.facts

-- The runtime entry domain spans every permitted initial context.
-- The check of readiness is independent of command success.
structure Runtime (α : Type) where
  rules : Rules α
  domain : Context → Prop
  bodies : Entries α
  ready : Prepared rules domain bodies
  project : Control.Project α
  api : Public
  must : Context → Observation → Prop

def selected (rt : Runtime α) := selectAll rt.project rt.rules rt.bodies
def evaluated (rt : Runtime α) := evaluateAll rt.project rt.bodies
def semantics (rt : Runtime α) (es : List Effect) :=
  Flow.behavior (evaluated rt).machine rt.api rt.must es

inductive Steps (α : Type) where
  | done (rt : Runtime α)
  | invalid (cause : Cause) (rest : List Cause)
  | stage (j : Job) (inactive runtime : Steps α) (next : List Value → Shared → Steps α)

-- There is one selected profile for the whole computation. Host
-- execution can select further work via its dependent continuation.
def plan (cfg : Config) : Steps α → Flow.Plan
  | .done rt => (selected rt).plan rt.api rt.must
  | .invalid cause rest => .reject cause rest
  | .stage j off keep next =>
    schedule (policy cfg j) j.site j.process (plan cfg off) (plan cfg keep)
      (fun vs shared => plan cfg (next vs shared))

inductive Result (α : Type) where
  | ready (rt : Runtime α) (log : List Effect)
  | error (cause : Cause) (rest : List Cause)
  | diverges

def decision : Result α → Option Decision
  | .ready rt log => some (.valid (semantics rt log))
  | .error cause rest => some (.invalid cause rest)
  | .diverges => none

-- Independent source interpretation of the job sequence. In particular
-- the failure of a selected optional job cannot choose the runtime arm.
noncomputable def finish (cfg : Config) : Steps α → List Effect → Result α
  | .done rt, es => .ready rt es
  | .invalid why related, _ => .error why related
  | .stage j off keep next, es =>
    match policy cfg j with
    | .omit => finish cfg off es
    | .retain => finish cfg keep es
    | .reject => .error ⟨"check","phase-run",j.site,[]⟩ []
    | .execute d =>
      match Host.Process.result j.process with
      | none => .diverges
      | some z =>
        match Host.answer d z.reason with
        | none => .error (Host.jobCause j.site z.reason) []
        | some vs => finish cfg (next vs z.final) (es ++ z.effects)

theorem agrees (cfg : Config) (s : Steps α) (w es) :
    Flow.resolve w es (plan cfg s) = decision (finish cfg s es) := by
  induction s generalizing es with
  | done rt =>
    exact (commands rt.ready rt.project rt.api rt.must w es).1
  | invalid => rfl
  | stage j off keep next left right cont =>
    rw [plan,finish]
    cases policy cfg j with
    | «omit» => exact left es
    | retain => exact right es
    | reject => rfl
    | execute d =>
      simp only [schedule,Flow.resolve]
      cases Host.Process.result j.process with
      | none => rfl
      | some z =>
        simp only
        cases Host.answer d z.reason with
        | none => rfl
        | some vs => exact cont vs z.final _

theorem divergent (cfg : Config) (s : Steps α) (w es) :
    Flow.Infinite w (plan cfg s) ↔ finish cfg s es = .diverges := by
  rw [← Flow.onlyDivergence (es := es),agrees]
  cases finish cfg s es <;> simp [decision]

variable {cfg : Config} {s : Steps α} {es : List Effect} {b : Behavior} {w : ThorShipReads.World}

theorem common (yes : Flow.resolve w es (plan cfg s) = some (.valid b)) :
    ∃ rt log, finish cfg s es = .ready rt log ∧
      b = semantics rt log ∧ (∀ xs, b.host xs ↔ xs = log) ∧
      b.memory = Flow.memory (selected rt).machine ∧
      ∀ c, (selected rt).entry c = none ↔ ¬rt.domain c := by
  rw [agrees] at yes
  cases got : finish cfg s es with
  | ready rt log =>
    rw [got] at yes
    cases Option.some.inj yes
    refine ⟨rt,log,rfl,rfl,fun _ => Iff.rfl,?_,total rt.ready rt.project⟩
    exact (commands rt.ready rt.project rt.api rt.must w log).2
  | error | diverges => simp [got,decision] at yes

theorem verdict (yes : Flow.resolve w es (plan cfg s) = some (.valid b))
    (report : Native.Report) (code : Int) :
    ∃ rt log, finish cfg s es = .ready rt log ∧
      (Vetting.Sound b.memory report code ↔
       Vetting.Sound (Flow.memory (selected rt).machine) report code) := by
  obtain ⟨rt,log,done,_,_,same,_⟩ := common yes
  exact ⟨rt,log,done,by rw [same]⟩

-- A non-optional, active check cannot turn an ineligible job into
-- retained runtime code. The premise can be discharged by cannotStage
-- for a transitive effect of a reassigned callback.
theorem mandatory {j : Job} (live : j.active) (required : j.need ≠ .optional)
    (denied : ∀ d, policy cfg j ≠ .execute d) (off keep : Steps α) (next es) :
    finish cfg (.stage j off keep next) es =
      .error ⟨"check","phase-run",j.site,[]⟩ [] := by
  have rule : policy cfg j = .reject := by
    have casesOf : policy cfg j = .reject ∨ ∃ d, policy cfg j = .execute d := by
      have no : (j.need == .optional) = false := beq_eq_false_iff_ne.mpr required
      simp only [policy,Staging.schedule,live,no,Bool.not_true,Bool.false_eq_true,ite_false]
      split
      · exact .inr ⟨_,rfl⟩
      · exact .inl rfl
    exact casesOf.resolve_right (fun ⟨d,e⟩ => denied d e)
  rw [finish,rule]

-- Relate a value job to one materialization of its delivered tree.
-- The host heap used for traversal is the actual final host state.
theorem value {j : Job} (exec : policy cfg j = .execute .value)
    {v : Staging.Image} {src h k : Heap} {m out log}
    (ran : Host.Process.result j.process = some ⟨log,.returned [v.value],src.shared⟩)
    (copy : Staging.Publication.Materialized src h k v m out)
    (off keep : Steps α) (next es) :
    finish cfg (.stage j off keep next) es = finish cfg (next [v.value] src.shared) (es ++ log) ∧
    ∀ p a, Safety.At k [out] p a →
      (∃ w : Window, w.base = a ∧ w.owns k.shared ∧ h.next ≤ a.generation) ∧
      ∃ original, Safety.At src [v.value] p original ∧ a = Standard.Graph.moved m original := by
  constructor
  · rw [finish,exec]
    simp [ran,Host.answer]
  · exact fun _ _ edge => ⟨Staging.Publication.owner copy edge,
      Staging.Publication.backward copy.image copy.movedCells edge⟩

theorem fromTrace (yes : Flow.resolve w es (plan cfg s) = some (.valid b))
    {rt log} (ended : finish cfg s es = .ready rt log)
    {trace} (reached : Vetting.Failure (Flow.memory (selected rt).machine) trace)
    {report : Native.Report} (said : report.verdict = .safe) (status : Int) :
    ¬Vetting.Sound b.memory report status := by
  obtain ⟨other,log',done,same⟩ := verdict yes report status
  cases ended.symm.trans done
  intro good
  have checked := same.mp good
  rw [Vetting.Sound,said] at checked
  exact Vetting.incompatible checked.2.2.2 reached

end Production.Standard.General.Source.Sequence
