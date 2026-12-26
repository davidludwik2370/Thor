import P3Chain

/- Observable storage and worker behavior are questions about the two
   decoded programs. Their answers must agree on one execution, even if
   the source permits some freedom in choosing a schedule. -/
namespace Production.Execution
open PartC
set_option autoImplicit false

structure Same (src dst : Program) (t : Target) : Prop where
  publicNames : dst.abi = src.abi
  host : src.hostEffects t.hostTrace
  contexts : ∀ i, src.accepts i → dst.accepts i
  runs : ∀ i, src.accepts i → ∀ o, dst.behavior i o → src.behavior i (backMap t o)
  obligations : ∀ i, src.accepts i → ∀ o, src.requiredChoices i o →
    ∃ actual, dst.behavior i actual ∧ backMap t actual = o

variable {s : Interface} {p : Platform} {x : Input} {t : Target} {src dst : Program}

-- The forward implication checks the meaning of the high-level theorem.
-- The reverse direction allows each pass proof to use the operational
-- statement without taking any additional refinement law on trust.
theorem exactMeaning (read : s.source p x = .accepts src)
    (parsed : s.target p (imageOf t) = some dst) :
    Preserves s.raw s.odin p x t ↔ Same src dst t := by
  have a (i) : s.raw.permits p x i ↔ src.accepts i := by
    simp [Interface.raw,meaning,read,Reading.allows]
  have b (i) : s.odin.permits p t i ↔ dst.accepts i := by
    simp [Interface.odin,Interface.rawOdin,output,meaning,deliveredProgram,parsed,
      Reading.allows,Program.accepts]
  have left (i o) : s.raw.observes p x i o ↔ src.behavior i o := by
    simp [Interface.raw,meaning,read,Reading.allows]
  have right (i o) : s.odin.observes p t i o ↔ translated t (dst.behavior i) o := by
    simp [Interface.odin,Interface.rawOdin,output,meaning,deliveredProgram,parsed,
      translated,Reading.allows,Program.behavior]
  have req (i o) : s.raw.required p x i o ↔ src.requiredChoices i o := by
    simp [Interface.raw,meaning,read,Reading.allows]
  have out (i o) : s.odin.required p t i o ↔ translated t (dst.behavior i) o := by
    simp [Interface.odin,Interface.rawOdin,output,meaning,deliveredProgram,parsed,
      translated,Reading.allows]
  have env (h) : s.raw.host p x h ↔ src.hostEffects h := by
    simp [Interface.raw,meaning,read,Reading.allows]
  have trace (h) : s.odin.host p t h ↔ h = t.hostTrace := by
    simp [Interface.odin,Interface.rawOdin,output,meaning,deliveredProgram,parsed,Reading.allows]
  have abi : s.odin.api p t = s.raw.api p x ↔ dst.abi = src.abi := by
    simp [Interface.odin,Interface.rawOdin,output,Interface.raw,meaning,read,
      deliveredProgram,parsed,Reading.public]
  constructor
  · intro ref
    refine ⟨abi.mp ref.interface_eq, (env _).mp (ref.host _ ((trace _).mpr rfl)),?_,?_,?_⟩
    · exact fun i h => (b i).mp (ref.accepts i ((a i).mpr h))
    · exact fun i h o run => (left i _).mp (ref.allowed i ((a i).mpr h) _
        ((right i _).mpr ⟨o,run,rfl⟩))
    · exact fun i h o needed => (out i o).mp (ref.required i ((a i).mpr h) o ((req i o).mpr needed))
  · intro eq
    constructor
    · constructor
      · exact (imageAccepted ..).mpr ⟨_,parsed⟩
      · exact abi.mpr eq.publicNames
      · exact fun i h => (b i).mpr (eq.contexts i ((a i).mp h))
      · intro i h
        obtain ⟨o,run⟩ := acceptedRuns dst i (eq.contexts i ((a i).mp h))
        exact ⟨_,(right i _).mpr ⟨o,run,rfl⟩⟩
      · intro i h o run
        obtain ⟨actual,observed,rfl⟩ := (right i o).mp run
        exact (left i _).mpr (eq.runs i ((a i).mp h) _ observed)
    · exact fun i h o needed => (out i o).mpr (eq.obligations i ((a i).mp h) o ((req i o).mp needed))
    · intro h seen
      rw [(trace h).mp seen]
      exact (env _).mpr eq.host

-- Every arbitrary worker ID, returned allocation generation, owner, loan,
-- callback and pin comes from the same source execution. No event filter.
theorem storageAndWorkers (agree : Same src dst t) {i effects values shared}
    (allowed : src.accepts i)
    (observed : dst.behavior i (.finite effects (.returned values) shared)) :
    ∃ entry last, src.enter i = some entry ∧
      Steps (Eval.motion src.procedures) ⟨entry.initial,entry.body,[]⟩ effects last ∧
      Eval.motion src.procedures last (.halt (.returned values) shared) :=
  by
    obtain ⟨entry,eq,last,steps,done⟩ := agree.runs i allowed _ observed
    exact ⟨entry,last,eq,steps,done⟩

theorem oneSchedule (agree : Same src dst t) {i schedule}
    (allowed : src.accepts i) (observed : dst.behavior i (.infinite schedule)) :
    ∃ entry, ∃ run : Nat → Eval.State, src.enter i = some entry ∧ ∀ n,
      Steps (Eval.motion src.procedures) ⟨entry.initial,entry.body,[]⟩
        ((List.range n).map schedule) (run n) := by
  obtain ⟨entry,invoke,stream⟩ := agree.runs i allowed _ observed
  obtain ⟨run,all⟩ := coherentPrefixes (m := Eval.motion src.procedures)
    (q := ⟨entry.initial,entry.body,[]⟩) (out := schedule) stream
  exact ⟨entry,run,invoke,all⟩

theorem lostOutcome {i o} (allowed : src.accepts i) (must : src.requiredChoices i o)
    (gone : ∀ actual, dst.behavior i actual → backMap t actual ≠ o) : ¬Same src dst t := by
  intro agree
  obtain ⟨actual,ok,eq⟩ := agree.obligations i allowed o must
  exact gone actual ok eq

theorem changedReturn {i es vs after es' vs' after'} (permit : src.accepts i)
    (only : ∀ o, src.behavior i o → o = .finite es (.returned vs) after)
    (out : dst.behavior i (.finite es' (.returned vs') after'))
    (different : es' ≠ es ∨ vs' ≠ vs ∨ after' ≠ after) : ¬Same src dst t := by
  intro agree
  have same : Observation.finite es' (.returned vs') after' = .finite es (.returned vs) after :=
    only _ (agree.runs i permit _ out)
  cases same
  simp at different

theorem wrongOwner {i es vs after owners} (permit : src.accepts i)
    (only : ∀ o, src.behavior i o → o = .finite es (.returned vs) after)
    (out : dst.behavior i (.finite es (.returned vs) {after with owners := owners}))
    (different : owners ≠ after.owners) : ¬Same src dst t :=
  changedReturn permit only out (.inr (.inr (fun eq => different (congrArg Shared.owners eq))))

theorem workerOrder {i before after vs shared n act refs m op args} (permit : src.accepts i)
    (only : ∀ o, src.behavior i o → o = .finite
      (before ++ .worker n act refs :: .worker m op args :: after) (.returned vs) shared)
    (out : dst.behavior i (.finite
      (before ++ .worker m op args :: .worker n act refs :: after) (.returned vs) shared))
    (different : n ≠ m) : ¬Same src dst t := by
  refine changedReturn permit only out (.inl ?_)
  intro eq
  have both := List.append_cancel_left eq
  cases both
  exact different rfl

def Delivered (d : Development) :=
  ∀ a x src, d.compiler.allowed a x → d.contract.source a.platform x = .accepts src →
    ∃ y dst, d.boundary.native a x = .done y ∧
      d.contract.target a.platform (imageOf y) = some dst ∧ Same src dst y

theorem runtime {d : Development} (h : d.Correspondence) : Delivered d := by
  intro a x src allowed read
  have valid : d.compiler.source.valid a.platform x := by
    change (d.contract.source a.platform x).accepted
    rw [read]; trivial
  obtain ⟨_,_,y,_,_,_,_,_,produced,_,meaning⟩ := ordinaryRoute (d.branches h) allowed valid
  obtain ⟨dst,parsed⟩ := (imageAccepted d.contract a.platform y).mp meaning.valid
  exact ⟨y,dst,produced,parsed,(exactMeaning read parsed).mp
    ⟨meaning.toRefines,meaning.required,meaning.host⟩⟩

end Production.Execution
