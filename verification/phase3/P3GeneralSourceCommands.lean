import P3GeneralSourceTiming

/- An answer directly from original bytes. Restore the invocation's
   settings outside the common project. A missing rule remains visible
   without supplying any alternate source plan for it. -/
namespace Production.Standard.General.Source.Raw.Commands
open PartC (Effect Input Platform)
open Compile
set_option autoImplicit false

noncomputable def outcome : Script → List Effect → Assessment
  | .gap,_ => .missing
  | .finish leaf,es => .decided (Sample.mk leaf es []).decision
  | .request pos job next,es =>
    match job.result with
    | none => .diverges
    | some z =>
      match Host.answer .value z.reason with
      | none => .decided (Flow.badJob pos z.reason)
      | some vs => outcome (next vs z.final) (es ++ z.effects)

noncomputable def read (p : Platform) (x : Input) (extra := 0) :=
  let w := Physical.effective x
  (ThorShipReads.run w (Origins.prepare p (Origins.request x))).map fun i =>
    (i.settings p,outcome (Audit.scriptFor p x i extra) [])

variable {env : Scope.Equipment} {p : Platform} {x y : Input} {i j : Origins.Prepared}

theorem actual (entry : Scope.Entry env p x i) (extra := 0) :
    read p x extra = some (i.settings p,outcome (Audit.scriptFor p x i extra) []) := by
  simp [read,entry.1]

theorem faithful (s : Script) (es : List Effect) :
    match outcome s es with
    | .missing => Audit.Needs s
    | .diverges => ∀ tail w, Flow.resolve w es (s.plan tail) = none
    | .decided d => ∀ tail w, Flow.resolve w es (s.plan tail) = some d := by
  induction s generalizing es with
  | gap => exact .gap
  | finish leaf => cases leaf <;> exact fun _ _ => rfl
  | request pos job next ih =>
    rw [outcome]
    cases hit : job.result with
    | none => exact fun _ _ => diverges ((Host.Process.diverges _).mp hit) _ _ _
    | some z =>
      cases status : Host.answer .value z.reason with
      | none => simp only [status]; exact fun _ _ => failure hit status _ _ _
      | some vs =>
        have later := ih vs z.final (es ++ z.effects)
        simp only [status]
        cases eq : outcome (next vs z.final) (es ++ z.effects) <;> rw [eq] at later
        · exact .after hit status later
        · exact fun r w => (delivers hit status r w es).trans (later r w)
        · exact fun r w => (delivers hit status r w es).trans (later r w)

theorem classification (entry : Scope.Entry env p x i) (extra := 0) :
    match outcome (Audit.scriptFor p x i extra) [] with
    | .missing => ¬Audit.Independent env p x extra
    | .diverges => ∀ rest, language env (Compile.extend rest extra) p x = none
    | .decided d => ∀ rest, language env (Compile.extend rest extra) p x = some (i.settings p,d) := by
  have h := faithful (Audit.scriptFor p x i extra) []
  cases eq : outcome (Audit.scriptFor p x i extra) [] <;> rw [eq] at h
  · exact Audit.distinguishes entry h
  · intro r
    unfold Audit.scriptFor at h
    rw [language,Flow.selected entry,Compile.agreement,h]; rfl
  · intro r
    unfold Audit.scriptFor at h
    rw [language,Flow.selected entry,Compile.agreement,h]; rfl

theorem missing (entry : Scope.Entry env p x i) (extra := 0) :
    read p x extra = some (i.settings p,.missing) ↔ ¬Audit.Independent env p x extra := by
  rw [actual entry extra]
  have h := classification entry extra
  cases eq : outcome (Audit.scriptFor p x i extra) [] <;> rw [eq] at h
  · exact iff_of_true rfl h
  all_goals
    have fixed : Audit.Independent env p x extra := fun a b => (h a).trans (h b).symm
    simp [fixed]

theorem finite (entry : Scope.Entry env p x i) (d : Decision) (extra := 0) :
    read p x extra = some (i.settings p,.decided d) ↔
    ∃ depth steps out, trial p x depth steps extra = some out ∧ out.decision = d := by
  letI : Nonempty Flow.Source := ⟨fun _ _ => .reject ⟨"","",("",0,0),[]⟩ []⟩
  rw [← Audit.decisionExactly entry _ extra,actual entry extra]
  have h := classification entry extra
  cases eq : outcome (Audit.scriptFor p x i extra) [] <;> rw [eq] at h
  · exact iff_of_false (by simp) fun fixed => h fun a b => (fixed a).trans (fixed b).symm
  · simp [h]
  · simp [h]

-- A finished source trial needs no additional evidence of coverage or
-- assumption about a continuation. This also applies to multi-package
-- requests and to failures before initialization. The converse still
-- uses an admitted request in finite above.
theorem concluded {depth steps extra sample}
    (hit : trial p x depth steps extra = some sample) :
    (read p x extra).map Prod.snd = some (.decided sample.decision) := by
  obtain ⟨src,ready,probe⟩ := Option.bind_eq_some_iff.mp hit
  have done := witnessed probe
  have result := faithful (Audit.scriptFor p x src extra) []
  simp only [read,ready,Option.map_some]
  cases eq : outcome (Audit.scriptFor p x src extra) [] <;> rw [eq] at result
  · exact absurd result (Audit.finished done)
  · have conflict := result (.reject ⟨"","",("",0,0),[]⟩ []) (Physical.effective x)
    rw [Audit.scriptFor,sound _ _ done] at conflict
    contradiction
  · have same := result (.reject ⟨"","",("",0,0),[]⟩ []) (Physical.effective x)
    rw [Audit.scriptFor,sound _ _ done] at same
    rw [Option.some.inj same]

theorem shared (left : Scope.Entry env p x i) (right : Scope.Entry env p y j)
    (same : Requests.Same i j) (world : Physical.effective x = Physical.effective y) (extra := 0) :
    (read p x extra).map Prod.snd = (read p y extra).map Prod.snd := by
  rw [actual left extra,actual right extra]
  have ready {k : Origins.Prepared} (a : Requests.executable k.command) :
      Requests.executable (Reviewed.canonical k).command := by
    simp only [Reviewed.canonical]
    split
    · simp only [Requests.executable,Bool.and_eq_true] at a
      exact a.2
    · exact a
  have equal := (Requests.normalize same.1).trans
    (same.2.2.trans (Requests.normalize same.2.1).symm)
  have keys : Requests.Same (Reviewed.canonical i) (Reviewed.canonical j) := by
    refine ⟨ready same.1,ready same.2.1,?_⟩
    simpa only [Requests.key,ready same.1,ready same.2.1,ite_true] using equal
  simp [Audit.scriptFor,world,Compile.common _ _ keys extra]

-- No externally chosen bounds enter this criterion. To close the
-- source term one must remove *all* missing cases in the domain.
theorem coverage :
    Audit.Covers env ↔
    ∀ p x i, Scope.Entry env p x i → read p x ≠ some (i.settings p,.missing) := by
  constructor
  · intro all host input src admitted miss
    exact (missing admitted).mp miss ((Audit.independentExactly admitted).mpr
      (all host input src admitted))
  · intro total host input src admitted
    apply (Audit.independentExactly admitted).mp
    exact Classical.byContradiction fun bad =>
      total host input src admitted ((missing admitted).mpr bad)

-- An independently reachable leaf supplies all of the observations.
-- In particular the caller cannot replace just the memory model.
theorem accepts {b} (entry : Scope.Entry env p x i) (extra := 0) :
    read p x extra = some (i.settings p,.decided (.valid b)) ↔
      ∃ depth steps out r, trial p x depth steps extra = some out ∧
        out.leaf = .executable r ∧ b = Flow.runtime r.runtime out.log := by
  rw [finite entry _ extra]
  constructor
  · rintro ⟨d,k,out,hit,same⟩
    cases e : out.leaf with
    | invalid => simp [Sample.decision,e] at same
    | executable r => exact ⟨d,k,out,r,hit,e,by simpa [Sample.decision,e] using same.symm⟩
  · rintro ⟨d,k,out,r,hit,e,rfl⟩
    exact ⟨d,k,out,hit,by simp [Sample.decision,e]⟩

theorem refuses {c cs} (entry : Scope.Entry env p x i) (extra := 0) :
    read p x extra = some (i.settings p,.decided (.invalid c cs)) ↔
      ∃ depth steps out, trial p x depth steps extra = some out ∧ out.leaf = .invalid c cs := by
  rw [finite entry _ extra]
  apply exists_congr
  intro d
  apply exists_congr
  intro k
  apply exists_congr
  intro out
  cases e : out.leaf <;> simp [Sample.decision,e]

theorem diverging (entry : Scope.Entry env p x i) (extra := 0) :
    read p x extra = some (i.settings p,.diverges) ↔
      ∀ r, Flow.Infinite (Physical.effective x) ((Audit.scriptFor p x i extra).plan r) := by
  rw [actual entry extra]
  have h := faithful (Audit.scriptFor p x i extra) []
  cases eq : outcome (Audit.scriptFor p x i extra) [] <;> rw [eq] at h
  · refine iff_of_false (by simp) fun every => ?_
    exact Audit.blocked (es := []) (w := Physical.effective x) (fun a b =>
      (Flow.onlyDivergence.mpr (every a)).trans (Flow.onlyDivergence.mpr (every b)).symm) h
  · exact iff_of_true rfl fun r => (Flow.onlyDivergence (es := [])).mp (h r _)
  · rename_i d
    refine iff_of_false (by simp) fun every => ?_
    have infinite := (Flow.onlyDivergence (es := [])).mpr (every (.reject ⟨"","",("",0,0),[]⟩ []))
    rw [h] at infinite
    contradiction

-- Carry a decision, refusal, divergence or a still missing rule to a
-- second ordinary command. Original settings never cross this boundary.
theorem transport {answer extra} (left : Scope.Entry env p x i) (right : Scope.Entry env p y j)
    (same : Requests.Same i j) (world : Physical.effective x = Physical.effective y)
    (haveIt : read p x extra = some (i.settings p,answer)) :
    read p y extra = some (j.settings p,answer) := by
  have eq := shared left right same world extra
  rw [haveIt,actual right extra] at eq
  simp only [Option.map_some,Option.some.injEq] at eq
  rw [actual right extra,eq]

theorem machine {b extra} (entry : Scope.Entry env p x i)
    (accepted : read p x extra = some (i.settings p,.decided (.valid b))) :
    ∃ depth steps out r, trial p x depth steps extra = some out ∧ out.leaf = .executable r ∧
      b.host out.log ∧ b.publicNames = r.publicNames ∧ b.memory = Flow.memory r.project.machine ∧
      ∀ ctx, (b.permits ctx ↔ (Flow.enter r.project.machine ctx).isSome) ∧
        ∀ q, Flow.enter r.project.machine ctx = some q →
        ∀ n obs, Flow.finish n q = some obs →
        b.must ctx (.finite obs.output obs.result obs.shared) ∧
        b.may ctx (.finite obs.output obs.result obs.shared) := by
  obtain ⟨depth,steps,out,r,hit,e,rfl⟩ := (accepts entry extra).mp accepted
  exact ⟨depth,steps,out,r,hit,e,rfl,rfl,rfl,fun _ =>
    ⟨Iff.rfl,fun _ enter _ _ done => Process.observed enter done out.log⟩⟩


end Production.Standard.General.Source.Raw.Commands
