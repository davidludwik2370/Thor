import P3GeneralSourceCommands

/- Several instantiations of one span can require separate decisions.
   Quantify over finite derivations instead of bounding them by spans.
   Extending a search may fill a gap, but cannot change a single earlier
   request, switch to another process, or change a completed answer. -/
namespace Production.Standard.General.Source.Raw.ArgumentDepth
open PartC (Platform Input Effect)
open Compile
set_option autoImplicit false

inductive Extends : Script → Script → Prop where
  | same (s) : Extends s s
  | gap (s) : Extends .gap s
  | request {p job f g} (later : ∀ vs h, Extends (f vs h) (g vs h)) :
      Extends (.request p job f) (.request p job g)

private theorem settleMore {s cmd} (rs : Body.Rows s cmd) {a b : Saved → Script}
    (more : ∀ v, Extends (a v) (b v)) (n jobs saved) :
    Extends (settle rs a n jobs saved) (settle rs b n jobs saved) := by
  induction n generalizing jobs saved with
  | zero =>
    cases jobs
    · exact more _
    · exact .same _
  | succ n ih =>
    cases jobs with
    | nil => exact more _
    | cons j js =>
      rw [settle,settle]
      split
      · exact .same _
      dsimp only
      split
      · exact .same _
      · exact ih _ _
      split
      · exact .same _
      · split
        · exact .same _
        apply Extends.request
        intro vs h
        split
        · exact ih _ _
        · exact .same _
      · exact .same _

private theorem resumeMore {s cmd} (rs : Body.Rows s cmd) {a b : Saved → Script}
    (more : ∀ v, Extends (a v) (b v)) (jobs saved) :
    Extends (resume rs a jobs saved) (resume rs b jobs saved) :=
  settleMore rs more _ _ _

abbrev Finish := Universe → Saved → Script

private theorem advanceMore (c w saved) {a b : Finish}
    (more : ∀ s v, Extends (a s v) (b s v)) :
    Extends (Arguments.advance c w saved a) (Arguments.advance c w saved b) := by
  unfold Arguments.advance
  split
  · exact .same _
  apply resumeMore
  intro done
  dsimp only
  split
  · exact more _ _
  · exact .same _

theorem completes (i n k s v) :
    Extends (Initial.complete i n s v) (Initial.complete i (n+k) s v) := by
  induction n generalizing s v with
  | zero =>
    by_cases empty : Initial.runtime i s v = .gap
    · rw [Initial.complete.eq_def]
      dsimp only
      rw [empty]
      exact .gap _
    rw [Initial.unchanged empty,Initial.unchanged empty]
    exact .same _
  | succ n ih =>
    rw [Nat.succ_add,Initial.complete.eq_def,Initial.complete.eq_def i (n+k+1)]
    dsimp only
    split
    · split
      · exact advanceMore _ _ _ ih
      · exact .same _
    · exact .same _

private theorem issueMore {s cmd} (p : Initial.Pending s cmd) (base saved) {a b : Finish}
    (more : ∀ u v, Extends (a u v) (b u v)) :
    Extends (Initial.issue p base saved a) (Initial.issue p base saved b) := by
  unfold Initial.issue
  split
  · exact .same _
  · apply resumeMore
    intro done
    split
    · exact .same _
    apply Extends.request
    intro vs h
    split
    · exact .same _
    · exact more _ _
  · exact .same _

private theorem refineMore (cmd rs) {a b : Finish}
    (more : ∀ u v, Extends (a u v) (b u v)) (n s history saved) :
    Extends (Initial.refine cmd rs a n s history saved)
      (Initial.refine cmd rs b n s history saved) := by
  induction n generalizing s history saved with
  | zero =>
    rw [Initial.refine.eq_def,Initial.refine.eq_def cmd rs b]
    dsimp only
    repeat' first | exact Extends.same _ | apply more | split
  | succ n ih =>
    rw [Initial.refine.eq_def,Initial.refine.eq_def cmd rs b]
    dsimp only
    repeat' first | exact Extends.same _ | apply more | apply ih | apply issueMore | intro _ | split

theorem start (i s n k) :
    Extends (Initial.start i s n) (Initial.start i s (n+k)) := by
  unfold Initial.start
  simp only [← Nat.add_assoc]
  repeat' first | exact Extends.same _ | apply completes | apply refineMore | intro _ | split

theorem monitor {s t} (more : Extends s t) (service ns n) :
    Extends (Deadline.monitor service ns n s) (Deadline.monitor service ns n t) := by
  induction more generalizing n with
  | same => exact .same _
  | gap => exact .gap _
  | request _ ih =>
    rw [Deadline.monitor,Deadline.monitor]
    split
    · exact .request fun vs h => ih vs h _
    · exact .same _

theorem deadline {s t} (more : Extends s t) (p cmd) :
    Extends (Deadline.apply p cmd s) (Deadline.apply p cmd t) := by
  unfold Deadline.apply
  split
  · exact .same _
  · exact more
  · exact monitor more _ _ _

theorem stable {s t} (more : Extends s t) (es : List Effect)
    (known : Commands.outcome s es ≠ .missing) :
    Commands.outcome t es = Commands.outcome s es := by
  induction more generalizing es with
  | same => rfl
  | gap => exact (known rfl).elim
  | request _ ih =>
    rw [Commands.outcome] at known
    rw [Commands.outcome,Commands.outcome]
    split <;> try rfl
    next hit =>
      rw [hit] at known
      split <;> try rfl
      next answer =>
        simp only [answer] at known
        exact ih _ _ _ known

-- Discovery, selection, the deadline and the incoming request are
-- fixed. The witness only counts resumptions during elaboration.
theorem longer (p x i n k) :
    Extends (Audit.scriptFor p x i n) (Audit.scriptFor p x i (n+k)) := by
  unfold Audit.scriptFor source
  split
  · unfold interpret
    split
    · exact deadline (start _ _ _ _) _ _
    · exact .same _
  · exact .same _

-- The witness counts extra resumptions, never changes the source or
-- command and supplies no values, graph, or fallback. In particular an
-- exhausted derivation cannot be used as evidence for a rejection.
def Derives (p : Platform) (x : Input) (r : Production.Options × Assessment) : Prop :=
  r.2 ≠ .missing ∧ ∃ n, Commands.read p x n = some r

theorem persists {p x n r} (ok : Commands.read p x n = some r) (known : r.2 ≠ .missing) (k) :
    Commands.read p x (n+k) = some r := by
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold Commands.read
  simp only [h,Option.map_some,stable (longer p x i n k) [] known]

theorem unique {p x r t} (a : Derives p x r) (b : Derives p x t) : r = t := by
  obtain ⟨ha,n,src⟩ := a
  obtain ⟨hb,k,other⟩ := b
  have left := persists src ha k
  have right := persists other hb n
  rw [Nat.add_comm k n] at right
  exact Option.some.inj (left.symm.trans right)

theorem checked {p x r} (ok : Commands.read p x = some r) (known : r.2 ≠ .missing) :
    Derives p x r := ⟨known,0,ok⟩

variable {env : Scope.Equipment} {p : Platform} {x y : Input} {i j : Origins.Prepared}

theorem witnessed (entry : Scope.Entry env p x i) (d : Decision) :
    Derives p x (i.settings p,.decided d) ↔
      ∃ n depth steps out, trial p x depth steps n = some out ∧ out.decision = d := by
  simp only [Derives,ne_eq,reduceCtorEq,not_false_eq_true,true_and]
  exact exists_congr fun n => Commands.finite entry d n

-- No global budget is required. An input is settled exactly when
-- some depth makes every continuation for missing rules irrelevant.
theorem covered (entry : Scope.Entry env p x i) :
    (∃ r, Derives p x r) ↔ ∃ n, Audit.Independent env p x n := by
  constructor
  · rintro ⟨r,known,n,hit⟩
    refine ⟨n, Classical.byContradiction fun hole => ?_⟩
    have same := Option.some.inj (hit.symm.trans ((Commands.missing entry n).mpr hole))
    exact known (congrArg Prod.snd same)
  · rintro ⟨n,done⟩
    refine ⟨_,?_,n,Commands.actual entry n⟩
    intro miss
    apply ((Commands.missing entry n).mp _) done
    rw [Commands.actual entry n]
    exact congrArg some (congrArg (Prod.mk _) miss)

theorem transport {answer} (left : Scope.Entry env p x i) (right : Scope.Entry env p y j)
    (same : Requests.Same i j) (world : Physical.effective x = Physical.effective y)
    (h : Derives p x (i.settings p,answer)) :
    Derives p y (j.settings p,answer) := by
  obtain ⟨ok,n,hit⟩ := h
  exact ⟨ok,n,Commands.transport left right same world hit⟩

end Production.Standard.General.Source.Raw.ArgumentDepth
