import CleanupChecked

namespace Practical.Cleanup.Review
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Publication
open History.SourcePlace.Calls
variable {m : Machine}

theorem stable_state {initial h} (ok : stable initial h) : Functions.preserves initial h := by
  simp only [stable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨le,ext⟩,o⟩,t⟩ := ok
  refine ⟨le,ext,?_⟩
  intro a low
  exact ⟨(retained low _).symm.trans (congrArg (fun xs => List.lookup a xs) o),
         (retained low _).symm.trans (congrArg (fun xs => List.lookup a xs) t)⟩

theorem privacy {initial r} (ok : localEffect initial r) : Functions.privateStep initial r := by
  intro changes w used
  cases eq : r.op with
  | none => simp [accessed,eq] at used
  | some a =>
    cases a <;> simp [Agreement.modifies,eq] at changes <;>
      simp [accessed,eq] at used <;> subst w <;> simpa [localEffect,eq] using ok

-- A cut point may be visited arbitrarily often. It is the pair of
-- control state and account that must be inductive. An invariant may
-- neither hide an attempted operation nor omit a terminating successor.
structure Closed (p : Plan m) (start : Config m) (inv : Config m → Pure.Ledger → Prop) : Prop where
  begins : inv start []
  each : ∀ q ds, inv q ds → stable start.1 q.1 ∧
    ∃ more, (∀ t left, more t left = true → inv t left) ∧
      ∀ i, test p start.1 q ds more i

variable {p : Plan m} {start q : Config m} {inv : Config m → Pure.Ledger → Prop}
    {ds : Pure.Ledger}

theorem finite {n} (ok : check p start.1 n start []) :
    Closed p start (fun q ds => ∃ fuel, check p start.1 fuel q ds) := by
  refine ⟨⟨_,ok⟩,?_⟩
  rintro q left ⟨fuel,accepted⟩
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    exact ⟨(Bool.and_eq_true_iff.mp (show stable start.1 q.1 && _ from accepted)).1,
      check p start.1 fuel,fun _ _ yes => ⟨fuel,yes⟩,choices accepted⟩

theorem next_step (proof : Closed p start inv) (here : inv q ds)
    {e} (hit : Tried m q e) :
    (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
    current (event p q e).1 ∧ Functions.privateStep start.1 (event p q e).1 ∧
    ∃ ds', Pure.changes start.1 (event p q e).1 (event p q e).2 ds ds' ∧ inv e.after ds' := by
  obtain ⟨_,more,keep,passes⟩ := proof.each q ds here
  obtain ⟨i,hi⟩ := hit
  have passed := passes i
  simp only [test,hi,Bool.and_eq_true] at passed
  obtain ⟨⟨⟨pureStep,perm⟩,auth⟩,debit⟩ := passed
  refine ⟨passesIff.mp perm,History.Recorded.authorizedRow auth,privacy pureStep,?_⟩
  cases act : charge p start.1 q ds e with
  | none => rw [act] at debit; contradiction
  | some next =>
    rw [act] at debit
    exact ⟨next,Replay.recorded act,keep _ _ debit⟩

theorem histories (proof : Closed p start inv) (here : inv q ds)
    {xs t} (ran : Safety.Recorded p.labels q xs t) :
    authorized (xs.map Prod.fst) ∧ ∃ left, Pure.Tracked start.1 ds xs left ∧ inv t left := by
  induction ran generalizing ds with
  | nil => exact ⟨by simp [authorized],ds,.done _,here⟩
  | @cons q e xs t hit _ _ ih =>
    obtain ⟨_,auth,_,ds',change,more⟩ := next_step proof here hit
    obtain ⟨tail,last,tracked,rest⟩ := ih more
    refine ⟨?_,last,.more change tracked,rest⟩
    intro x seen
    rcases List.mem_cons.mp seen with rfl|later
    · exact auth
    · exact tail _ later

-- Recover the exact executable account even if there is no common
-- finite bound on the number of iterations before an exit.
theorem ledgerAt (proof : Closed p start inv) (here : inv q ds)
    {xs t} (ran : Safety.Recorded p.labels q xs t) :
    ∃ left, Replay.ledger start.1 ds xs = some left ∧ inv t left := by
  induction ran generalizing ds with
  | nil => exact ⟨_,rfl,here⟩
  | @cons q e xs t hit _ _ ih =>
    obtain ⟨_,_,keep,passes⟩ := proof.each q ds here
    obtain ⟨i,hi⟩ := hit
    have passed := passes i
    simp only [test,hi,Bool.and_eq_true] at passed
    cases act : charge p start.1 q ds e with
    | none => rw [act] at passed; simp at passed
    | some next =>
      rw [act] at passed
      obtain ⟨last,tail,done⟩ := ih (keep _ next passed.2)
      refine ⟨last,?_,done⟩
      rw [Replay.ledger]
      exact Option.bind_eq_some_iff.mpr ⟨_,act,tail⟩

theorem end_state (proof : Closed p start inv)
    {xs t} (ran : Safety.Recorded p.labels start xs t) {i vs}
    (done : perform m t.1 (m.next t.2 i) = .inl (.returned vs)) :
    ∃ c, p.output t vs = some c ∧ Functions.ReturnFrame start.1 (deliver c) ∧
      Safety.correct p.labels start t xs vs (deliver c) := by
  obtain ⟨auth,left,run,last⟩ := histories proof proof.begins ran
  obtain ⟨_,_,_,passed⟩ := proof.each _ _ last
  have pass := passed i
  simp only [test,done] at pass
  cases found : p.output t vs with
  | none => rw [found] at pass; contradiction
  | some c =>
    rw [found] at pass
    have yes := ready (entry := start.1) (h := t.1) (vs := vs) (xs := left) (c := c) pass
    exact ⟨_,rfl,yes.restored,⟨Safety.segment ran,auth,_,run,yes.paid⟩,equivalent yes,inventory yes⟩

def body (p : Plan m) (entry : Config m → Prop) : Functions.Body :=
  ⟨m,p.labels,entry,produces p⟩

-- One invariant per input. The input set must be inhabited, even if
-- every execution traps or loops. All choices at a state are checked.
theorem pureBody {entry : Config m → Prop} (present : ∃ q, entry q)
    (cover : ∀ q, entry q → ∃ inv, Closed p q inv) :
    Functions.PureBody (body p entry) := by
  have allowed : Vetting.Safe (fromStarts m entry) := by
    refine ⟨present,?_⟩
    intro q seen reached site a r action
    have live : ∃ start inv ds, Closed p start inv ∧ inv q ds := by
      clear action
      induction reached with
      | start begin =>
        obtain ⟨_,proof⟩ := cover _ begin
        exact ⟨_,_,_,proof,proof.begins⟩
      | next _ step _ ih =>
        obtain ⟨e,tried,_,_,rfl⟩ := step
        obtain ⟨_,_,_,proof,here⟩ := ih
        obtain ⟨_,_,_,_,_,more⟩ := next_step proof here tried
        exact ⟨_,_,_,proof,more⟩
    obtain ⟨_,_,_,proof,here⟩ := live
    obtain ⟨e,tried,_,op,_⟩ := action
    exact (next_step proof here tried).1 a op
  refine ⟨⟨⟨allowed,?_⟩,?_⟩,?_,?_⟩
  · intro q xs t base ran e hit
    obtain ⟨_,proof⟩ := cover _ base
    obtain ⟨_,_,_,last⟩ := histories proof proof.begins ran
    exact (next_step proof last hit).2.1
  · intro q xs t base ran i vs done
    obtain ⟨_,proof⟩ := cover _ base
    obtain ⟨c,found,_,valid⟩ := end_state proof ran done
    refine ⟨⟨_,c,found,rfl⟩,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    cases found.symm.trans hd
    exact valid
  · intro q xs t base ran
    obtain ⟨_,proof⟩ := cover _ base
    obtain ⟨_,_,_,last⟩ := histories proof proof.begins ran
    exact ⟨stable_state (proof.each _ _ last).1,fun _ hit => (next_step proof last hit).2.2.1⟩
  · rintro q xs t base ran i vs done _ ⟨c,chosen,rfl⟩
    obtain ⟨_,proof⟩ := cover _ base
    obtain ⟨d,found,frame,_⟩ := end_state proof ran done
    cases found.symm.trans chosen
    exact frame

end Practical.Cleanup.Review
