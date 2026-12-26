import P3GeneralMixedHistory

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {p : Program} {q : Flow.Config (machine p)} {e : Flow.Move (machine p)}

-- All allocator outcomes have been enumerated at entry. A proof
-- about one of them cannot justify the prefix of another one.
def Remaining (p : Program) (q : Flow.Config (machine p)) : Prop :=
  ∃ base bs n log, q = Flow.outside (m := machine p) bs base ∧ walk p n base = some log

theorem sameNext {s} (stable : fixed s) (i : Nat) :
    (machine p).next s i = (machine p).next s 0 := by
  cases s with
  | choose => contradiction
  | caller => rfl
  | active r st => exact uniform stable i

def Ready (p : Program) (q : Flow.Config (machine p)) :=
  Flow.Entry (machine p) q ∨ Remaining p q

def Allowed (p : Program) (q : Flow.Config (machine p)) (e : Flow.Move (machine p)) :=
  (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
  current (row (routes p) q e) ∧ Remaining p e.after

theorem follows (rest : Remaining p q) (tried : Flow.Tried (machine p) q e) :
    Allowed p q e := by
  obtain ⟨base,bs,n,log,rfl,hit⟩ := rest
  obtain ⟨i,tried⟩ := tried
  cases n with
  | zero => contradiction
  | succ n =>
    rw [walk] at hit
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    have stable : fixed base.2 := by simpa [guard,failure] using ok
    rw [sameNext (p := p) (s := (Flow.outside (m := machine p) bs base).2) stable i] at tried
    change Flow.first (m := machine p) (Flow.outside bs base) = .inr e at tried
    rw [Flow.changeStep] at tried
    cases step : Flow.first (m := machine p) base with
    | inl stop => rw [step] at tried; contradiction
    | inr move =>
      rw [step] at tried hit
      cases tried
      obtain ⟨_,pass,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨more,ran,_⟩ := Option.bind_eq_some_iff.mp rest
      simp [guard,failure] at pass
      refine ⟨Flow.passesIff.mp ?_,Recorded.authorizedRow ?_,move.after,bs,n,more,rfl,ran⟩
      · change Flow.passes (Flow.outside (m := machine p) bs base).1 move.access
        have same : Flow.passes (Flow.outside (m := machine p) bs base).1 move.access =
            Flow.passes base.1 move.access := by
          unfold Flow.passes
          cases move.access with
          | none => rfl
          | some op => cases op <;> rfl
        exact same.trans pass.1
      · exact pass.2


def Covered (p : Program) :=
  p.plans ≠ [] ∧ ∀ code ∈ p.plans, ∃ n log, walk p n (beginAt p code) = some log

theorem anyNext (all : Covered p) (ready : Ready p q)
    (tried : Flow.Tried (machine p) q e) : Allowed p q e := by
  rcases ready with initial | later
  · obtain ⟨args,stdin,_,eq⟩ := initial
    change some ((⟨{Literal.initial with external := stdin},1⟩,Mode.choose) :
      Flow.Config (machine p)) = some q at eq
    cases eq
    obtain ⟨i,edge⟩ := tried
    change Flow.perform (machine p) _ (next p .choose i) = .inr e at edge
    cases plans : p.plans with
    | nil => exact (all.1 plans).elim
    | cons head tail =>
      let code := (head::tail)[i]?.getD head
      have member : code ∈ p.plans := by rw [plans]; exact Caller.chosen head tail i
      obtain ⟨n,trace,ok⟩ := all.2 code member
      simp only [next,plans,Flow.perform,Sum.inr.injEq] at edge
      cases edge
      refine ⟨by intro a eq; contradiction,?_,beginAt p code,stdin,n,trace,rfl,ok⟩
      simp [current,row,routes,accessed]
  · exact follows later tried

theorem proper (all : Covered p) :
    Safety.Proper (labels p) (Flow.Entry (machine p)) := by
  constructor
  · apply Vetting.byInvariant (inv := Ready p)
    refine ⟨⟨_,[],[],Flow.emptyInput,rfl⟩,fun _ entry => .inl entry,?_⟩
    rintro q valid site op r ⟨edge,tried,rfl,rfl,rfl⟩
    have ok := anyNext all valid tried
    exact ⟨ok.1,.inr ok.2.2⟩
  · intro q xs last initial steps e tried
    suffices advanced : Ready p last from (anyNext all advanced tried).2.1
    have begin : Ready p q := .inl initial
    clear initial tried e
    induction steps with
    | nil => exact begin
    | cons move _ _ ih => exact ih (.inr (anyNext all begin move).2.2)

end Production.Standard.General.History.SourcePlace.Calls.Mixed
