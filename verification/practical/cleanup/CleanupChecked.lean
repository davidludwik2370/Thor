import CleanupReview

namespace Practical.Cleanup.Review
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Publication
open History.SourcePlace.Calls
variable {m : Machine}

def produces (p : Plan m) (q : Config m) (vs : List Value) (out : Return) :=
  ∃ c, p.output q vs = some c ∧ out = deliver c

variable {p : Plan m} {start last : Config m} {fuel : Nat} {xs : Safety.Trace}
    {i : Nat} {vs : List Value}

theorem safe (ok : check p start.1 fuel start []) :
    Vetting.Safe (fromStarts m (fun q => q = start)) := by
  refine ⟨⟨start,rfl⟩,?_⟩
  intro q seen reached site a r action
  have live : ∃ (n : Nat) (ds : Pure.Ledger), check p start.1 n q ds := by
    clear action
    induction reached with
    | start begin =>
      change _ = start at begin
      subst_vars
      exact ⟨_,_,ok⟩
    | next _ step _ ih =>
      obtain ⟨e,tried,_,_,rfl⟩ := step
      obtain ⟨n,ds,seen⟩ := ih
      obtain ⟨_,_,next,_,more⟩ := advance seen tried
      exact ⟨_,_,more⟩
  obtain ⟨_,_,seen⟩ := live
  obtain ⟨e,tried,_,op,_⟩ := action
  exact (advance seen tried).1 a op

theorem proper (ok : check p start.1 fuel start []) :
    Safety.Proper p.labels (fun q => q = start) := by
  refine ⟨safe ok,?_⟩
  rintro _ log q rfl ran e attempted
  obtain ⟨_,_,_,here⟩ := activation ok ran
  exact (advance here attempted).2.1

theorem returned (ok : check p start.1 fuel start [])
    (ran : Safety.Recorded p.labels start xs last)
    (done : perform m last.1 (m.next last.2 i) = .inl (.returned vs)) :
    ∃ c, p.output last vs = some c ∧ Functions.ReturnFrame start.1 (deliver c) ∧
      Safety.correct p.labels start last xs vs (deliver c) := by
  obtain ⟨auth,_,tracked,seen⟩ := activation ok ran
  obtain ⟨c,chosen,accepted⟩ := exit seen done
  have good := ready accepted
  exact ⟨c,chosen,good.restored,⟨Safety.segment ran,auth,_,tracked,good.paid⟩,
    equivalent good,inventory good⟩

theorem checked (ok : check p start.1 fuel start []) :
    Safety.Checked p.labels (fun q => q = start) (produces p) := by
  refine ⟨proper ok,?_⟩
  rintro _ log q rfl ran choice values done
  obtain ⟨c,found,_,correct⟩ := returned ok ran done
  refine ⟨⟨_,c,found,rfl⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  rw [found] at hd
  cases hd
  exact correct

-- A name is paid only by a real release (following any number of moves)
-- or an actual reachable result at the final exit of this very history.
theorem named (ok : check p start.1 fuel start [])
    (ran : Safety.Recorded p.labels start xs last)
    (done : perform m last.1 (m.next last.2 i) = .inl (.returned vs))
    {n r names rest site w} (atStep : xs.drop n = (r,names)::rest)
    (bound : (site,w) ∈ names) :
    Pure.Settlement.Fate (fun ref => ∃ path a, At last.1 vs path a ∧ origin a = ref)
      (origin w.base) (rest.map Prod.fst) := by
  obtain ⟨_,_,_,valid⟩ := returned ok ran done
  exact Pure.Settlement.functionExit valid atStep bound

-- The result still holds if a branch is observed only as a prefix,
-- including the instruction immediately before a trap.
theorem attempted (ok : check p start.1 fuel start [])
    (ran : Safety.Recorded p.labels start xs last) {e} (edge : Tried m last e) :
    (∀ a, e.access = some a → Vetting.legal last.1 a) ∧
    (∀ a ∈ p.labels.paths last e, a.current last.1) :=
  Safety.attempted (proper ok) rfl ran edge

end Practical.Cleanup.Review
