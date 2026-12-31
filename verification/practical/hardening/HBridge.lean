import HEdit

namespace Practical.Hardening.Bridge
open Practical.Hardening Practical.Hardening.Cache Practical.Hardening.Dispatch
open Practical.Hardening.Summary Practical.Hardening.Storage Practical.Hardening.Stage
open Practical.Calls.Targets (Eval)
set_option autoImplicit false

-- A successful edited request must report the graph and target records
-- of the *post-edit* world, even with arbitrarily old complete packets.
-- No agreement of the old and new analyses is a premise.
def Certified (c : Site) :=
  ∀ k, Eval c.env c.target (some k) →
    ∃ es, c.records k = some es ∧ es ≠ [] ∧ ∀ e ∈ es,
      (∀ s ∈ [e.start], Legal e.pending.reverse s) ∧
      e.result.map Option.isSome = c.shape ∧
      (∀ o, o < e.firstFresh → some o ∉ e.result) ∧
      (∀ o ∈ owners e.result, o < (finish e).next ∧ (finish e).live o) ∧
      (e.released ++ e.forwarded).Nodup ∧
      ∀ o, some o ∈ e.result ↔ o ∈ e.released ∨ o ∈ e.forwarded

theorem chosen {c : Site} (pass : siteOK c) :
    (∃ k, Eval c.env c.target (some k)) ∧ ¬ Eval c.env c.target none ∧ Certified c := by
  have detail := (characterise _ _ _ _).mp pass
  obtain ⟨v,ev⟩ := Practical.Calls.Targets.inhabited detail.1
  obtain ⟨k,_,eq,_⟩ := detail.2 v ev
  subst v
  refine ⟨⟨k,ev⟩,?_,?_⟩
  · intro impossible
    obtain ⟨_,_,bad,_⟩ := detail.2 _ impossible
    contradiction
  intro j sel
  obtain ⟨es,found,ne,guarantee⟩ := selected pass sel
  refine ⟨es,found,ne,?_⟩
  intro e mem
  obtain ⟨schedule,rest⟩ := guarantee e mem
  have ok := (deferred e.pending [e.start]).mpr (by simpa using schedule)
  exact ⟨(sequence _ _).mp ok,rest⟩

theorem afterEdit {p : Inputs} {init events slot key reply before dir name old xs now}
    (published : Edit.publish before dir name old xs = some now)
    (sorted : ThorPrintCuts.sorted 0 old.length (ThorPrintSplice.plan xs))
    (origin : ThorShipStore.Sound (program p) init)
    (done : resume (program p) init events slot key now = some reply) :
    now (.file dir name) = some (.data (Edit.descending old xs)) ∧
    ∃ graph sites, ThorShipReads.run now (p.graph key) = some graph ∧
      ThorShipReads.run now (p.sites key graph) = some sites ∧
      ∀ a, (reply.1 ∧ Reach graph.deps graph.roots a) ∨ (reply.2 ∧ (a ∈ graph.nodes ∨ Reach graph.deps graph.roots a)) →
        (∃ k, Eval (sites a).env (sites a).target (some k)) ∧
        ¬ Eval (sites a).env (sites a).target none ∧ Certified (sites a) := by
  obtain ⟨g,sites,first,second,localOK,mainOK⟩ := onHit origin done
  refine ⟨(Edit.current published sorted).2.1,g,sites,first,second,?_⟩
  intro a active
  apply chosen
  rcases active with ⟨pass,reach⟩|⟨pass,member⟩
  · exact localOK pass a reach
  · exact mainOK pass a member

end Practical.Hardening.Bridge
