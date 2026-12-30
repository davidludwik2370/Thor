import VtSeparation

namespace Practical.Verdicts.Advisory
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Decision
open VetVerdict (Kind discharge fact Justified)

-- Optional cleanup refinement consumes observations from a single
-- completed run. A separate proof starts with its own history.
structure Claim where
  kind : Kind
  origin : Nat
  rest : List Nat

variable {meaning : Meaning} (r : Review meaning)

def dischargeAt (e : VetVerdict.Evidence) (c : Claim) :=
  verdict r == .safe &&
    discharge c.kind true ((c.origin :: c.rest).all e.covers) (fact e c.origin c.kind)

theorem current {e c} (ok : dischargeAt r e c) :
    Safe (memory (model r)) ∧ Justified e true c.kind c.origin c.rest := by
  obtain ⟨done,seen⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨allEntries r (beq_iff_eq.mp done),(VetVerdict.discharge_exact ..).mp seen⟩

theorem observed {e o tail} (ok : dischargeAt r e ⟨.owner,o,tail⟩) :
    (∀ i ∈ o :: tail, e.covers i) ∧ e.owners o ≠ [] ∧ ∀ b ∈ e.owners o, b = true :=
  (current r ok).2

theorem unseen {e : VetVerdict.Evidence} {o} (noneSeen : e.owners o = []) (tail) :
    ¬dischargeAt r e ⟨.owner,o,tail⟩ :=
  fun yes => (observed r yes).2.1 noneSeen

theorem outstanding {e : VetVerdict.Evidence} {o} (missed : false ∈ e.owners o) (tail) :
    ¬dischargeAt r e ⟨.owner,o,tail⟩ :=
  fun yes => Bool.false_ne_true ((observed r yes).2.2 _ missed)

-- Keep a concrete leak even if all optional review sites were visited.
structure Item where
  finding : Native.Finding
  claim : Option Claim

def keep (e : VetVerdict.Evidence) (item : Item) : Bool :=
  match item.finding,item.claim with
  | .possible,some ⟨.owner,o,tail⟩ => !dischargeAt r e ⟨.owner,o,tail⟩
  | .cleanupStop,some ⟨.budget,o,tail⟩ => !dischargeAt r e ⟨.budget,o,tail⟩
  | _,_ => true

def remaining (e : VetVerdict.Evidence) (xs : List Item) :=
  (xs.filter (keep r e)).map Item.finding

theorem definite {e xs c} (existsIssue : Item.mk .definite c ∈ xs) :
    Native.Finding.definite ∈ remaining r e xs :=
  List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨existsIssue,rfl⟩,rfl⟩

theorem budget {e o tail} (removed : keep r e ⟨.cleanupStop,some ⟨.budget,o,tail⟩⟩ = false) :
    (∀ i ∈ o :: tail, e.covers i) ∧ e.audited := by
  have ok : dischargeAt r e ⟨.budget,o,tail⟩ := by simpa only [keep,Bool.not_eq_false'] using removed
  exact (current r ok).2.2

theorem separated (e xs) :
    Sound (memory (model r)) (Report.render r (remaining r e xs)) (Report.status r) ∧
      (Report.render r (remaining r e xs)).verdict = (Report.render r []).verdict ∧
      (Report.render r (remaining r e xs)).trace = (Report.render r []).trace :=
  ⟨Report.sound r _,rfl,rfl⟩

end Practical.Verdicts.Advisory
