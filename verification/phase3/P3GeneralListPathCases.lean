import P3GeneralListPaths
import P3GeneralListExitCases

/- The region represents a live inline descriptor. Its enclosing bytes
   test place identity and extent only. The typed descriptor store, not
   the byte array, describes the list. The history is a projection of
   ownership events, not a proof of the full control trace. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
open PartC Lifetime History Transfer.Tests
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def carrier := claim start.2 91 2 ⟨"caller",List.replicate 64 0,[]⟩
def empty : State := ⟨carrier.2,none,Space.vacant,[]⟩
def ptr := stamp empty.heap home here.2 ⟨⟨91,2,8⟩,40,true,none⟩
def src := stamp empty.heap (General.slot (Transfer.Tests.input,[]) false 3) [] start.1
def answer (b : Bool) : Agreement.Outcome :=
  ⟨other,4,General.slot (Transfer.Tests.input,[]) false 4,"ok",0,b⟩

def accept : State := ((attempt empty start.1 (some 53)).getD (false,empty)).2
def send : Row :=
  ⟨some other,empty.heap,some (.transfer start.1),Flow.reissue empty.heap start.1.base 7,[src]⟩

theorem ready : Incoming empty.heap empty.outer empty.rows src.allocation ∧
    Allowed empty (some 53) := by
  refine ⟨⟨Flow.endableIff.mp (by decide +kernel),by decide +kernel,by decide +kernel,
    by simp [Space.apart,empty],by simp [empty]⟩,by decide +kernel,?_⟩
  intro _ key _
  refine ⟨by simp [Space.Accessible,empty],?_,?_⟩
  · simp [Fresh,empty,carrier,start,claim,Literal.initial]
  · simp [freeOfLoans,empty,carrier,start,claim,Literal.initial]

theorem moving : Region ptr src empty accept [send] true := by
  refine ⟨rfl,rfl,by decide,rfl,⟨⟨"caller",List.replicate 64 0,[]⟩,?_,?_⟩,?_,by simp [empty],?_,?_,⟨⟨"caller",List.replicate 64 0,[]⟩,?_,?_⟩,?_⟩
  · rfl
  · decide +kernel
  · exact fun same => (by decide : (91 : Nat) ≠ 41) same.1
  · intro row mem bad
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨v,same,op⟩ := bad
    obtain rfl : v = start.1 := by simpa [send,eq_comm] using op
    exact (by decide : (41 : Nat) ≠ 91) same.1
  · unfold AccessPath.current; decide +kernel
  · rfl
  · decide +kernel
  · exact ⟨send,List.mem_singleton.mpr rfl,rfl⟩

theorem staying : Region ptr src empty empty [] false := by
  refine ⟨moving.mutable,moving.borrowed,moving.size,moving.valid,moving.live,
    moving.apart,moving.outside,?_,moving.valid,moving.live,?_⟩ <;>
    simp [preserved]

theorem exitsAgree (b : Bool) :
    ∃ p d dst x k trace,
      Packages.RowExample.atName "push" = some p ∧ Contracts.Rows.Checked p x d ∧
      x.value = some b ∧ d.destination = some dst ∧
      Agreement.requirement
        (project d.input dst src ptr empty k trace [] (some (answer b)))
        (Descriptor.input d.input src) d := by
  obtain ⟨p,d,dst,x,look,checked,target,test,value,flag,events,call⟩ := fixture b
  have named : ∀ t, d.clause.test = some t → ∃ o, some (answer b) = some o ∧
      o.name = t.name ∧ x.value = some o.value := by
    intro t e
    rw [test] at e
    cases e
    exact ⟨answer b,rfl,rfl,value⟩
  have live : empty.valid := initial _
  have physical : ∃ k trace, Sequence dst.binder src.allocation empty (x.actions d.input.binder) k ∧
      Region ptr src empty k trace (d.active (Contracts.Rows.outcome x)) := by
    rw [events,flag]
    cases b
    · exact ⟨empty,[],.next (r := none) ⟨ready.2.1,by simp⟩ (refused live rfl _) (.nil _),staying⟩
    · exact ⟨accept,[send],.next ready.2 rfl (.nil _),moving⟩
  obtain ⟨k,trace,steps,region⟩ := physical
  have readFirst := reread cells here live
  exact ⟨p,d,dst,x,k,trace,look,checked,value,target,
    (fromCall (a := src) (r := ptr) (later := []) checked call target readFirst rfl live
      ready.1 steps region named).2⟩

theorem falseEvidence :
    ¬Region ptr src empty accept [] true ∧
    ¬Region ptr src empty empty [send] false ∧
    ¬Agreement.matchesGuard (some (answer false)) (some ⟨"ok",true⟩) ∧
    ¬Agreement.matchesGuard (some (answer true)) (some ⟨"other",true⟩) := by
  refine ⟨fun r => ?_,fun r => ?_,?_,?_⟩
  · simpa using r.events
  · exact r.events send (List.mem_singleton.mpr rfl) ⟨start.1,⟨rfl,rfl⟩,Or.inr (Or.inl rfl)⟩
  · simp [Agreement.matchesGuard,answer]
  · simp [Agreement.matchesGuard,answer]

end Production.Standard.General.Resolved.Core.Transfer.Lists.Descriptor.Tests
