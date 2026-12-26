import ThorParsedDelivery
import ThorBoundary

/- Whole histories are observations. Execution contexts are arbitrary,
   including both depth indices. The target interpretation starts from
   the physical image, never the source session or parsed manifest. -/
namespace ThorParsedBehavior
open ThorParsedDelivery
open ThorFrontDiscovery (Image)
open ThorBoundary (Meaning Refines)
open ThorParsedPublication (Manifest physical)
open ThorInvokeHistory (History Stable Settles Diverges Completes)
open ThorCompositionPilot (World)
open ThorInvokePlan (Profile Call)
open ThorTyped (Key)
open ThorParsedHost (cold)
open ThorParsedInvocation (meaning execute)
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

abbrev Interface := Option (List (Key × Profile) × Call)
abbrev Machine := Meaning Image Request World Interface History

def api (pr : Option (ThorInvokeProgram.Program ThorHelperProgram.Op × Call)) : Interface :=
  pr.map fun (ds,c) => (ds.map fun (k,d) => (k,d.header.profile),c)

def source (rt : ThorHelperCode.Runtime) (lib : ThorValues.MathPow) : Machine where
  valid r img := (read r img).isSome
  api r img := api (read r img)
  permits _ _ _ := True
  observes r img w h :=
    meaning img r.root r.flags r.fuel r.limit r.options r.name rt lib w = some h

def target (rt : ThorHelperCode.Runtime) (lib : ThorValues.MathPow) : Machine where
  valid r disk := (arrived r disk).isSome
  api r disk := api (arrived r disk)
  permits _ _ _ := True
  observes r disk w h :=
    ThorParsedReadback.execute disk r.root r.flags r.fuel r.limit r.options r.name rt lib w = some h

def Exact (r : Request) (img disk : Image) (rt : ThorHelperCode.Runtime) (lib : ThorValues.MathPow) : Prop :=
  (source rt lib).valid r img ∧ Refines (source rt lib) (target rt lib) r img disk ∧
    ∀ w, ∃ t, (source rt lib).observes r img w t ∧ (target rt lib).observes r disk w t ∧
      Stable t ∧ (Diverges t ↔ ¬ ∃ x, Completes t x) ∧
      ∀ x, Settles t x → ∃ d, ∀ l n, t (d+l) (d+n) = x

theorem histories {r img h m} (ok : dispatch r img h = .delivered m) (rt lib w) :
    ThorParsedReadback.execute (physical img m.2) r.root r.flags r.fuel r.limit r.options r.name rt lib w =
      meaning img r.root r.flags r.fuel r.limit r.options r.name rt lib w := by
  obtain ⟨s,a,_,b⟩ := active ok
  rw [ThorParsedLink.replay] at a
  rw [ThorParsedReadback.execution b]
  simp only [meaning,ThorParsedInvocation.load,a]
  rfl

theorem project {r img h m} (ok : dispatch r img h = .delivered m) (rt lib) :
    Exact r img (physical img m.2) rt lib := by
  obtain ⟨v,eq,_⟩ := installed ok
  have both (w : World) : ∃ t, (source rt lib).observes r img w t ∧
      (target rt lib).observes r (physical img m.2) w t ∧
      Stable t ∧ (Diverges t ↔ ¬ ∃ x, Completes t x) ∧
      ∀ x, Settles t x → ∃ d, ∀ l n, t (d+l) (d+n) = x := by
    obtain ⟨⟨ds,c⟩,l⟩ := Option.isSome_iff_exists.mp v
    let t := ThorInvokeHistory.observe (ThorHelperProgram.source rt lib) lib ds c [] w
    have u : meaning img r.root r.flags r.fuel r.limit r.options r.name rt lib w = some t := by
      unfold ThorParsedDelivery.read at l
      rw [meaning,l]
      rfl
    have a := (ThorParsedInvocation.agreement img r.root r.flags r.fuel r.limit r.options h r.name rt lib w).trans u
    exact ⟨t,u,(histories ok rt lib w).trans u,(ThorParsedInvocation.allDepths a).2⟩
  refine ⟨v,⟨?_,?_,fun _ _ => trivial,?_,?_⟩,both⟩
  · show (arrived r (physical img m.2)).isSome
    rwa [eq]
  · exact congrArg api eq
  · intro w _
    obtain ⟨t,_,out,_⟩ := both w
    exact ⟨t,out⟩
  · intro w _ t ht
    exact (histories ok rt lib w).symm.trans ht

end ThorParsedBehavior
