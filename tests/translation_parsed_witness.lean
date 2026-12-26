import ThorParsedTotal
namespace DeliveryWitness
open ThorParsedDelivery
open ThorParsedHost (cold)
open ThorParsedLink (session)
open ThorParsedPublication (physical publish emit)
open ThorFrontDiscovery (Image Entry)
open ThorInput (word)
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2400

-- Replace two well-founded nested tree folds with a structural walk
-- only for kernel reduction. The equality is proved for arbitrary
-- nodes, all fuel values and all missing-node and visit functions.

namespace Traverse
open ThorParsedProgram (encode fold fusion)
open ThorOccurrenceProject (Node)
open ThorParsedPlan (Recipe)
open ThorParsedTree (expand)
open ThorParsedDemand (arrange Step)
set_option maxHeartbeats 4000000

def walk {α : Type} (miss : Nat → α) (node : Node → Recipe α → α) (ns : List Node) :
    Nat → Nat → α
  | 0,i => miss i
  | n+1,i => match ns[i]? with
    | none => miss i
    | some a => node a (ThorParsedPlan.plan a (a.children.map (walk miss node ns n)))

theorem fused {α : Type} (miss : Nat → α) (node : Node → Recipe α → α) (ns n i) :
    fold miss node (encode (expand ns n i)) = walk miss node ns n i := by
  induction n generalizing i with
  | zero => rw [expand,encode,fold,walk]
  | succ n ih =>
    rw [expand,walk]
    cases ns[i]? with
    | none => rw [encode,fold]
    | some a =>
      rw [encode,fusion,← ThorParsedPlan.natural,List.map_map]
      have same : fold miss node ∘ encode ∘ expand ns n = walk miss node ns n := funext ih
      simp only [List.map_map]
      exact congrArg (fun xs => node a (ThorParsedPlan.plan a xs)) (congrArg (fun f => a.children.map f) same)

def linear (c p o es) (slot : ThorParsedIndex.Unit) :=
  match slot.2.2 with
  | .inactive => some ThorStagePlan.Plan.skip
  | .parsed a =>
    let u := ThorParsedChecks.view c p slot.1 a
    (walk (fun i => ((i,fun _ => none) : Step))
      (fun n r => (n.site.2,arrange c p o es slot.1 u n r)) a.nodes a.nodes.length 0).2 {}
  | _ => none

theorem units : ThorParsedDemand.unitPlan = linear := by
  funext c p o es slot
  unfold ThorParsedDemand.unitPlan linear
  cases slot.2.2 <;> try rfl
  simp only [ThorParsedDemand.plan,ThorParsedProgram.atSite,ThorParsedTree.readTree,fused]

end Traverse

def files (r : Request) (img : Image) :=
  (publish img r.root r.flags r.fuel r.limit r.options cold).map fun m =>
    (physical img m.2).disk

def agree (r : Request) (img : Image) (disk : List Entry) :=
  let src := session true img r.root r.flags r.fuel r.limit r.options cold >>= fun s =>
    ThorParsedRecipe.plan s r.root r.name
  let dst := ThorParsedReadback.decode {img with disk,overlay := []}
    r.root r.flags r.fuel r.limit r.options r.name
  src.any fun p => decide (dst = some p)

theorem delivers {r img disk}
    (checked : ThorParsedReview.report img r.root r.flags = some .allow)
    (generated : files r img = some disk) (same : agree r img disk) :
    ∃ m, dispatch r img cold = .delivered m ∧ (physical img m.2).disk = disk ∧
      ∀ rt lib, ThorParsedBehavior.Exact r img (physical img m.2) rt lib := by
  obtain ⟨m,pub,h⟩ := Option.map_eq_some_iff.mp generated
  obtain ⟨s,a,b⟩ := Option.bind_eq_some_iff.mp pub
  subst disk
  have align : check r s img m := by
    simp only [agree,a] at same
    unfold ThorParsedDelivery.check ThorParsedReadback.align
    cases x : ThorParsedRecipe.plan s r.root r.name with
    | none => simp [x] at same
    | some p =>
      have target : ThorParsedReadback.decode (physical img m.2)
          r.root r.flags r.fuel r.limit r.options r.name = some p := by
        simp [x,physical] at same
        exact of_decide_eq_true same
      rw [target]
      simp
  have ok : dispatch r img cold = .delivered m := by simp [dispatch,checked,a,phase,b,align]
  exact ⟨m,ok,rfl,ThorParsedBehavior.project ok⟩

def opts : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def request : Request := ⟨"in",[],8,8,opts,"main"⟩
def minimal : Image := {disk := [⟨"in","a.thor",word "package main\nmain::proc(){x:>2}"⟩], system := "darwin",arch := "arm64"}
def expected : List Entry := [⟨"in","a.odin",word "package main\nmain::proc(){x:=2}"⟩]

theorem checked : ThorParsedReview.report minimal request.root request.flags = some .allow := by
  decide +kernel

theorem generated : files request minimal = some expected := by
  delta files
  delta ThorParsedPublication.publish
  delta ThorParsedLink.session
  delta ThorParsedDemand.build
  rewrite [Traverse.units]
  decide +kernel

theorem matched : agree request minimal expected := by
  delta agree
  delta ThorParsedReadback.decode
  delta ThorParsedLink.session
  delta ThorParsedDemand.build
  rewrite [Traverse.units]
  decide +kernel

theorem exampleDelivery : ∃ m, dispatch request minimal cold = .delivered m ∧
    (physical minimal m.2).disk = expected ∧
    ∀ rt lib, ThorParsedBehavior.Exact request minimal (physical minimal m.2) rt lib :=
  delivers checked generated matched
#print axioms exampleDelivery
end DeliveryWitness
