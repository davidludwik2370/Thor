import CleanupPaths
import P3GeneralFunctions

namespace Practical.Cleanup.Publication
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false

-- Compare the actual post-promotion heap with the caller's original
-- tables. Fresh keys are listed in delivery order for this certificate.
def old {α} (n : Nat) (xs : List (Ref × α)) :=
  xs.filter (fun e => decide (e.1.generation < n))

def frame (entry : Heap) (out : Return) :=
  let h := out.caller
  let n := entry.next
  let bs := out.owners.map fun d => d.published.base
  decide (n ≤ h.next) && h.shared.external == entry.shared.external &&
  old n h.shared.objects == entry.shared.objects &&
  old n h.shared.owners == entry.shared.owners &&
  h.shared.objects.all (fun pair => decide (pair.1.generation < h.next)) &&
  h.shared.loans == entry.shared.loans && h.shared.pins == entry.shared.pins &&
  h.shared.callbacks == entry.shared.callbacks &&
  Functions.added n h.shared.objects == bs && Functions.added n h.shared.owners == bs

theorem retained {α : Type} {r : Ref} {n : Nat} (earlier : r.generation < n)
    (xs : List (Ref × α)) : (old n xs).lookup r = xs.lookup r := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨a,v⟩ := pair
    by_cases matchKey : r = a
    · subst a
      simp [old,earlier]
    · have ne := beq_eq_false_iff_ne.mpr matchKey
      by_cases before : a.generation < n <;> simp [old,before,List.lookup_cons,ne] at ih ⊢ <;> exact ih

theorem restore {h out} (ok : frame h out) : Functions.ReturnFrame h out := by
  simp only [frame,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨le,ext⟩,o⟩,t⟩,good⟩,loans⟩,pins⟩,cb⟩,objects⟩,tickets⟩ := ok
  refine ⟨⟨le,ext,?_⟩,good,loans,pins,cb,objects ▸ List.Perm.refl _,tickets ▸ List.Perm.refl _⟩
  intro a low
  exact ⟨(retained low _).symm.trans (congrArg (fun xs => List.lookup a xs) o),
         (retained low _).symm.trans (congrArg (fun xs => List.lookup a xs) t)⟩

structure Proposal where
  links : Links
  caller : Heap
  results : List Value

def deliver (c : Proposal) : Return := ⟨c.caller,c.links.map Link.sent,c.results⟩

def validOwner (entry h : Heap) (w : Window) :=
  decide (entry.next ≤ w.base.generation) && Standard.Flow.endable h w

theorem valid {entry h w} (ok : validOwner entry h w) :
    Pure.sourceOwner entry h w ∧ Authority.CanEnd h w := by
  simp only [validOwner,Bool.and_eq_true,decide_eq_true_eq,Standard.Flow.endableIff] at ok
  exact ⟨⟨ok.1,ok.2.1⟩,ok.2⟩

def settles (xs : Pure.Ledger) (ls : Links) :=
  xs.all fun debt => ls.any fun l => origin l.sent.original.base == debt.generation

def verified (entry h : Heap) (vs : List Value) (c : Proposal) (l : Link) :=
  validOwner entry h l.sent.original && validOwner entry c.caller l.sent.published &&
    lookup h vs l.path == some l.sent.original.base &&
    lookup c.caller c.results l.path == some l.sent.published.base &&
    node h c.caller c.links l

def accepts (entry h : Heap) (vs : List Value) (xs : Pure.Ledger) (c : Proposal) :=
  frame entry (deliver c) && settles xs c.links &&
    decide (((deliver c).owners.map fun d => origin d.published.base).Nodup) &&
    zipCheck (roots c.links) 0 vs c.results && c.links.all (verified entry h vs c)

structure Ready (entry h : Heap) (vs : List Value) (xs : Pure.Ledger) (c : Proposal) : Prop where
  restored : Functions.ReturnFrame entry (deliver c)
  paid : Pure.Valid entry h c.caller xs (deliver c).owners
  start : zipCheck (roots c.links) 0 vs c.results
  deep : ∀ l ∈ c.links, node h c.caller c.links l
  src : ∀ l ∈ c.links, At h vs l.path l.sent.original.base
  dst : ∀ l ∈ c.links, At c.caller c.results l.path l.sent.published.base
  clear : ∀ l ∈ c.links, Authority.CanEnd c.caller l.sent.published

theorem ready {entry h vs xs c} (ok : accepts entry h vs xs c) : Ready entry h vs xs c := by
  simp only [accepts,settles,verified,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨oldFrame,paid⟩,apart⟩,starts⟩,each⟩ := ok
  refine ⟨restore oldFrame,⟨?_,?_,?_,apart⟩,starts,fun l m => (each l m).2,
    fun l m => reaches (each l m).1.1.2,fun l m => reaches (each l m).1.2,
    fun l m => (valid (each l m).1.1.1.2).2⟩
  · intro d mem
    obtain ⟨l,inside,same⟩ := paid d mem
    exact ⟨l.sent.original,List.mem_map_of_mem (f := Pure.Delivery.original)
      (List.mem_map_of_mem (f := Link.sent) inside),same⟩
  · intro d seen
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp seen
    exact (valid (each l mem).1.1.1.1).1
  · intro d seen
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp seen
    exact (valid (each l mem).1.1.1.2).1

end Practical.Cleanup.Publication
