import CleanupFate
import CleanupInvariant

namespace Practical.Cleanup.Settlement
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Pure.Settlement
open Practical.Storage
variable {m : Machine} {locate : Resolve m} {q k : Config m} {xs : List Row}

theorem count_one {rs : List Ref} (distinct : rs.Nodup) {x} (mem : x ∈ rs) :
    rs.count x = 1 := by
  induction rs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨notin,left⟩ := List.nodup_cons.mp distinct
    by_cases same : x = y
    · subst y
      simp [List.count_eq_zero_of_not_mem notin]
    · have tail := (List.mem_cons.mp mem).resolve_left same
      rw [List.count_cons,beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih left tail

theorem actuallyReleased {rs a b} (hit : follow rs a = some (.released b)) :
    ∃ r ∈ rs, ∃ w, r.op = some (.release w) ∧ origin w.base = b := by
  induction rs generalizing a with
  | nil => simp [follow] at hit
  | cons r rs ih =>
    have tail {a'} (ok : follow rs a' = some (.released b)) :
        ∃ s ∈ r::rs, ∃ w, s.op = some (.release w) ∧ origin w.base = b := by
      obtain ⟨s,inside,rest⟩ := ih ok
      exact Exists.intro s (And.intro (List.mem_cons_of_mem r inside) rest)
    rw [follow] at hit
    split at hit
    · rename_i w eq
      split at hit
      · cases hit
        exact ⟨r,.head _,w,eq,by symm;assumption⟩
      · exact tail hit
    · split at hit
      · obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp hit
        exact tail after
      · exact tail hit
    · exact tail hit

open Publication
variable {p : Review.Plan m} {i : Nat} {vs : List Value} {log : Safety.Trace}

-- The alternatives are exclusive for a given binding (follow is a
-- function). An aliased owner has only one physical end, even if several
-- names incurred an obligation. The successful return identifies the
-- concrete occurrence in both the callee and caller.
theorem exactlyOnce {inv} (ok : Review.Closed p q inv) (fresh : Fresh q.1) (pos : 0 < q.1.next)
    (ran : Safety.Recorded p.labels q log k)
    (done : perform m k.1 (m.next k.2 i) = .inl (.returned vs))
    {n r names rest site w} (place : log.drop n = (r,names)::rest) (seen : (site,w) ∈ names) :
    let rows := rest.map Prod.fst
    let charges := endsOf (log.map Prod.fst)
    (∃ b, follow rows (origin w.base) = some (.released b) ∧ charges.count b = 1 ∧
      Trace.bytes k.1 b = none ∧ ∃ edge ∈ rows, ∃ u, edge.op = some (.release u) ∧
        origin u.base = b) ∨
    ∃ c l, p.output k vs = some c ∧ l ∈ c.links ∧
      follow rows (origin w.base) = some (.returned (origin l.sent.original.base)) ∧
      origin l.sent.original.base ∉ charges ∧
      At k.1 vs l.path l.sent.original.base ∧ At c.caller c.results l.path l.sent.published.base ∧
      Authority.CanEnd c.caller l.sent.published := by
  obtain ⟨ds,paid,here⟩ := Review.ledgerAt ok ok.begins ran
  obtain ⟨_,_,_,passes⟩ := ok.each _ _ here
  have accepted := passes i
  simp only [Review.test,done] at accepted
  have result : ∃ c, p.output k vs = some c ∧ accepts q.1 k.1 vs ds c := by
    cases choice : p.output k vs with
    | none => rw [choice] at accepted; contradiction
    | some c => rw [choice] at accepted; exact ⟨_,rfl,accepted⟩
  obtain ⟨c,selected,proof⟩ := result
  have good := ready (entry := q.1) (h := k.1) (vs := vs) (xs := ds) (c := c) proof
  obtain ⟨distinct,retiredAll⟩ := linear (Safety.segment ran) fresh pos
  rcases binding paid place seen with ⟨b,out,mem⟩|⟨b,out,owe⟩
  · have tail : rest.Sublist log := by
      have dropped := List.drop_sublist n log
      rw [place] at dropped
      exact ((List.Sublist.refl rest).cons _).trans dropped
    have inside := ((tail.map Prod.fst).filterMap retired).subset mem
    exact .inl ⟨b,out,count_one distinct inside,retiredAll _ inside,actuallyReleased out⟩
  · obtain ⟨x,member,base⟩ := good.paid.named _ owe
    obtain ⟨d,whereD,rfl⟩ := List.mem_map.mp member
    obtain ⟨l,inList,rfl⟩ := List.mem_map.mp whereD
    change origin l.sent.original.base = b at base
    subst b
    refine .inr ⟨c,l,selected,inList,out,?_,good.src l inList,good.dst l inList,good.clear l inList⟩
    intro spent
    have own := (good.paid.inside _ (List.mem_map_of_mem (f := Link.sent) inList)).2
    obtain ⟨v,read,_⟩ := own.2.2.2
    have gone := retiredAll _ spent
    simp [Trace.bytes,Practical.Storage.root_eq own,read] at gone

theorem aliases {r rs} {a b : Ref} (same : origin a = origin b) :
    follow (r::rs) (origin a) = follow (r::rs) (origin b) := by rw [same]

end Practical.Cleanup.Settlement
