import VtQueue

namespace Practical.Verdicts.Search
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Probe Native Vetting.Replay
variable {m : Machine}

-- A start example must be obtained from the public argument and byte
-- interface. The executable search may claim closure only when the
-- examples span all distinct initial states. Infinite argument domains
-- can have a finite image, or use the separate region proof instead.
def points (m : Machine) (xs : List Path.Start) :=
  (xs.filterMap (Reach.beginAt m)).map fun q => (q,([] : List Site))

structure Enumeration (m : Machine) where
  examples : List Path.Start
  full : ∀ q, Entry m q → (q,[]) ∈ points m examples

theorem actual {xs} : valid (Task.roots (m := m) (points m xs)) := by
  intro p mem
  obtain ⟨q,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨s,_,ok⟩ := List.mem_filterMap.mp hit
  exact .start ⟨s.args,s.stdin,Path.admitIff.mp ok⟩

theorem entry {q hist xs} (hit : (q,hist) ∈ points m xs) : Entry m q := by
  obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
  cases eq
  obtain ⟨s,_,ok⟩ := List.mem_filterMap.mp mem
  exact ⟨_,_,Path.admitIff.mp ok⟩

structure Search (m : Machine) where
  plan : Plan m
  domain : Option (Enumeration m)
  steps : Nat
  samples : List Path.Start := []

def starts (s : Search m) := points m ((s.domain.map Enumeration.examples).getD s.samples)

-- A sample may expose a real fault even when it cannot cover the
-- input domain. Record the missing class of inputs as a blocked arm.
-- The split and the blocked arm both debit the same path budget.
def missing : Native.Reason := ("No complete input cover",none)
def result (s : Search m) :=
  if s.domain.isSome then Queue.review s.plan s.steps (starts s)
  else Queue.push .fork (Queue.push .blocked
    (Queue.run s.plan s.steps (pathLimit-2) [.roots (starts s)] (some missing)))

theorem present (s : Search m) : valid (Task.roots (m := m) (starts s)) := by
  exact actual

theorem queued (s : Search m) : Queue.present [Task.roots (m := m) (starts s)] := by
  simpa only [Queue.present,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] using present s

variable {s : Search m}

theorem log : visit 1 pathLimit false (result s).visits = some (result s).answer :=
  by
    unfold result
    split
    · exact Queue.exactVisits (present s)
    · exact Queue.replay (ts := [.roots (starts s)]) (fuel := pathLimit-2)
        (g := some missing) (p := s.plan) (n := s.steps) (queued s)

theorem reason (gap : (result s).answer = .unresolved) : (result s).reason.isSome :=
  by
    by_cases h : s.domain.isSome <;>
      simp only [result,h,↓reduceIte] at gap ⊢ <;> exact Queue.reason gap

theorem consequences : Queue.entails m (needed (Task.roots (m := m) (starts s)))
    (result s).answer := by
  unfold result
  split
  · exact Queue.lift (Queue.meaning (p := s.plan) (n := s.steps)
      (fuel := pathLimit) (g := none) (queued s)) (fun ok => ok _ (.head _))
  · exact Queue.lift (Queue.meaning (p := s.plan) (n := s.steps)
      (fuel := pathLimit-2) (g := some missing) (queued s)) (fun ok => ok _ (.head _))

theorem sampled (partialSet : s.domain = none) : (result s).answer ≠ .exhausted := by
  simp only [result,partialSet,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Queue.push]
  exact Queue.blocked _ _ _ _ _

theorem full (closed : (result s).answer = .exhausted) :
    (∃ q, Entry m q) ∧ ∀ q, Entry m q → Reach.entire m q := by
  have good := consequences (s := s)
  rw [closed] at good
  cases h : s.domain with
  | none => exact (sampled h closed).elim
  | some d =>
    have ne : starts s ≠ [] := by
      intro eq
      rw [result,h,eq] at closed
      contradiction
    unfold starts at ne good
    rw [h] at ne good
    obtain ⟨⟨q,b⟩,inside⟩ := List.exists_mem_of_ne_nil _
      (show points m d.examples ≠ [] from ne)
    exact ⟨⟨_,entry inside⟩,fun r hit => good _ (d.full r hit)⟩

theorem closed (done : (result s).answer = .exhausted) : Safe (memory m) :=
  Reach.safe (full done).1 (full done).2

theorem failed {tr} (hit : (result s).answer = .witnessed tr) :
    Failure (memory m) tr := by
  have ok := consequences (s := s)
  rw [hit] at ok
  exact ok

theorem noShortcut : (result s).answer ≠ .invariant := by
  intro eq
  have ok := consequences (s := s)
  rw [eq] at ok
  exact ok

end Practical.Verdicts.Search
