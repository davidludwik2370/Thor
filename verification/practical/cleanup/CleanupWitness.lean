import CleanupSettlement
import CleanupEmit

namespace Practical.Cleanup.Witness
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Publication

-- A single observed branch is useful evidence of reachability. It is
-- never used as the certificate for the unobserved branches.
variable {m : Machine}

structure Result (m : Machine) where
  log : Safety.Trace
  last : Config m
  vs : List Value

def run (p : Review.Plan m) (pick : m.Control → Nat) : Nat → Config m → Option (Result m)
  | 0,_ => none
  | n+1,q =>
    match perform m q.1 (m.next q.2 (pick q.2)) with
    | .inl (.returned vs) => some ⟨[],q,vs⟩
    | .inl _ => none
    | .inr e =>
      if passes q.1 e.access then
        (run p pick n e.after).map (fun t => {t with log := Review.event p q e::t.log})
      else none

theorem observed {p : Review.Plan m} {pick n q r} (ok : run p pick n q = some r) :
    Safety.Recorded p.labels q r.log r.last ∧
    perform m r.last.1 (m.next r.last.2 (pick r.last.2)) = .inl (.returned r.vs) := by
  induction n generalizing q r with
  | zero => contradiction
  | succ n ih =>
    rw [run] at ok
    cases e : perform m q.1 (m.next q.2 (pick q.2)) with
    | inl stop =>
      rw [e] at ok
      cases stop <;> cases ok
      exact ⟨.nil _,e⟩
    | inr a =>
      rw [e] at ok
      by_cases allowed : passes q.1 a.access
      · simp only [allowed,ite_true,Option.map_eq_some_iff] at ok
        obtain ⟨t,more,rfl⟩ := ok
        obtain ⟨tail,done⟩ := ih more
        exact ⟨.cons ⟨_,e⟩ (passesIff.mp allowed) tail,done⟩
      · simp [allowed] at ok

def ended (r : Result m) := Settlement.endsOf (r.log.map Prod.fst)
def survivors (p : Review.Plan m) (r : Result m) :=
  (p.output r.last r.vs).map fun c => c.links.map (fun l => l.sent.published.base)

theorem both {p : Review.Plan m} {pick n q fuel} (ok : Review.check p q.1 fuel q [])
    {freed kept : List Ref}
    (hit : (run p pick n q).any (fun r => ended r == freed && survivors p r == some kept)) :
    ∃ xs t vs c, Safety.Recorded p.labels q xs t ∧
      perform m t.1 (m.next t.2 (pick t.2)) = .inl (.returned vs) ∧
      Safety.correct p.labels q t xs vs (deliver c) ∧
      Settlement.endsOf (xs.map Prod.fst) = freed ∧
      c.links.map (fun l => l.sent.published.base) = kept := by
  cases got : run p pick n q with
  | none => rw [got] at hit; contradiction
  | some r =>
    obtain ⟨logged,done⟩ := observed got
    obtain ⟨c,output,_,good⟩ := Review.returned ok logged done
    simp only [got,Option.any,Bool.and_eq_true,beq_iff_eq,survivors,output,Option.map,Option.some.injEq] at hit
    exact ⟨_,_,_,_,logged,done,good,hit⟩

end Practical.Cleanup.Witness
