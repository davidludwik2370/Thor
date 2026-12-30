import CleanupCaseChecks
import CleanupWitness
import CleanupInvariant

namespace Practical.Cleanup.LoopChecks
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Cases Publication
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def sharedEntry := Program.beginAt empty {} shared
def both (i : Nat) (killed survivor : Ref) :=
  (Witness.run (Program.plan empty false) (fun _ => i) 96 sharedEntry).any
    (fun r => Witness.ended r == [killed] &&
      Witness.survivors (Program.plan empty false) r == some [survivor])

theorem opposite (i : Nat) (arm : i = 0 ∨ i = 1) :
    ∃ xs t vs c, Safety.Recorded Program.labels sharedEntry xs t ∧
      perform Program.machine t.1 (Program.machine.next t.2 i) = .inl (.returned vs) ∧
      Safety.correct Program.labels sharedEntry t xs vs (deliver c) ∧
      Settlement.endsOf (xs.map Prod.fst) = [⟨2,1+i,0⟩] ∧
      c.links.map (fun l => l.sent.published.base) = [⟨2,2-i,0⟩] := by
  apply Witness.both (p := Program.plan empty false) (q := sharedEntry)
    (pick := fun _ => i) (n := 96) (fuel := 96) accepts
  rcases arm with rfl|rfl <;> decide +kernel

theorem finiteBody : Functions.PureBody (Review.body (Program.plan empty false)
    (fun q => q = sharedEntry)) := by
  refine Review.pureBody ⟨_,rfl⟩ ?_
  rintro q rfl
  exact ⟨_,Review.finite (n := 96) accepts⟩

-- Any number of successful reads of a caller allocation, including
-- infinitely many. A finite search alone may never accept this loop.
def input := claim empty 2 0 (Program.payload 8)

def reader : Machine where
  Control := Nat
  pointerBytes := 8
  positive := by decide
  start := fun _ => none
  next n i := if i == 0 then .load (Program.source first) input.1 0 1 "bytes" (fun _ => n+1)
              else .stop (.returned [])

def loop : Review.Plan reader where
  labels := ⟨fun _ _ => [Program.path first (Program.issued input.1 2)],fun _ _ => []⟩
  fork := fun _ => true
  covers := by intro n i; cases i with
               | zero => exact .inl rfl
               | succ i => exact .inr ⟨rfl,rfl⟩
  output := fun q _ => some ⟨[],q.1,[]⟩

def entry : Config reader := (input.2,(0 : Nat))
def inv (q : Config reader) (xs : Pure.Ledger) := q.1 = input.2 ∧ xs = []

theorem closed : Review.Closed loop entry inv := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rintro ⟨h,n⟩ ds ⟨eq,rfl⟩
  change h = input.2 at eq
  subst h
  refine ⟨rfl,fun t xs => decide (t.1 = input.2) && xs.isEmpty,?_,?_⟩
  · intro t xs ok
    simpa [inv] using ok
  · intro i
    cases i <;> rfl

theorem unbounded : Functions.PureBody (Review.body loop (fun q => q = entry)) := by
  refine Review.pureBody ⟨_,rfl⟩ ?_
  rintro q rfl
  exact ⟨_,closed⟩

-- finiteRefusal
#guard !Review.check loop input.2 40 entry []

end Practical.Cleanup.LoopChecks
