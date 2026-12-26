import P3ValueHashMachine
import P3ExtensionDelivery

namespace Production.Standard.Extension
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

-- Both generated targets use exactly this reader. New supplemental rules
-- compose here instead of modifying earlier proofs and decision trees.
def active : Reader := ValueHash.read

def finish (rest : Flow.Source) : Flow.Source := applyTo active rest

inductive Result where
  | earlier (origin : Origin)
  | added
  | pending
  deriving DecidableEq, Repr

def choose (read : Reader) (p : Platform) (i : Origins.Prepared) (o : Origin) : Result :=
  if o != .remainder then .earlier o
  else if (read p i).isSome then .added else .pending

def classify (read : Reader) (w : ThorShipReads.World) (p : Platform) (i : Origins.Prepared)
    (n : Nat) : Option Result :=
  (probe w p i n).map (choose read p i)

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
variable {read : Reader} {n : Nat} {result : Result}

theorem classified (entry : Scope.Entry env p x i)
    (hit : classify read (Physical.effective x) p (canonical i) n = some result) :
    FixedBy read env p x ↔ result ≠ .pending := by
  obtain ⟨earlier,raw,rfl⟩ := Option.map_eq_some_iff.mp hit
  by_cases h : earlier = .remainder
  · subst earlier
    have dep := (missing entry).mpr ⟨n,raw⟩
    cases found : read p (canonical i) with
    | none =>
      have miss := (missingBy (read := read) entry).mpr ⟨dep,found⟩
      simp [choose,miss,found]
    | some plan =>
      have haveIt : FixedBy read env p x := fun a b =>
        (selected entry raw found a).trans (selected entry raw found b).symm
      simp [choose,haveIt,found]
  · have old : FixedBy read env p x := stable ((exactTest entry raw).mpr h)
    simp [choose,h,old]

theorem limit (read : Reader) (entry : Scope.Entry env p x i) :
    ∃ n result, ∀ k,
      classify read (Physical.effective x) p (canonical i) (n+k) = some result := by
  obtain ⟨n,old,h⟩ := eventually entry
  exact ⟨n,choose read p (canonical i) old,fun k => by rw [classify,h]; rfl⟩

theorem pending (entry : Scope.Entry env p x i) :
    ¬ FixedBy read env p x ↔
      ∃ n, classify read (Physical.effective x) p (canonical i) n = some .pending := by
  constructor
  · intro remains
    obtain ⟨n,r,hit⟩ := limit read entry
    have same : r = .pending := Classical.byContradiction
      (fun other => remains ((classified entry (hit 0)).mpr other))
    exact ⟨n,by simpa [same] using hit 0⟩
  · rintro ⟨_,answer⟩ yes
    exact (classified entry answer).mp yes rfl

open RequestTests (host)
open Reviewed.Tests (prepared ask)

-- Adding the last missing family does not close all source combinations.
-- The earlier floating-point example is still a real dependency.
theorem stillOpen {a : ThorShipPlan.Action} (ordinary : a ∈ [.build,.run,.vet])
    (supported : env host (Scope.profile host (prepared Coverage.Tests.fraction a).command)) :
    ¬ FixedBy active env host (ask Coverage.Tests.fraction a) := by
  have entry := Coverage.Tests.mains ordinary (s := Coverage.Tests.fraction) (by simp)
  have admitted : Scope.Entry env host (ask Coverage.Tests.fraction a)
      (prepared Coverage.Tests.fraction a) :=
    ⟨entry.1,entry.2.1,entry.2.2.1,supported⟩
  apply (pending admitted).mpr
  refine ⟨1,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ordinary
  rcases ordinary with rfl | rfl | rfl <;> decide +kernel

end Production.Standard.Extension
