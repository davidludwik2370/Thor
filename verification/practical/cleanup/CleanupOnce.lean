import StorageRights
import CleanupChecked

namespace Practical.Cleanup.Settlement
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Pure.Settlement
open Practical.Storage
variable {m : Machine} {locate : Resolve m} {q k : Config m} {xs : List Row}

-- Count physical ends, including the release of the old backing by a
-- relocation. Reissue merely changes the title and is not another end.
def retired (r : Row) : Option Ref :=
  match r.op with
  | some (.release w) | some (.relocate w) => some (origin w.base)
  | _ => none

def endsOf (rs : List Row) := rs.filterMap retired

theorem affected {r a} : affects a r ↔ retired r = some a := by
  cases h : r.op with
  | none => simp [affects,retired,h]
  | some op => cases op <;> simp [affects,retired,h,eq_comm]

theorem destroys {e : Move m} {a}
    (hit : Tried m q e) (ok : ∀ b, e.access = some b → Vetting.legal q.1 b)
    (paid : retired (row locate q e) = some a) (fresh : Fresh q.1) :
    a.generation < q.1.next ∧ Trace.bytes q.1 a ≠ none ∧ Trace.bytes e.after.1 a = none := by
  obtain ⟨i,act⟩ := hit
  unfold perform at act
  cases cmd : m.next q.2 i <;> rw [cmd] at act <;> cases act <;>
    simp only [retired,row,Option.some.injEq] at paid <;> try contradiction
  case release p w next =>
    subst a
    have grant : Authority.CanEnd q.1 w := ok (.release w) rfl
    obtain ⟨v,found,_⟩ := grant.1.2.2.2
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
    refine ⟨fresh (w.base,v) (by rw [eq];simp),?_,?_⟩
    · simp [Trace.bytes,root_eq grant.1,found]
    · exact Trace.no_bytes (Authority.revoked fresh (.release grant) ⟨rfl,rfl⟩)
  case relocate p w slot ticket contents next =>
    subst a
    have grant : Authority.CanEnd q.1 w := ok (.relocate w) rfl
    obtain ⟨v,found,_⟩ := grant.1.2.2.2
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
    refine ⟨fresh (w.base,v) (by rw [eq];simp),?_,?_⟩
    · simp [Trace.bytes,root_eq grant.1,found]
    · exact Trace.no_bytes (Authority.revoked fresh (.relocate grant slot ticket contents) ⟨rfl,rfl⟩)

theorem absent (run : Segment locate q xs k) (fresh : Fresh q.1)
    {a} (age : a.generation < q.1.next) (gone : Trace.bytes q.1 a = none) :
    a ∉ endsOf xs ∧ Trace.bytes k.1 a = none := by
  induction run with
  | done => exact ⟨by simp [endsOf],gone⟩
  | @more q e xs k hit ok rest ih =>
    have no : retired (row locate q e) ≠ some a := fun paid =>
      (destroys hit ok paid fresh).2.1 gone
    obtain ⟨now,le,change⟩ := Trace.step (locate := locate) hit ok fresh age
    have missing : Trace.bytes e.after.1 a = none := by
      cases change with
      | removed _ eq => exact eq
      | stayed _ eq _ | moved _ _ _ _ eq => exact eq.trans gone
    obtain ⟨notin,dead⟩ := ih now (Nat.lt_of_lt_of_le age le) missing
    refine ⟨?_,dead⟩
    intro seen
    obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp seen
    rcases List.mem_cons.mp mem with rfl|later
    · exact no eq
    · exact notin (List.mem_filterMap.mpr ⟨_,later,eq⟩)

theorem linear (run : Segment locate q xs k) (fresh : Fresh q.1) (pos : 0 < q.1.next) :
    (endsOf xs).Nodup ∧ ∀ a ∈ endsOf xs, Trace.bytes k.1 a = none := by
  induction run with
  | done => simp [endsOf]
  | @more q e xs k hit ok rest ih =>
    obtain ⟨now,le,_⟩ := Trace.step (r := ⟨0,0,0⟩) (locate := locate) hit ok fresh pos
    obtain ⟨once,left⟩ := ih now (Nat.lt_of_lt_of_le pos le)
    cases current : retired (row locate q e) with
    | none => simpa [endsOf,current] using And.intro once left
    | some a =>
      obtain ⟨age,_,gone⟩ := destroys hit ok current fresh
      obtain ⟨miss,dead⟩ := absent rest now (Nat.lt_of_lt_of_le age le) gone
      have eq : endsOf (row locate q e::xs) = a::endsOf xs := by simp [endsOf,current]
      rw [eq]
      refine ⟨List.nodup_cons.mpr ⟨miss,once⟩,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact dead
      · exact left _ later

end Practical.Cleanup.Settlement
