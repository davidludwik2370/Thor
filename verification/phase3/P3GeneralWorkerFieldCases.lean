import P3GeneralWorkerFields
import P3GeneralLifetimeCases
import P3GeneralEntryCases

namespace Production.Standard.General.Source.WorkerFields.Tests
open PartC Lifetime Control.Cases Sequence.Fold.Incoming
open Agreement.Cases (x pair later)
set_option autoImplicit false

def field (n : Nat) (p : AccessPath) : Backing :=
  ⟨[0,n],[.field (site n),.backing],p⟩

def left := field 0 x
def right := field 1 {x with allocation := ⟨{pair.1.base with offset := 2},3,true,none⟩}
def record (xs : List Backing) : Parts :=
  {Sequence.Fold.Incoming.Tests.plain with
    slices := fun r => r ∈ xs.map Backing.relative
    backing := fun b => b ∈ xs}

theorem allFields (xs : List Backing) (unique : (xs.map Backing.relative).Nodup) :
    fields (record xs) xs :=
  ⟨fun _ => Iff.rfl,unique,fun _ inside => List.mem_map_of_mem inside⟩

-- An interior view does not turn the second field into fresh storage.
theorem shared :
    submit numbered pair.2 (record [left,right]) [left,right] .share [] := by
  apply (WorkerFields.exact ..).mpr
  refine ⟨allFields _ (by decide),?_,.inl rfl⟩
  intro b mem
  rcases List.mem_cons.mp mem with rfl|last
  · exact ⟨⟨rfl,⟨Pilot.encode 4,rfl,by decide⟩,by simp,by simp⟩,by simp⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨⟨rfl,⟨Pilot.encode 4,rfl,by decide⟩,by simp,by simp⟩,by simp⟩

theorem conflict {m : VetWorkers.Access} (exclusive : m ≠ .share) (jobs) :
    ¬submit numbered pair.2 (record [left,right]) [left,right] m jobs := by
  intro ok
  exact (List.pairwise_cons.mp (distinct ok exclusive)).1 right (by simp) rfl

theorem dropped : ¬fields (record [left,right]) [left] := by
  intro found
  have member : right ∈ [left] := (found.1 right).mpr (by show right ∈ [left,right]; simp)
  have same := List.mem_singleton.mp member
  have bad : [0,1] = [0,0] := congrArg Backing.position same
  cases bad

theorem cannotRefresh (jobs) :
    ¬submit numbered later (record [left]) [left] .share jobs := by
  intro ok
  have stale : some 6 = some 5 := (ok.2.1 left (by simp)).1
  cases stale

theorem noWrites (why : Site) :
    ¬submit numbered pair.2 {(record [left]) with grants := fun _ => some why}
      [left] .write [] := by
  intro ok
  have clash : some why = none := ((ok.2.1 left (by simp)).2.2.1 (by decide)).1
  cases clash

theorem once (k : Nat) :
    let q := add ⟨k,[],[]⟩ .move [⟨1,true,true⟩,⟨2,true,true⟩]
    complete q k false = none ∧
    ∃ out, complete q k true = some out ∧ complete out k true = none ∧
      VetWorkers.active k out.held = false := by
  simp [complete,guard,add,VetWorkers.close,VetWorkers.loans,VetWorkers.active]

theorem noBacking (k : Nat) :
    let q := add ⟨k,[],[]⟩ .share []
    ∃ out, complete q k false = some out ∧ complete out k false = none := by
  simp [complete,guard,add,VetWorkers.close,VetWorkers.loans]

theorem reuse :
    numbered.name ⟨8,3,7⟩ = numbered.name ⟨8,3,1⟩ ∧
    numbered.name ⟨8,3,7⟩ ≠ numbered.name ⟨8,4,7⟩ ∧
    numbered.name ⟨8,3,7⟩ ≠ numbered.name ⟨7,3,7⟩ := by decide

end Production.Standard.General.Source.WorkerFields.Tests
