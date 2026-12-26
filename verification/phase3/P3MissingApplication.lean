import P3MissingCases

namespace Production.Standard.Packages.Missing.Tests
open PartC Physical
open RequestTests (host)
open Reviewed.Tests (prepared)
open Packages.Tests (disk)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

theorem finite (raw a) : Scope.Store (root raw a) := by
  refine ⟨by simp [Scope.bytes,root],by simp [root],⟨["/p","/p/calc","/p/leaf"],?_⟩,
    ⟨[("/p","main.thor"),("/p/calc","math.thor"),("/p/leaf","base.thor")],?_⟩,?_⟩
  · intro dir names h
    simp only [effective,root,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/calc" <;> by_cases l : dir = "/p/leaf" <;> simp_all
  · intro dir name data h
    simp [effective,root,disk,overrideAt] at h
    repeat' first | split at h
    all_goals simp_all <;> subst data <;> exact Reference.Tests.byteValues _
  · intro dir names h
    simp only [effective,root,disk] at h
    by_cases d : dir = "/p" <;> by_cases m : dir = "/p/calc" <;> by_cases l : dir = "/p/leaf" <;> simp_all
    all_goals
      subst names
      intro name mem
      cases List.mem_singleton.mp mem
      exact ⟨_,rfl⟩

-- An arbitrary implementation of the remaining language cannot change
-- this answer. The same disk witnesses the checked entry, spelling and
-- import failure even though the child also contains a missing import.
theorem shared {env : Scope.Equipment} {a} (act : a ∈ [.build,.run,.vet])
    (ready : env host (Scope.profile host (prepared pair a).command)) :
    Applies env host (root pair a) (prepared pair a) 2 sibling := by
  have eq : Reviewed.canonical (prepared pair a) = prepared pair .build := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> rfl
  have start : Scope.Entry env host (root pair a) (prepared pair a) := by
    refine ⟨?_,finite _ _,by simp [prepared,Reference.Tests.selected],ready⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  have other : Reference.readFile host (prepared pair a) = none ∧
      Blocks.recognize host (prepared pair a) = none := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl|rfl <;> decide +kernel
  refine ⟨start,other.1,other.2,?_,?_⟩
  · rw [eq]
    decide +kernel
  · have same : effective (root pair a) = graph := by funext q; cases q <;> rfl
    rw [eq,same]
    exact siblingRead

theorem consequence {env : Scope.Equipment} (more : Flow.Source) {a}
    (act : a ∈ [.build,.run,.vet]) (ready : env host (Scope.profile host (prepared pair a).command)) :
    Reviewed.standard env more host (root pair a) =
      some ((prepared pair a).settings host,.invalid (cause sibling) []) :=
  fixed (shared act ready) more

end Production.Standard.Packages.Missing.Tests
