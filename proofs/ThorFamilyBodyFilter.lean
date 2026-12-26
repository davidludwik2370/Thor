import ThorFamilyAncestry
import ThorFrontProject

/- Reduce the actual body-link calculation to one preorder pass when
   the procedure is unique at this byte position and its type has no
   nested procedures. No restriction on other files or answer order. -/
namespace ThorFamilyBodyFilter
open ThorIndexFrontend (Wire descends)
open ThorFrontRoles (Ordered)
open ThorFrontResolve (edge interval)
open ThorFrontFrames (tag)
open ThorFrontProject (Project Index Answers fetch bodyLinks reference)
open ThorFamilyAncestry (procs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def select (w : Wire) (pos : Nat) :=
  (procs w).filter fun i => (interval w i).1 == pos

theorem isolated {p : Project} {f i pos j b sig} (file : fetch p f = some i)
    (unique : select i.wire pos = [j])
    (block : edge i.edges j "body" = some b)
    (typeOf : edge i.edges j "type" = some sig)
    (plain : ∀ k ∈ procs i.wire, descends i.wire sig i.wire.length k = false) (rs : Answers) :
    bodyLinks p rs (f,pos) =
      some ((List.range i.wire.length).filterMap (reference p f i b rs)) := by
  have single : (List.range i.wire.length).filter (fun n => tag i.wire n == "Procedure" &&
      (interval i.wire n).1 == pos) = [j] := by
    rw [← unique,select,procs,List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have no : ((List.range i.wire.length).filterMap fun k => do
      guard (tag i.wire k == "Procedure" && descends i.wire sig i.wire.length k)
      edge i.edges k "body") = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro k mem
    by_cases test : tag i.wire k == "Procedure"
    · have m : k ∈ procs i.wire := List.mem_filter.mpr ⟨mem,test⟩
      rw [plain k m,Bool.and_false]
      rfl
    · rw [Bool.eq_false_iff.mpr test,Bool.false_and]
      rfl
  simp only [Option.bind_eq_bind] at no
  simp only [bodyLinks,file,Option.bind_eq_bind,Option.bind_some,single,block,typeOf,no,
    List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem preceding {p f} {i : Index} {b n rs}
    (order : Ordered i.wire) (le : n ≤ b) :
    reference p f i b rs n = none := by
  rw [reference]
  cases i.wire[n]? with
  | none => rfl
  | some r =>
    simp only [ThorFamilyAncestry.before order le,Bool.and_false,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem skip {p f} {i : Index} {b rs n} (order : Ordered i.wire) (le : n ≤ b+1) :
    (List.range n).filterMap (reference p f i b rs) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro k mem
  exact preceding order (by have := List.mem_range.mp mem; omega)

end ThorFamilyBodyFilter
