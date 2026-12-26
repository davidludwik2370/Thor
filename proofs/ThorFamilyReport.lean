import ThorFamilyGraph

/- Witness the independent body checker with exact native-style rows.
   Its link predicate compares by site. Uniqueness must be proved even
   when a declaration and its following read refer to the same owner. -/
namespace ThorFamilyReport
open ThorFamilyLex (next pivot)
open ThorFamilyWorld (world colon finish)
open ThorFamilyTraversal (facts refs)
open ThorFamilyReach (nodes)
open ThorFamilyCatalog (image)
open ThorFrontFiles (Location)
open ThorFrontCompose
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def scalar (lib : Bool) (f : File) : Row :=
  let p := pivot lib f
  ⟨(0,colon lib f+3),[],[],facts p f.param f.steps,refs p f.param (colon lib f+6) f.steps,[]⟩

def expected (lib : Bool) (f : File) : Report :=
  ⟨[("input/pilot.thor",true)],scalar lib f ::
    if lib then [] else [⟨(0,finish false f+10),[],[],[],[],[]⟩]⟩

theorem ordered (p x site xs) :
    (∀ r ∈ refs p x site xs, p < r.1) ∧
    ((refs p x site xs).map Prod.fst).Nodup := by
  induction xs generalizing p x site with
  | nil => simp [refs]
  | cons a xs ih =>
    let y := a.localName
    let q := p+4+y.length+1+3+a.literal.length+1+2
    have first : p+4 < q := by unfold q; omega
    have later : q < next p x a := by unfold q y next; omega
    obtain ⟨after,nd⟩ := ih (next p x a) y (p+4)
    let tail := refs (next p x a) y (p+4) xs
    have absent {i} (le : i ≤ q) : i ∉ tail.map Prod.fst := by
      intro mem
      obtain ⟨r,seen,rfl⟩ := List.mem_map.mp mem
      have larger := after r seen
      omega
    change (∀ r ∈ (p+4,(0,p+4)) :: (q,(0,site)) :: tail, p < r.1) ∧ _
    constructor
    · intro r m
      rcases List.mem_cons.mp m with rfl|m
      · simp
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.lt_trans (by omega : p < p+4) first
      exact Nat.lt_trans (by omega) (after r m)
    · rw [refs,List.map_cons,List.map_cons,List.nodup_cons,List.nodup_cons]
      exact ⟨fun m => (List.mem_cons.mp m).elim (Nat.ne_of_lt first) (absent (Nat.le_of_lt first)),
        absent (Nat.le_refl q),nd⟩

theorem unique {xs : List (Nat × Location)} (nd : (xs.map Prod.fst).Nodup)
    (r) (mem : r ∈ xs) : xs.filter (fun t => t.1 == r.1) = [r] := by
  induction xs with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.filter_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · simp only [beq_self_eq_true,ite_true]
      have none : ts.filter (fun u => u.1 == r.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u inside same
        exact nd.1 (List.mem_map.mpr ⟨u,inside,beq_iff_eq.mp same⟩)
      rw [none]
    · have ne : t.1 ≠ r.1 := fun eq => nd.1 (List.mem_map.mpr ⟨r,m,eq.symm⟩)
      rw [beq_eq_false_iff_ne.mpr ne]
      exact ih nd.2 m

theorem agreement (lib f) :
    agrees (ThorFamilyReach.key lib f) (ThorFamilyTraversal.execution lib f) (scalar lib f) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,rfl⟩
  · apply List.all_eq_true.mpr
    intro r m
    exact decide_eq_true (unique (ordered _ _ _ _).2 r m)
  · exact List.all_eq_true.mpr fun _ m => List.contains_iff_mem.mpr m

theorem compare (lib f) : compareRows (nodes lib f) (expected lib f).rows = true := by
  have last : agrees (ThorFamilyReach.entry f) {} ⟨(0,finish false f+10),[],[],[],[],[]⟩ = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  cases lib <;> simp only [expected,nodes,Bool.false_eq_true,ite_false,ite_true,
    compareRows,agreement,last] <;> rfl

theorem witnessed {lib f} (ok : admissible lib f) :
    check (image lib f) "input" [] (expected lib f) = some (world lib f,nodes lib f) := by
  have disk : ThorFrontDiscovery.valid (image lib f) = true := rfl
  have paths : (expected lib f).paths = ThorFrontGraph.filesOf [ThorFamilyCatalog.header lib f] := rfl
  have size : (expected lib f).rows.length = (nodes lib f).length := by cases lib <;> rfl
  have rows := compare lib f
  simp only [check,disk,guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    ThorFamilyCatalog.packages ok,ThorFamilyCatalog.headers ok,paths,decide_true,
    ThorFamilyDeclarations.read ok,ThorFamilyWorld.built ok,size,ThorFamilyReach.minimal ok,rows]
  rfl

end ThorFamilyReport
