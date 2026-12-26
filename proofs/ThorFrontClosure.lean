import ThorFrontReuse

/- A finite specialization graph needs no oracle for its edges, ordering
   or size. Separate the independent computation from its native evidence. -/
namespace ThorFrontClosure
open ThorFrontCatalog ThorFrontApply ThorFrontFiles ThorFrontDiscovery
open ThorFrontExpr ThorFrontBodies ThorFrontCompose

def compute (img : Image) (root : String) (flags : Flags) (fuel : Nat) :
    Option (World × Nodes) := do
  guard (valid img)
  let dirs ← ThorFrontGraph.packages img root
  let hs ← ThorFrontGraph.headers img dirs
  let c ← read hs flags
  let w ← assemble c
  let ns ← walk w fuel (roots w) []
  return (w,ns)

theorem extend {w n todo seen out} (run : walk w n todo seen = some out)
    (m : Nat) (ge : m ≥ n) : walk w m todo seen = some out := by
  induction n generalizing todo seen m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [walk] at run ⊢
      split at run
      · exact run
      · rename_i k found
        obtain ⟨tr,good,more⟩ := Option.bind_eq_some_iff.mp run
        exact Option.bind_eq_some_iff.mpr ⟨tr,good,ih more m (by omega)⟩

-- The bound is on the *number of distinct reachable instantiations*,
-- not the nesting depth of any particular path or number of calls.
def Finite (w : World) (bound : Nat) :=
  ∀ keys : List Key, keys.Nodup → (∀ k ∈ keys, Reached w k) → keys.length ≤ bound

def Defined (w : World) := ∀ k, Reached w k → ∃ t, analyze w k = some t

theorem exhaustive {w bound} (fin : Finite w bound) (resolved : Defined w)
    {n : Nat} {todo : List Key} {seen : Nodes}
    (enough : bound < n + seen.length)
    (pending : ∀ k ∈ todo, Reached w k)
    (prior : ∀ k ∈ seen.map Prod.fst, Reached w k)
    (distinct : (seen.map Prod.fst).Nodup) :
    ∃ ns, walk w n todo seen = some ns := by
  induction n generalizing todo seen with
  | zero =>
    have len := fin _ distinct prior
    rw [List.length_map] at len
    omega
  | succ n ih =>
    rw [walk]
    split
    · exact ⟨seen,rfl⟩
    · rename_i k found
      have reach := pending k (List.mem_of_find?_eq_some found)
      have fresh : k ∉ seen.map Prod.fst := by simpa using List.find?_some found
      obtain ⟨tr,res⟩ := resolved k reach
      have all : ∀ q ∈ todo ++ successors k tr, Reached w q := by
        intro q mem
        rcases List.mem_append.mp mem with old|step
        · exact pending _ old
        obtain ⟨u,h,rfl⟩ := List.mem_map.mp step
        exact .edge reach res h
      have prev : ∀ q ∈ (seen ++ [(k,tr)]).map Prod.fst, Reached w q := by
        simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton]
        rintro q (h|rfl)
        · exact prior q h
        · exact reach
      have nd : ((seen ++ [(k,tr)]).map Prod.fst).Nodup := by
        simp only [List.map_append,List.map_cons,List.map_nil]
        exact List.nodup_append.mpr ⟨distinct,by simp,by
          intro a ha b hb eq
          cases List.mem_singleton.mp hb
          exact fresh (eq ▸ ha)⟩
      obtain ⟨ns,done⟩ := ih (by simp; omega) all prev nd
      exact ⟨ns,Option.bind_eq_some_iff.mpr ⟨tr,res,done⟩⟩

theorem total {w bound} (fin : Finite w bound) (resolved : Defined w) :
    ∃ ns, walk w (bound+1) (roots w) [] = some ns ∧ Closed w ns ∧
      ∀ k, k ∈ ns.map Prod.fst ↔ Reached w k := by
  obtain ⟨ns,ok⟩ := exhaustive (n := bound+1) (todo := roots w) (seen := [])
    fin resolved (by simp) (fun _ m => .root m) (by simp) (by simp)
  exact ⟨ns,ok,(exactKeys ok).2⟩

private theorem smaller {xs ys : List Key} (unique : xs.Nodup)
    (sub : ∀ k ∈ xs, k ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    have has := sub x List.mem_cons_self
    have rest : ∀ k ∈ xs, k ∈ ys.erase x := by
      intro k member
      have ne : k ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub k (List.mem_cons_of_mem _ member))
    have len := ih distinct rest
    rw [List.length_erase_of_mem has] at len
    cases ys with
    | nil => contradiction
    | cons => simp at len ⊢; exact len

-- Together with total, this characterizes successful traversal independently
-- of fuel, reports, demand order or any proposed collection of bodies.
theorem terminates (w : World) :
    (∃ n ns, walk w n (roots w) [] = some ns) ↔
    (∃ bound, Finite w bound) ∧ Defined w := by
  constructor
  · rintro ⟨n,ns,done⟩
    obtain ⟨_,closed,all⟩ := exactKeys done
    constructor
    · refine ⟨(ns.map Prod.fst).length,?_⟩
      intro keys unique reaches
      exact smaller unique (fun k m => (all k).mpr (reaches k m))
    · intro k reached
      obtain ⟨⟨k',tr⟩,mem,eq⟩ := List.mem_map.mp ((all k).mpr reached)
      cases eq
      exact ⟨tr,(closed _ _ mem).1⟩
  · rintro ⟨⟨bound,fin⟩,defined⟩
    obtain ⟨ns,ok,_⟩ := total fin defined
    exact ⟨_,ns,ok⟩


theorem tight {w n ns} (run : walk w n (roots w) [] = some ns) :
    walk w (ns.length+1) (roots w) [] = some ns := by
  have fin : Finite w ns.length := by
    intro keys nd all
    have len := smaller (ys := ns.map Prod.fst) nd
      (fun k m => (exactKeys run).2.2 k |>.mpr (all k m))
    simpa using len
  have defined := ((terminates w).mp ⟨n,ns,run⟩).2
  obtain ⟨out,done,_⟩ := total fin defined
  have eq := extend run (max n (ns.length+1)) (Nat.le_max_left _ _)
  have eq' := extend done _ (Nat.le_max_right n _)
  cases Option.some.inj (eq.symm.trans eq')
  exact done

theorem stable {img root flags n w ns} (run : compute img root flags n = some (w,ns))
    (m : Nat) (ge : m ≥ n) : compute img root flags m = some (w,ns) := by
  simp [compute,guard,Option.bind_eq_some_iff] at run ⊢
  obtain ⟨v,d,a,h,b,c,r,s,y⟩ := run
  exact ⟨v,d,a,h,b,c,r,s,extend y _ ge⟩

theorem fromReport {img root flags report w ns}
    (ok : check img root flags report = some (w,ns)) :
    compute img root flags (report.rows.length+1) = some (w,ns) := by
  simp [check,compute,guard,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨v,d,a,h,b,_,c,r,u,s,x,y,_,rfl,rfl⟩ := ok
  exact ⟨v,d,a,h,b,c,r,s,y⟩

theorem unique {img root flags r r' w w' ns ns'}
    (ok : check img root flags r = some (w,ns))
    (other : check img root flags r' = some (w',ns')) : w = w' ∧ ns = ns' := by
  have a := stable (fromReport ok) (max (r.rows.length+1) (r'.rows.length+1)) (Nat.le_max_left _ _)
  have b := stable (fromReport other) _ (Nat.le_max_right (r.rows.length+1) _)
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

end ThorFrontClosure
