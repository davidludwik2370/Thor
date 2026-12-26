/- First-visit depth-first package order. The frontier can contain repeated
   edges and cycles. A missing package or insufficient fuel is not success. -/
namespace ThorFrontWalk

abbrev Edges := String → Option (List String)

inductive Reached (edges : Edges) (root : String) : String → Prop
  | entry : Reached edges root root
  | follow {parent children child} : Reached edges root parent →
      edges parent = some children → child ∈ children → Reached edges root child

def walk (edges : Edges) : Nat → List String → List String → Option (List String)
  | 0,_,_ => none
  | fuel+1,todo,seen =>
    match todo.find? (!seen.contains ·) with
    | none => some seen
    | some p => (edges p).bind fun next => walk edges fuel (next ++ todo) (seen ++ [p])

def discover (edges : Edges) (root : String) (bound : Nat) :=
  walk edges (bound+1) [root] []

def Closed (edges : Edges) (dirs : List String) :=
  ∀ p ∈ dirs, ∃ next, edges p = some next ∧ ∀ q ∈ next, q ∈ dirs

theorem invariant {edges root fuel todo seen out}
    (ok : walk edges fuel todo seen = some out)
    (pending : ∀ p ∈ todo, Reached edges root p)
    (prior : ∀ p ∈ seen, Reached edges root p) (distinct : seen.Nodup)
    (record : ∀ p ∈ seen, ∃ next, edges p = some next ∧ ∀ q ∈ next, q ∈ todo) :
    out.Nodup ∧ (∀ p ∈ out, Reached edges root p) ∧
    (∀ p ∈ todo, p ∈ out) ∧ Closed edges out := by
  induction fuel generalizing todo seen with
  | zero => simp [walk] at ok
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · rename_i done
      replace ok := Option.some.inj ok; subst out
      have subset : ∀ p ∈ todo, p ∈ seen := by
        simpa using List.find?_eq_none.mp done
      refine ⟨distinct, prior, subset, ?_⟩
      intro p hp
      obtain ⟨xs,hx,hs⟩ := record p hp
      exact ⟨xs,hx,fun q hq => subset q (hs q hq)⟩
    · rename_i p picked
      have rp := pending p (List.mem_of_find?_eq_some picked)
      have fresh : p ∉ seen := by simpa using List.find?_some picked
      obtain ⟨xs,hx,recOk⟩ := Option.bind_eq_some_iff.mp ok
      have todo' : ∀ q ∈ xs ++ todo, Reached edges root q := by
        intro q hq
        exact (List.mem_append.mp hq).elim (.follow rp hx ·) (pending q)
      have prior' : ∀ q ∈ seen ++ [p], Reached edges root q := by
        simp only [List.mem_append,List.mem_singleton]
        rintro q (hq|rfl)
        · exact prior q hq
        · exact rp
      have distinct' : (seen ++ [p]).Nodup := by
        exact List.nodup_append.mpr ⟨distinct,by simp,by
          intro a ha b hb eq
          cases List.mem_singleton.mp hb
          exact fresh (eq ▸ ha)⟩
      have record' : ∀ a ∈ seen ++ [p], ∃ ns, edges a = some ns ∧ ∀ q ∈ ns, q ∈ xs ++ todo := by
        simp only [List.mem_append,List.mem_singleton]
        rintro a (ha|rfl)
        · obtain ⟨ns,hn,hs⟩ := record a ha
          exact ⟨ns,hn,fun q hq => .inr (hs q hq)⟩
        · exact ⟨xs,hx,fun _ hq => .inl hq⟩
      obtain ⟨nd,reach,inc,closed⟩ := ih recOk todo' prior' distinct' record'
      exact ⟨nd,reach,fun _ h => inc _ (List.mem_append_right _ h),closed⟩

theorem exactDirs {edges root bound out} (ok : discover edges root bound = some out) :
    out.Nodup ∧ Closed edges out ∧ ∀ p, p ∈ out ↔ Reached edges root p := by
  obtain ⟨nd,reach,inc,closed⟩ := invariant (root:=root) ok
    (by simp [Reached.entry]) (by simp) (by simp) (by simp)
  refine ⟨nd,closed,fun p => ⟨reach p,?_⟩⟩
  intro r
  induction r with
  | entry => exact inc _ (by simp)
  | follow _ h mem ih =>
    obtain ⟨xs,hx,hs⟩ := closed _ ih
    rw [h] at hx
    cases hx
    exact hs _ mem

theorem missing {edges root p} (r : Reached edges root p) (bad : edges p = none) (bound) :
    discover edges root bound = none := by
  cases ok : discover edges root bound with
  | none => rfl
  | some dirs =>
    obtain ⟨_,closed,all⟩ := exactDirs ok
    obtain ⟨_,yes,_⟩ := closed p ((all p).mpr r)
    simp [bad] at yes


-- The size of the filesystem image suffices, independently of the
-- number of edges, even in a diamond or a cycle.
theorem enough {edges root} (catalog : List String)
    (found : ∀ p, Reached edges root p → p ∈ catalog ∧ (edges p).isSome)
    (fuel : Nat) (todo seen : List String)
    (pending : ∀ p ∈ todo, Reached edges root p) (distinct : seen.Nodup)
    (inside : seen ⊆ catalog) (limit : catalog.length ≤ seen.length + fuel) :
    ∃ out, walk edges (fuel+1) todo seen = some out := by
  induction fuel generalizing todo seen with
  | _ =>
    rw [walk]
    split
    · exact ⟨_,rfl⟩
    rename_i p picked
    have rp := pending p (List.mem_of_find?_eq_some picked)
    have fresh : p ∉ seen := by simpa using List.find?_some picked
    have nd : (seen ++ [p]).Nodup := List.nodup_append.mpr ⟨distinct,by simp,by
      intro a ha b hb eq
      cases List.mem_singleton.mp hb
      exact fresh (eq ▸ ha)⟩
    obtain ⟨hp,hp'⟩ := found _ rp
    have sub : seen ++ [p] ⊆ catalog := by simp [List.append_subset,inside,hp]
    first
    | have big := nd.length_le_of_subset sub
      simp only [List.length_append,List.length_singleton] at big
      omega
    | rename_i n ih _
      obtain ⟨xs,hxs⟩ := Option.isSome_iff_exists.mp hp'
      rw [hxs, Option.bind_some]
      apply ih _ _ _ nd sub
      · simp only [List.length_append,List.length_singleton]; omega
      · intro q hq
        exact (List.mem_append.mp hq).elim (.follow rp hxs ·) (pending q)

theorem total {edges root} (catalog : List String)
    (found : ∀ p, Reached edges root p → p ∈ catalog ∧ (edges p).isSome) :
    ∃ out, discover edges root catalog.length = some out :=
  enough catalog found _ _ _ (by simp [Reached.entry]) (by simp) (by simp) (by simp)

end ThorFrontWalk
