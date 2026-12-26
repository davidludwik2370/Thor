import ThorCallParse
import ThorFrontPackage

/- The scalar specialization grammar already used by the emitter proof.
   Connect each graph node to a declaration, a permitted substitution
   and an actual body derivation. Enumerate type/callback keys rather
   than unrolling the dynamic call tree. -/
namespace ThorFrontInstances
open ThorCalls

theorem atInput {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) {x} (input : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at h
    obtain ⟨y,out,tail,more,eq⟩ := h
    cases eq
    rcases List.mem_cons.mp input with rfl|mem
    · exact ⟨y,by simp,out⟩
    obtain ⟨z,m,ok⟩ := ih more mem
    exact ⟨z,List.mem_cons_of_mem _ m,ok⟩

theorem origin {p g k body} (ok : elaborate p = some g) :
    (k,body) ∈ g ↔ ∃ d ∈ p.defs, k ∈ keys p d ∧
      derive p d k d.body = some (k.results.map Prod.snd,body) := by
  unfold elaborate at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,groups,formed,_,_,eq⟩ := ok
  cases eq
  rw [List.mem_flatten]
  constructor
  · rintro ⟨group,h,mem⟩
    obtain ⟨d,member,row⟩ := (ThorFrontPackage.image formed _).mp h
    simp only [Option.bind_eq_some_iff] at row
    obtain ⟨_,_,built⟩ := row
    obtain ⟨key,found,checked⟩ := (ThorFrontPackage.image built _).mp mem
    simp [guard,Option.bind_eq_some_iff] at checked
    obtain ⟨ts,plan,parsed,rfl,rfl,rfl⟩ := checked
    exact ⟨d,member,found,parsed⟩
  · rintro ⟨d,member,found,parsed⟩
    obtain ⟨group,mem,row⟩ := atInput formed member
    simp only [Option.bind_eq_some_iff] at row
    obtain ⟨_,_,built⟩ := row
    refine ⟨group,mem,(ThorFrontPackage.image built _).mpr ⟨k,found,?_⟩⟩
    simp [parsed,guard]

theorem instantiated {p d k} (hit : k ∈ keys p d) :
    ∃ arg, instanceOf p d k.input arg = some k ∧ acceptsInput d k.input = true ∧
      k.id = d.id ∧ k.pureFn = d.pureFn := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨a,_,ok⟩ := List.mem_filterMap.mp h
  refine ⟨a,?_⟩
  have shape : k.input = t ∧ acceptsInput d t = true ∧ k.id = d.id ∧ k.pureFn = d.pureFn := by
    unfold instanceOf at ok
    cases e : d.extra <;> simp [e,basic,guard,Option.bind_eq_some_iff] at ok
    · obtain ⟨active,_,_,_,rfl⟩ := ok
      exact ⟨rfl,active,rfl,rfl⟩
    · obtain ⟨active,_,_,_,rfl⟩ := ok
      exact ⟨rfl,active,rfl,rfl⟩
    · obtain ⟨active,_,_,_,_,_,rfl⟩ := ok
      exact ⟨rfl,active,rfl,rfl⟩
  rw [shape.1]
  exact ⟨ok,shape.2⟩



theorem restricted {p d k ts} (hit : k ∈ keys p d) (guarded : d.accepts = some ts) :
    k.input ∈ ts := by
  obtain ⟨_,_,ok,_⟩ := instantiated hit
  simp [acceptsInput,guarded,holds] at ok
  exact ok.2

theorem dependent {p d k} (hit : k ∈ keys p d) (dep : d.typeDefault = true) :
    ∃ i cb, unary p k.input i = some cb ∧ query cb = some k.input ∧
      k.dependent = some k.input ∧ k.callback = some (some i) := by
  obtain ⟨arg,ok,_⟩ := instantiated hit
  cases arg with
  | none =>
    unfold instanceOf at ok
    cases e : d.extra <;> simp [e,basic,dep,guard,Option.bind_eq_some_iff] at ok
  | some i => exact ⟨i,inferred_result dep ok⟩

theorem located {g : Graph} {k b} (ok : g.lookup k = some b) : (k,b) ∈ g := by
  induction g with
  | nil => contradiction
  | cons row tail ih =>
    obtain ⟨i,v⟩ := row
    simp only [List.lookup] at ok
    split at ok
    · simp_all
    · exact List.mem_cons_of_mem _ (ih ok)

-- Paths may revisit a specialization any number of times. A checked
-- nil call has no successor and is not confused with a normal return.
inductive Path (g : Graph) : Key → Key → Prop where
  | here {k b} (node : (k,b) ∈ g) : Path g k k
  | step {start k b s target} (prev : Path g start k) (node : (k,b) ∈ g)
      (useSite : s ∈ uses b) (targetOf : s.selected = some target) : Path g start target

theorem transitive {p g start k} (ok : elaborate p = some g) (path : Path g start k) :
    (∃ b, (k,b) ∈ g) ∧ (start.pureFn → k.pureFn) := by
  induction path with
  | here node => exact ⟨⟨_,node⟩,id⟩
  | step _ node site dest ih =>
    obtain ⟨⟨owner,inc⟩,_⟩ := every_edge (complete ok) node site
    obtain ⟨b,seen,_,pure⟩ := linked inc dest
    rw [owner] at pure
    exact ⟨⟨b,located seen⟩,fun h => pure (ih.2 h)⟩

theorem indirect {p g s} (ok : elaborate p = some g) (mem : s ∈ evidence g)
    (via : s.indirect = true) : s.owner.callback = some (s.selected.map Key.id) := by
  obtain ⟨⟨k,b⟩,node,edge⟩ := List.mem_flatMap.mp mem
  exact identity_at_dispatch (every_edge (complete ok) node edge).2 via

end ThorFrontInstances
