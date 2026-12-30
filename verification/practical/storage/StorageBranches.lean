import StorageIdentity

/- A branch records a saved header and the heap *at use*. A split can be
   declined, and a third branch always causes a merge. No exit or path may
   be omitted on the basis of which identity it selects. -/
namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
set_option autoImplicit false

structure Observation where
  heap : Heap
  access : AccessPath

abbrev Branch := Exit Observation

def project (e : Branch) : Exit Facts :=
  ⟨e.control,e.site,e.pending,snapshot (selected e.state.heap e.state.access)⟩

def summarize (es : List Branch) (issue : Owner → Bool)
    (split : Key → Facts → Facts → Bool) := collect issue split (es.map project)

def accepted (facts : Slots Facts) :=
  facts.all fun f => ∀ o, f.permits o

theorem branch_covered {es : List Branch} {e : Branch} (mem : e ∈ es) (issue split) :
    (summarize es issue split e.key).holds (fun f =>
      Covers f (selected e.state.heap e.state.access)) :=
  all_paths (e := project e) (List.mem_map_of_mem mem) covers_selected issue split

theorem required {es : List Branch} {e : Branch} {issue split} (mem : e ∈ es)
    (ok : accepted (summarize es issue split e.key)) :
    e.state.access.current e.state.heap ∧ ∃ v,
      e.state.heap.shared.objects.lookup (origin e.state.access.allocation.base) = some v := by
  obtain ⟨f,cover,pass⟩ := Slots.use (branch_covered mem issue split) ok
  exact live_iff.mp (permits_live cover rfl (pass _))

theorem read {es : List Branch} {e : Branch} {issue split i n} (mem : e ∈ es)
    (fit : Fits e.state.heap e.state.access) (range : i + n ≤ e.state.access.allocation.size)
    (ok : accepted (summarize es issue split e.key)) :
    e.state.access.read e.state.heap i n := by
  apply Own.Source.selected_read (slots := summarize es issue split e.key) (binding fit) _ range
  refine ⟨branch_covered mem issue split,?_⟩
  unfold accepted at ok
  generalize summarize es issue split e.key = slots at ok ⊢
  cases slots with
  | empty => trivial
  | one f => exact ok _
  | two f g => exact ⟨ok.1 _, ok.2 _⟩

theorem deny_expired {es : List Branch} {e : Branch} (mem : e ∈ es)
    (gone : ¬live e.state.heap.shared e.state.access.allocation.base) (issue split) :
    ¬accepted (summarize es issue split e.key) := by
  intro pass
  obtain ⟨_,fits,denied⟩ := expired gone (a := e.state.access)
  exact denied 0 0 (read mem fits (Nat.zero_le _) pass)

-- A precise policy issues a read certificate on each admissible merge.
-- This says nothing about whole-owner permission or an opaque source.
def Precise (f : Facts) :=
  f.unknown = false ∧ ∀ o, f.version o = 0 ∧ f.permits o ∧
    (f.refs o → f.life o .live)

def allow : Owner → Bool := fun _ => true

theorem precise_leaf {e : Branch} (cur : e.state.access.current e.state.heap)
    (ext : e.state.access.allocation.present e.state.heap.shared) :
    Precise (project e).state := by
  obtain ⟨v,found,_⟩ := ext
  have yes := (live_iff (a := e.state.access) (h := e.state.heap)).mpr ⟨cur,v,found⟩
  refine ⟨rfl,fun o => ⟨rfl,?_⟩⟩
  by_cases same : idOf e.state.access = o
  · subst o
    simp [project,snapshot,Facts.permits,yes,show (selected e.state.heap e.state.access).chosen =
      some (idOf e.state.access) from rfl]
  · simp [project,snapshot,Facts.permits,same,show (selected e.state.heap e.state.access).chosen =
      some (idOf e.state.access) from rfl]

theorem precise_join {a b : Facts} (left : Precise a) (right : Precise b) :
    Precise (widen allow a b) := by
  refine ⟨by simp [widen,left.1,right.1],fun o => ?_⟩
  obtain ⟨av,ap,al⟩ := left.2 o
  obtain ⟨bv,bp,bl⟩ := right.2 o
  have seen : (a.refs o || b.refs o) → (a.life o .live || b.life o .live) :=
    fun h => Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp al bl)
  refine ⟨by simp [widen,av,bv],?_,seen⟩
  by_cases has : (a.refs o || b.refs o) = true
  · have live := seen has
    apply Bool.or_eq_true_iff.mpr
    cases dead : (a.life o .dead || b.life o .dead) with
    | true =>
      right
      simp only [Facts.stamped,widen,allow,has,dead,ap,bp,av,bv,left.1,right.1]
      decide
    | false => exact .inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨live,by change (!(a.life o .dead || b.life o .dead)) = true; rw [dead]; rfl⟩)))
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl
      (by change (!(a.refs o || b.refs o)) = true; rw [Bool.eq_false_iff.mpr has]; rfl))))

theorem precise_add (s : Slots Facts) (split) {x : Facts} (before : s.all Precise)
    (next : Precise x) : (s.add (widen allow) split x).all Precise := by
  cases s with
  | empty => exact next
  | one a =>
    simp only [Slots.add]
    split
    · exact ⟨before,next⟩
    · exact precise_join before next
  | two a b =>
    simp only [Slots.add]
    split
    · exact ⟨before.1,precise_join before.2 next⟩
    · exact ⟨precise_join before.1 next,before.2⟩

theorem precise_fold {es : List (Exit Facts)} {k : Key} (split)
    (groups : Groups Facts) (initial : (groups k).all Precise)
    (all : ∀ e ∈ es, e.key = k → Precise e.state) :
    (es.foldl (enter (widen allow) split) groups k).all Precise := by
  induction es generalizing groups with
  | nil => exact initial
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    · simp only [enter]
      split
      · rename_i same
        exact precise_add _ _ initial (all e List.mem_cons_self same.symm)
      · exact initial
    · exact fun x mem => all x (List.mem_cons_of_mem _ mem)

theorem all_current {es : List Branch} {k : Key} (split)
    (valid : ∀ e ∈ es, e.key = k → e.state.access.current e.state.heap ∧
      e.state.access.allocation.present e.state.heap.shared) :
    accepted (summarize es allow split k) := by
  have good : (summarize es allow split k).all Precise := by
    apply precise_fold split (fun _ => .empty) trivial
    intro f mem same
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
    exact (precise_leaf (valid e inside same).1 (valid e inside same).2)
  unfold accepted
  generalize summarize es allow split k = slots at good ⊢
  cases slots
  · trivial
  · exact fun o => (good.2 o).2.1
  · exact ⟨fun o => (good.1.2 o).2.1,fun o => (good.2.2 o).2.1⟩

end Practical.Storage
