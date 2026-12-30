import StorageGraph

namespace Practical.Storage.Aliases
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open Production.Standard.Graph
set_option autoImplicit false

-- A record graph has one fixed-width image per allocation. An embedded
-- field stays in that image. To leave it, require the pointer provenance
-- to have survived reading that image (not merely the numerical address).
def backedEdge (h : Heap) (width : Nat) (x : Ref) (y : Ref) : Bool :=
  origin x == origin y ||
    (image h width (origin x)).any fun v => (Standard.Graph.children v).contains (origin y)

def recordedEdges (h : Heap) (t : Table) (width : Nat) (seen : List Node) :=
  seen.all fun x => (edges h t x).any fun s =>
    s.todo.all (fun y => backedEdge h width x.1 y.1) &&
    s.links.all (fun l => backedEdge h width x.1 l.2.base)

theorem next_cell {h width root x y} (path : Standard.Graph.Path h width root (origin x))
    (edge : backedEdge h width x y) : Standard.Graph.Path h width root (origin y) := by
  rcases Bool.or_eq_true_iff.mp edge with same | hit
  · rwa [← beq_iff_eq.mp same]
  · cases found : image h width (origin x) with
    | none => simp [found] at hit
    | some v =>
      rw [found,Option.any_some] at hit
      exact .next path found (List.contains_iff_mem.mp hit)

variable {h : Heap} {t : Table} {width limit : Nat} {seen : List Node} {x y : Node}

theorem physical_path (ok : check h t limit [x] seen)
    (raw : recordedEdges h t width seen) (visit : Reach h t [x] y) :
    Standard.Graph.Path h width (origin x.1) (origin y.1) := by
  induction visit with
  | root mem => cases List.mem_singleton.mp mem; exact .here
  | @child a b s prior edge mem ih =>
    have yes := List.all_eq_true.mp raw a (recorded ok prior).1
    rw [edge,Option.any_some] at yes
    exact next_cell ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 _ mem)

theorem physical_region (ok : check h t limit [x] seen)
    (raw : recordedEdges h t width seen) (visit : Reach h t [x] y)
    {s l} (got : edges h t y = some s) (target : l ∈ s.links) :
    Standard.Graph.Path h width (origin x.1) (origin l.2.base) := by
  have yes := List.all_eq_true.mp raw y (recorded ok visit).1
  rw [got,Option.any_some] at yes
  exact next_cell (physical_path ok raw visit)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 _ target)

def Linked (h : Heap) (t : Table) (x : Node) (r : Ref) :=
  ∃ y, Reach h t [x] y ∧ (r = y.1 ∨ ∃ s l, edges h t y = some s ∧ l ∈ s.links ∧ r = l.2.base)

theorem all_links (ok : check h t limit [x] seen)
    (raw : recordedEdges h t width seen) {r} (source : Linked h t x r) :
    Standard.Graph.Path h width (origin x.1) (origin r) := by
  obtain ⟨a,visit,rfl|⟨s,l,got,mem,rfl⟩⟩ := source
  · exact physical_path ok raw visit
  · exact physical_region ok raw visit got mem

-- Success supplies the actual allocation and fill steps, fresh cells and
-- alias equivalence via Copy. Neither a source fault nor an unsupported
-- representation can be used as proof that a copy succeeded.
theorem clone_cells (ok : check h t limit [x] seen)
    (s : Standard.Blocks.Script) (f : Standard.Graph.Frame)
    (raw : recordedEdges h t f.size seen) (dst : Nat) (fresh : Fresh h) :
    Fails s (scanAt s h f (origin x.1) (.copy dst) ⟨[origin x.1],[]⟩) ∨
    ∃ cs k m, Copy s f h (origin x.1) dst cs k m ∧
      ∀ r, Linked h t x r → origin r ∈ keys cs := by
  rcases deepclone s f h (origin x.1) dst fresh rfl with fault|⟨cs,k,m,copy⟩
  · exact .inl fault
  · exact .inr ⟨cs,k,m,copy,fun _ src => (copy.liveSet _).mpr (all_links ok raw src)⟩

theorem dispose_aliases (ok : check h t limit [x] seen)
    (s : Standard.Blocks.Script) (f : Standard.Graph.Frame)
    (raw : recordedEdges h t f.size seen) :
    Fails s (scanAt s h f (origin x.1) .dispose ⟨[origin x.1],[]⟩) ∨
    ∃ k, Steps (Standard.Flow.motion (Standard.Blocks.machine s))
      (scanAt s h f (origin x.1) .dispose ⟨[origin x.1],[]⟩) [] (k,f.rest) ∧
      ∀ r, Linked h t x r → ∀ a : AccessPath, sameAllocation r a.allocation.base →
        (selected k a).life (idOf a) = .dead ∧
        ∀ es, observe k a ∈ es → ∀ split, ¬permitsBranch es (observe k a).key split := by
  rcases deepfree s f h (origin x.1) rfl with bad|⟨k,steps,effect⟩
  · exact .inl bad
  refine .inr ⟨k,steps,?_⟩
  intro r reaches a same
  have gone : ¬live k.shared a.allocation.base := fun alive =>
    ((effect _).mp alive).2 _ (all_links ok raw reaches) same
  exact ⟨(expired (a := a) gone).1,
    fun _ mem split pass => deny_expired mem gone _ split pass.2⟩

end Practical.Storage.Aliases
