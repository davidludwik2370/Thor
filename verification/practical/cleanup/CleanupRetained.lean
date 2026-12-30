import CleanupRows
import StorageClone
import StorageSets
import StorageEffects

namespace Practical.Cleanup.Retained
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open Production.Standard.Graph
open Practical.Storage Aliases
open Standard.Contracts.Containers
set_option autoImplicit false

variable {h k : Heap} {t : Table} {limit fuel : Nat} {x : Node} {seen : List Node}

-- The worklist and the actual free sequence may encounter sharing.
-- Count physical generations, regardless of how many edges lead to them.
theorem disposal (pass : Aliases.audited h t limit fuel x = some seen)
    (s : Standard.Blocks.Script) (f : Standard.Graph.Frame)
    (raw : Aliases.recordedEdges h t f.size seen) :
    Fails s (scanAt s h f (origin x.1) .dispose ⟨[origin x.1],[]⟩) ∨
    ∃ cs, (keys cs).Nodup ∧ Steps (Standard.Flow.motion (Standard.Blocks.machine s))
      (scanAt s h f (origin x.1) .dispose ⟨[origin x.1],[]⟩) [] (releaseCells h cs,f.rest) ∧
      (∀ r, r ∈ keys cs ↔ Standard.Graph.Path h f.size (origin x.1) r) ∧
      ∀ r, Linked h t x r → (keys cs).count (origin r) = 1 := by
  rcases Standard.Graph.finite s h f (origin x.1) .dispose rfl with bad | ⟨cells,border,search⟩
  · exact .inl bad
  rcases frees s f h cells with bad | done
  · exact .inl (bad.before search)
  refine .inr ⟨cells,border.distinct,stepsTrans search done,exactReach border,?_⟩
  intro r link
  exact Settlement.count_one border.distinct ((exactReach border _).mpr
    (Aliases.all_links (Aliases.traversal pass).1 raw link))

theorem copied (pass : Aliases.audited h t limit fuel x = some seen)
    (s : Standard.Blocks.Script) (f : Standard.Graph.Frame)
    (raw : Aliases.recordedEdges h t f.size seen) (dst : Nat) (fresh : Fresh h) :
    Fails s (scanAt s h f (origin x.1) (.copy dst) ⟨[origin x.1],[]⟩) ∨
    ∃ cs k m, Copy s f h (origin x.1) dst cs k m ∧
      ∀ r, Linked h t x r → (keys cs).count (origin r) = 1 := by
  rcases Aliases.clone_cells (Aliases.traversal pass).1 s f raw dst fresh with bad|⟨cs,k,m,c,all⟩
  · exact .inl bad
  exact .inr ⟨cs,k,m,c,fun r linked => Settlement.count_one c.once (all r linked)⟩

open Production.Standard.General.Source.Raw.Sets

theorem ticket {ws} (ran : Releases h ws k) (r : Ref)
    (away : ∀ w ∈ ws, ¬sameAllocation w.base r) :
    k.shared.owners.lookup (origin r) = h.shared.owners.lookup (origin r) := by
  induction ran with
  | nil => rfl
  | @next h w ws k _ _ ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp away
    exact (ih tail).trans (retired_frame h (r := r) (s := w.base)
      (fun eq => one ⟨eq.1.symm,eq.2.symm⟩)).2

-- A shallow copy of a key never extends the lifetime of its backing.
theorem afterRelease {e : Gather.Layout} {ws} (ran : Releases h ws k) {key : Key e}
    (old : Keys.backed h key) :
    Keys.backed k key ↔ ∀ i r, (i,r) ∈ key.stored.contents.raw.references →
      ∀ w ∈ ws, ¬sameAllocation w.base r := by
  constructor
  · exact fun next i r mem => ((remaining ran r).mp (next i r mem).1).2
  intro away i r mem
  obtain ⟨live,epoch⟩ := old i r mem
  exact ⟨(remaining ran r).mpr ⟨live,away i r mem⟩,(ticket ran r (away i r mem)).trans epoch⟩

theorem combineKeys {e : Gather.Layout} {same : Compare e} {op inPlace xs ys out ws}
    (left : ∀ a ∈ xs, Keys.backed h a) (right : ∀ b ∈ ys, Keys.backed h b)
    (result : combine same op inPlace xs ys out) (ran : Releases h ws k) :
    ∀ z ∈ out, Keys.backed k z ↔ ∀ i r, (i,r) ∈ z.stored.contents.raw.references →
      ∀ w ∈ ws, ¬sameAllocation w.base r :=
  fun z mem => afterRelease ran (Keys.algebra_keeps left right result z mem)

end Practical.Cleanup.Retained
