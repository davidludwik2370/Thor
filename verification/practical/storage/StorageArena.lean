import StorageSequence
import P3ArenaHeap

namespace Practical.Storage.Regions
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Standard.Arena Standard.Blocks
set_option autoImplicit false

-- A successful claim either creates the management record or supplies
-- another owned block to the innermost live arena. No block is stranded
-- by retaining into an empty stack. Refusal leaves the state unchanged.
inductive Builds : Heap → Stack → List Window → Prop
  | entry {h} : Fresh h → Builds h [] []
  | openRegion {h rs ws} (prev : Builds h rs ws) (p : Site) {key}
    (ticket : Nat) (v : Value) (ok : Space.Grantable h key) :
    Builds (claim h key ticket v).2 (install rs p 1 (claim h key ticket v).1)
      ((claim h key ticket v).1::ws)
  | addBlock {h r rs ws} (prev : Builds h (r::rs) ws) {key}
    (ticket : Nat) (v : Value) (ok : Space.Grantable h key) :
    Builds (claim h key ticket v).2 (retain (r::rs) (claim h key ticket v).1)
      ((claim h key ticket v).1::ws)
  | refused {h rs ws} : Builds h rs ws → Builds h rs ws

structure Stock (h : Heap) (ws : List Window) : Prop where
  fresh : Fresh h
  titles : ∀ w ∈ ws, Production.Authority.CanEnd h w
  unique : ws.Pairwise fun a b => ¬sameAllocation a.base b.base

theorem transport {h k : Heap} {w : Window} (ok : Production.Authority.CanEnd h w)
    (keep : Frame h k w.base) (free : freeOfLoans k.shared w.base) :
    Production.Authority.CanEnd k w := by
  have eq := root_eq ok.1
  obtain ⟨obj,tags⟩ := keep
  rw [eq] at obj tags
  exact ⟨by simpa only [Window.owns,obj,tags] using ok.1,free⟩

theorem pushed {h ws key} (stock : Stock h ws) (ok : Space.Grantable h key)
    (ticket : Nat) (v : Value) :
    Stock (claim h key ticket v).2 ((claim h key ticket v).1::ws) := by
  have age (w) (mem : w ∈ ws) : w.base.generation < h.next := by
    obtain ⟨val,eq,_⟩ := (stock.titles w mem).1.2.2.2
    obtain ⟨l,r,found,_⟩ := List.lookup_eq_some_iff.mp eq
    exact stock.fresh (w.base,val) (by rw [found];simp)
  refine ⟨(claimFresh ok.1 key ticket v).1,?_,List.pairwise_cons.mpr
    ⟨fun w mem overlap => Nat.ne_of_lt (age w mem) overlap.2.symm,stock.unique⟩⟩
  intro w mem
  rcases List.mem_cons.mp mem with rfl|inside
  · exact ⟨⟨rfl,rfl,⟨ticket,rfl,by simp [claim]⟩,v,by simp [claim],rfl⟩,ok.2⟩
  · exact transport (stock.titles w inside) (allocated_frame (age w inside) _ _ _)
      (stock.titles w inside).2

theorem linked {h rs ws} (run : Builds h rs ws) :
    Linked 1 rs ∧ owned rs = ws ∧ Stock h ws := by
  induction run with
  | entry fresh => exact ⟨trivial,rfl,fresh,by simp,by simp⟩
  | openRegion _ p ticket v ok ih =>
    obtain ⟨link,eq,stock⟩ := ih
    rw [← eq] at stock ⊢
    exact ⟨(installed link (by decide) _ _).1,rfl,pushed stock ok ticket v⟩
  | addBlock _ ticket v ok ih =>
    exact ⟨Standard.Arena.retained ih.1 _,by rw [← ih.2.1]; rfl,pushed ih.2.2 ok ticket v⟩
  | refused _ ih => exact ih

-- Every free in the emitted script satisfies the real authority check.
theorem drain (script : Script) {s ws final} (code : Emitted s ws final)
    {h} (stock : Stock h ws) :
    Steps (Standard.Flow.motion (machine script)) (h,s) [] (after h ws,final) := by
  let m := machine script
  induction code generalizing h with
  | @pop s t cmd =>
    let e : Standard.Flow.Move m := ⟨none,none,none,h,t⟩
    have forward : Standard.Flow.motion m (h,s) (.advance none (h,t)) := by
      refine ⟨e,⟨0,?_⟩,by intro a eq; contradiction,rfl,rfl⟩
      change Standard.Flow.perform m h (step s) = _
      rw [cmd]; rfl
    exact .cons forward (.nil _)
  | @restore s p t ws final cmd _ ih =>
    let e : Standard.Flow.Move m := ⟨some p,none,none,h,t⟩
    have forward : Standard.Flow.motion m (h,s) (.advance none (h,t)) := by
      refine ⟨e,⟨0,?_⟩,by intro a eq; contradiction,rfl,rfl⟩
      change Standard.Flow.perform m h (step s) = _
      rw [cmd]; rfl
    exact .cons forward (ih stock)
  | @free s p w t ws final cmd _ ih =>
    let e : Standard.Flow.Move m := ⟨some p,some (.release w),none,retire h w.base,t⟩
    have pairs := List.pairwise_cons.mp stock.unique
    have left : Stock (retire h w.base) ws := by
      refine ⟨fun x mem => stock.fresh x (List.mem_filter.mp mem).1,?_,pairs.2⟩
      intro u mem
      have ok := stock.titles u (List.mem_cons_of_mem _ mem)
      exact transport ok (retired_frame _ (fun same =>
        pairs.1 u mem ⟨same.1.symm,same.2.symm⟩)) ok.2
    have forward : Standard.Flow.motion m (h,s) (.advance none (retire h w.base,t)) := by
      refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
      · change Standard.Flow.perform m h (step s) = _
        rw [cmd]; rfl
      · intro a eq
        cases eq
        exact fun _ => stock.titles w (List.mem_cons_self ..)
    exact .cons forward (ih left)

theorem cleanup {h rs ws} (run : Builds h rs ws) (script : Script) (s : State) (tail)
    (done : s.returning = true ∨ tail = []) :
    Steps (Standard.Flow.motion (machine script)) (h,ready s [] rs tail) []
      (after h ws,left s [] []) ∧
    (∀ r, live (after h ws).shared r ↔ lifetime h ws r) ∧
    (∀ w ∈ ws, ∀ a : AccessPath, sameAllocation w.base a.allocation.base →
      (selected (after h ws) a).life (idOf a) = .dead ∧ ∀ i n, ¬a.read (after h ws) i n) := by
  obtain ⟨link,eq,stock⟩ := linked run
  have code := onExit s tail done link
  rw [eq] at code
  refine ⟨drain script code stock,changed h ws,?_⟩
  intro w mem a same
  have gone : ¬live (after h ws).shared a.allocation.base :=
    fun present => ((changed ..).mp present).2 w mem same
  exact ⟨(expired gone).1,(expired gone).2.2⟩

end Practical.Storage.Regions
