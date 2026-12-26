import P3BlockSteps

/- A conservation and progress argument for arbitrary arena chains.
   owned lists the logical allocations, including management cells.
   Returning a management cell to a parent that cannot reclaim it
   individually moves its ownership. The final drain still releases it. -/
namespace Production.Standard.Arena
open PartC
set_option autoImplicit false

def Linked (bound : Nat) : Stack → Prop
  | [] => True
  | r::rs => 0 < r.depth ∧ r.depth ≤ bound ∧ r.parent = current rs ∧ Linked r.depth rs

def owned : Stack → List Window
  | [] => []
  | r::rs => r.blocks ++ r.management :: owned rs

variable {rs : Stack} {d : Nat}

theorem installed (ok : Linked d rs) (pos : 0 < d) (p w) :
    Linked d (install rs p d w) ∧ owned (install rs p d w) = w :: owned rs :=
  ⟨⟨pos,Nat.le_refl _,rfl,ok⟩,rfl⟩

theorem borrowed (w : Window) (start count out) (view : w.project start count true = some out) :
    out.owner = none ∧ out.base.generation = w.base.generation := by
  unfold Window.project at view
  split at view <;> cases view
  exact ⟨rfl,rfl⟩

theorem retained (ok : Linked d rs) (w) : Linked d (retain rs w) := by
  cases rs <;> exact ok

theorem newBlock {r : Region} (w) :
    owned (retain (r::rs) w) = w :: owned (r::rs) ∧
    current (retain (r::rs) w) = current (r::rs) :=
  ⟨rfl,rfl⟩

theorem saved {r : Region} (ok : Linked d (r::rs)) :
    r.parent = current rs := ok.2.2.1

theorem corrupt {r : Region} (empty : r.blocks = []) (mismatch : r.parent ≠ current rs) :
    unwind r.depth (r::rs) = .inconsistent := by
  simp [unwind,empty,mismatch]

inductive Drains (depth : Nat) : Stack → List Window → Stack → Prop where
  | done {s} : unwind depth s = .leave → Drains depth s [] s
  | release {s next p w freed last} : unwind depth s = .free p w next →
      Drains depth next freed last → Drains depth s (w::freed) last
  | restore {s next p parent freed last} : unwind depth s = .returnTo p parent next →
      Drains depth next freed last → Drains depth s freed last

-- Each step either releases a logical allocation or removes one
-- region from the active chain. No numeric search bound is used.
theorem progress {rs : Stack} (ok : Linked (d+1) rs) :
    ∃ released left, Drains (d+1) rs released left ∧
      owned rs = released ++ owned left ∧ Linked d left := by
  match rs with
  | [] => exact ⟨[],[],.done rfl,rfl,trivial⟩
  | r::rest =>
    obtain ⟨pos,bound,parent,below⟩ := ok
    by_cases low : r.depth < d+1
    · exact ⟨[],r::rest,.done (by simp [unwind,low]),rfl,⟨pos,by omega,parent,below⟩⟩
    have top : r.depth = d+1 := by omega
    rw [top] at below
    cases blocks : r.blocks with
    | cons w ws =>
      let next := {r with blocks := ws}::rest
      have chain : Linked (d+1) next := ⟨pos,bound,parent,by rw [top];exact below⟩
      have shrinks : (owned next).length + next.length <
          (owned (r::rest)).length + (r::rest).length := by simp [next,owned,blocks]
      obtain ⟨freed,left,ran,held,valid⟩ := progress chain
      refine ⟨w::freed,left,.release (p := r.site) ?_ ran,?_,valid⟩
      · simp [unwind,top,blocks,next]
      · rw [List.cons_append,← held]
        simp [next,owned,blocks]
    | nil =>
      match hrest : rest with
      | [] =>
        refine ⟨[r.management],[],.release (p := r.site) ?_ (.done rfl),?_,trivial⟩
        · simp [unwind,top,blocks,parent,current]
        · simp [owned,blocks]
      | q::qs =>
        let next := retain (q::qs) r.management
        have chain : Linked (d+1) next := retained below _
        have shrinks : (owned next).length + next.length <
            (owned (r::q::qs)).length + (r::q::qs).length := by
          simp [next,owned,retain,blocks]
        obtain ⟨freed,left,ran,held,valid⟩ := progress chain
        refine ⟨freed,left,.restore (p := r.site) (parent := q.management.base) ?_ ran,?_,valid⟩
        · simp [unwind,top,blocks,parent,current,next]
        · rw [← held]
          simp [next,owned,retain,blocks]
termination_by (owned rs).length + rs.length
decreasing_by all_goals first | exact shrinks | rw [hrest]; exact shrinks

theorem root (ok : Linked 1 rs) : Drains 1 rs (owned rs) [] := by
  obtain ⟨released,left,ran,eq,final⟩ := progress (d := 0) ok
  cases left with
  | nil =>
    simp [owned] at eq
    rw [eq]
    exact ran
  | cons r more =>
    obtain ⟨pos,zero,_⟩ := final
    omega

end Production.Standard.Arena
