import P3GeneralGatherVisits

/- Failure is an execution prefix ending at the original trap. Do not
   turn a user panic into a failed allocation, synthesize return values,
   roll back user effects, or unwind pending frames past a panic. -/
namespace Production.Standard.General.Gather
open PartC Control
set_option autoImplicit false
variable {α : Type} {p : Project α}

def Panics (p : Project α) (cmd : Term α) (h : Heap) (n : Nat) (xs : List Effect)
    (site : Site) (reason : String) (k : Heap) (j : Nat) : Prop :=
  ∀ fs, ∃ pending, Steps (Flow.motion p.machine) (config p h cmd fs n) xs
    (config p k (trap site reason) pending j)

theorem halt {cmd h n xs site reason k j} (stop : Panics p cmd h n xs site reason k j)
    (fs : List (Frame α)) :
    ∃ last, Steps (Flow.motion p.machine) (config p h cmd fs n) xs last ∧
      Flow.motion p.machine last (.halt (.trapped site reason) k.shared) := by
  obtain ⟨pending,steps⟩ := stop fs
  exact ⟨_,steps,trapStops p site reason k pending j⟩

theorem userPanic {cmd h n xs site reason k j} (stop : Panics p cmd h n xs site reason k j)
    (next : List α → Term α) :
    Panics p (.bind cmd next) h n xs site reason k j := by
  intro fs
  obtain ⟨pending,steps⟩ := stop (.thenDo next::fs)
  exact ⟨pending,.cons (out := none) (silent _ rfl) steps⟩

theorem beforePanic {cmd h n xs vs g i next ys site reason k j}
    (first : Runs p cmd h n xs (.normal vs) g i)
    (after : Panics p (next vs) g i ys site reason k j) :
    Panics p (.bind cmd next) h n (xs ++ ys) site reason k j := by
  intro fs
  obtain ⟨pending,rest⟩ := after fs
  have pop : Steps (Flow.motion p.machine)
      (config p g (.finish (.normal vs)) (.thenDo next::fs) i) ys
      (config p k (trap site reason) pending j) :=
    .cons (out := none) (silent _ rfl) rest
  exact ⟨pending,.cons (out := none) (silent _ rfl) (stepsTrans (first _) pop)⟩

-- The caller of this rule supplies the outstanding outer allocations
-- in release order, including a partial exact-length result if present.
-- A second release of the same allocation cannot satisfy CanEnd.
def discard (site : Site) : List Window → Term α
  | [] => skip
  | w::ws => .action (.release site w (discard site ws))

def retireAll (h : Heap) (ws : List Window) := ws.foldl (fun k w => retire k w.base) h

inductive Disposable : Heap → List Window → Prop where
  | nil (h) : Disposable h []
  | cons {h w ws} (free : Authority.CanEnd h w)
      (rest : Disposable (retire h w.base) ws) : Disposable h (w::ws)

theorem dispose {h ws} (ok : Disposable h ws) (site n) :
    Runs p (discard site ws) h n [] (.normal []) (retireAll h ws) n := by
  induction ok with
  | nil => exact finish _ _ _
  | @cons h w ws free rest ih =>
    intro fs
    refine .cons (out := none) ?_ (ih fs)
    refine ⟨⟨site,some (.release w),none,retire h w.base,
      State.mk (discard site ws) fs n⟩,⟨0,rfl⟩,?_,rfl,rfl⟩
    intro a hit _
    cases hit
    exact free

theorem survivors (h : Heap) (ws : List Window) (r : Ref) :
    live (retireAll h ws).shared r ↔ live h.shared r ∧
      ∀ w ∈ ws, ¬sameAllocation w.base r := by
  induction ws generalizing h with
  | nil => simp [retireAll]
  | cons a ws ih =>
    change live (retireAll (retire h a.base) ws).shared r ↔ _
    rw [ih]
    simp only [retire,releasedViews,List.forall_mem_cons,and_assoc]

def failureMessage := "Comprehension allocation failed"

-- Valid at any insertion and at finalization, even after an arbitrary
-- prefix of successful insertions. The continuation is never entered.
theorem allocation {b : Iteration.Builder α} {action h n xs buf status g i ws}
    (attempt : Runs p action h n xs (.normal [buf,status]) g i)
    (failed : b.test [status] = false) (site : Site)
    (owned : Disposable g ws) (outer : b.release buf = discard site ws)
    (next : α → Term α) :
    Panics p (Iteration.checked b site action next) h n xs site failureMessage
      (retireAll g ws) i := by
  unfold Iteration.checked
  rw [← List.append_nil xs]
  apply beforePanic attempt
  simp only [failed,Bool.false_eq_true,↓reduceIte,outer,Control.sequence]
  exact beforePanic (dispose owned site i) (fun fs => ⟨fs,.nil _⟩)

-- A throwing operand of a map entry never executes its successor.
theorem keyPanic {key h n xs site reason k j}
    (stop : Panics p key h n xs site reason k j) (value : Term α) :
    Panics p (Iteration.pair key value) h n xs site reason k j := userPanic stop _

theorem valuePanic {key h n xs vs g i value ys site reason k j}
    (first : Runs p key h n xs (.normal vs) g i)
    (stop : Panics p value g i ys site reason k j) :
    Panics p (Iteration.pair key value) h n (xs ++ ys) site reason k j :=
  beforePanic first (userPanic stop _)

end Production.Standard.General.Gather
