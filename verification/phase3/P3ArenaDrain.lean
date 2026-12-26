import P3ArenaProofs

/- Connect the stack argument to the instructions issued by the
   interpreter. The trace states which permissions the heap must check.
   It does not silently assume that a release is legal. -/
namespace Production.Standard.Arena
open PartC Blocks
set_option autoImplicit false

inductive Emitted : State → List Window → State → Prop where
  | pop {s t} : step s = .advance none none t → Emitted s [] t
  | free {s p w t ws final} : step s = .release p w t →
      Emitted t ws final → Emitted s (w::ws) final
  | restore {s p t ws final} : step s = .advance (some p) none t →
      Emitted t ws final → Emitted s ws final

def ready (s : State) (outer : List ScopeFrame) (rs : Stack) (tail : List Stmt) : State :=
  {s with frames := ⟨tail,[]⟩::outer, binding := none, arenas := rs}

def left (s : State) (outer : List ScopeFrame) (rs : Stack) : State :=
  {s with frames := outer, binding := none, arenas := rs}

theorem retiring (s : State) (outer rs tail)
    (done : s.returning = true ∨ tail = []) :
    step (ready s outer rs tail) = drain (ready s outer rs tail) outer := by
  rcases done with yes | rfl
  · simp only [step,ready,yes]
  · cases eq : s.returning <;> simp only [step,ready,eq]

theorem issued {rs released final depth} (trace : Drains depth rs released final)
    (s : State) (outer tail) (size : depth = outer.length + 1)
    (done : s.returning = true ∨ tail = []) :
    Emitted (ready s outer rs tail) released (left s outer final) := by
  induction trace generalizing tail with
  | done stop =>
    apply Emitted.pop
    rw [retiring s outer _ tail done]
    unfold drain
    rw [size] at stop
    simp only [ready,stop,left]
  | @release _ _ p _ _ _ hit _ ih =>
    refine .free (p := p) ?_ (ih [] (.inr rfl))
    rw [retiring s outer _ tail done]
    unfold drain
    rw [size] at hit
    simp only [ready,hit]
  | @restore _ _ p _ _ _ hit _ ih =>
    refine .restore (p := p) ?_ (ih [] (.inr rfl))
    rw [retiring s outer _ tail done]
    unfold drain
    rw [size] at hit
    simp only [ready,hit]

theorem onExit {rs} (s : State) (tail) (done : s.returning = true ∨ tail = [])
    (ok : Linked 1 rs) :
    Emitted (ready s [] rs tail) (owned rs) (left s [] []) :=
  issued (root ok) s [] tail rfl done

end Production.Standard.Arena
