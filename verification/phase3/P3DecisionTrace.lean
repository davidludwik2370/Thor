import P3DecisionProofs

namespace Production.Standard.Calls.Decision
open PartC Flow
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {fs : Package} {s q : State} {p : Option Site}

-- Connect the local control lemmas to both projections of the common
-- machine. Each internal hop is silent at every choice and any heap.
theorem quietMove (h : Heap) (n : Nat) (hop : next? fs s = some (.advance p none q)) :
    perform (machine fs) h ((machine fs).next s n) =
      .inr ⟨p,none,none,h,q⟩ := by
  change perform (machine fs) h ((next? fs s).getD _) = _
  rw [hop]
  rfl

theorem Quiet.runtime (walk : Quiet fs s q) (h : Heap) :
    Steps (motion (machine fs)) (h,s) [] (h,q) := by
  induction walk with
  | same => exact .nil _
  | @hop a b _ pos step _ ih =>
    have go : motion (machine fs) (h,a) (.advance none (h,b)) := by
      refine ⟨⟨pos,none,none,h,b⟩,⟨0,quietMove h 0 step⟩,?_,rfl,rfl⟩
      intro x bad
      cases bad
    exact .cons go ih

theorem Quiet.reachable (walk : Quiet fs s q) (h : Heap) (before : List Site)
    (seen : Vetting.Reach (memory (machine fs)) (h,s) before) :
    ∃ added, Vetting.Reach (memory (machine fs)) (h,q) (before ++ added) := by
  induction walk generalizing before with
  | same => exact ⟨[],by simpa using seen⟩
  | @hop a b _ pos step _ ih =>
    have go : (memory (machine fs)).step (h,a) pos none (h,b) :=
      ⟨⟨pos,none,none,h,b⟩,⟨0,quietMove h 0 step⟩,rfl,rfl,rfl⟩
    obtain ⟨tail,proof⟩ := ih _ (.next seen go (by intro x bad; cases bad))
    exact ⟨pos.toList ++ tail,by simpa only [List.append_assoc] using proof⟩

theorem Quiet.transit {a b c : State} (x : Quiet fs a b) (y : Quiet fs b c) : Quiet fs a c := by
  induction x with
  | same => exact y
  | hop h _ ih => exact .hop h (ih y)

-- At a comma the first answer determines whether later labels are
-- attempted. A skip retains the true value, a miss consumes the false
-- one. Neither case removes the saved selector.
theorem comma (f saved outer) (vs : List Datum) (more rest : List Step) (b : Bool) :
    Quiet fs (atCode f saved outer (.short true more::rest) (.flag b::vs))
      (if b then atCode f saved outer rest (.flag true::vs)
       else atCode f saved outer (more ++ rest) vs) := by
  cases b <;> exact .hop rfl (.same _)

-- A ladder with already decided predicates has first-match semantics
-- independently of the number of arms. Stop just before the result
-- body, permitting arbitrary effects, early returns and faults there.
abbrev Answer := Site × Bool × List Step

def path (a : Answer) : Path := ⟨a.1,[.push (.flag a.2.1)],a.2.2⟩

def chosen (as : List Answer) (fallback : List Step) :=
  ((as.find? fun a => a.2.1).map fun a => a.2.2).getD fallback

private theorem pushed (b : Bool) (rest : List Step) :
    governing [.push (.flag b)] rest = [.push (.flag b)] := by
  unfold governing
  split <;> rfl

theorem priority (f saved outer) (vs : List Datum) (key : Datum)
    (as : List Answer) (fallback : List Step) :
    ∃ empty : List Scope,
      (∀ scope ∈ empty, scope.todo = [] ∧ scope.cleanup = []) ∧
      Quiet fs (atCode f saved outer (ladder (as.map path) fallback) (key::vs))
        (atCode f saved (empty ++ outer) (chosen as fallback) vs) := by
  induction as generalizing outer with
  | nil => exact ⟨[],by simp,.hop rfl (.same _)⟩
  | cons a as ih =>
    rcases a with ⟨loc, test, result⟩
    rw [List.map_cons,ladder]
    simp only [path,pushed,List.cons_append,List.nil_append]
    cases test with
    | true =>
      refine ⟨[⟨[],[]⟩],by simp,?_⟩
      exact .hop rfl (.hop rfl (.hop rfl (.same _)))
    | false =>
      obtain ⟨empty,clean,walk⟩ := ih (⟨[],[]⟩::outer)
      refine ⟨empty ++ [⟨[],[]⟩],?_,?_⟩
      · simp only [List.mem_append,List.mem_singleton]
        rintro scope (here|rfl)
        · exact clean scope here
        · exact ⟨rfl,rfl⟩
      · rw [List.append_assoc]
        exact .hop rfl (.hop rfl walk)

end Production.Standard.Calls.Decision
