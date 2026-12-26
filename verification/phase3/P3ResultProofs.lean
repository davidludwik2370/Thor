import P3DecisionProofs

namespace Production.Standard.Calls.Results
open PartC Production.Standard.Calls.Decision
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- The arity is unrestricted. Only the producer's prefix is reversed.
theorem flip (xs more : List Datum) :
    Parallel.arrange (List.replicate xs.length false) (xs ++ more) =
      some (xs.reverse ++ more) := by
  have flat (ys : List Datum) :
      Parallel.weave (List.replicate ys.length false) ys [] = some ys := by
    induction ys with
    | nil => rfl
    | cons v vs ih => simp [List.replicate_succ, Parallel.weave, ih]
  have h := flat xs.reverse
  rw [List.length_reverse] at h
  have count (n : Nat) : (List.replicate n false).count true = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  simp [Parallel.arrange,count,h]

theorem paired (xs below : List Datum) :
    (Parallel.arrange (List.replicate xs.length false) xs.reverse).bind
        (fun returned => Parallel.arrange (List.replicate xs.length false) (returned ++ below)) =
      some (xs.reverse ++ below) := by
  have h := flip xs.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  rw [h, Option.bind_some,flip]

variable (fs : Package) (f : Frame) (saved : List Frame)
  (p : Site) (remaining : List Step) (pending : List (Site × Site)) (outer : List Scope)

-- The empty successful branch passes the payload to the continuation
-- without executing any part of the failure path.
theorem success (failure : List Step) (stack : List Datum) :
    Decision.Quiet fs
      ⟨{f with scopes := ⟨.branch p [] failure::remaining,pending⟩::outer,
               stack := .flag true::stack, returning := false},saved⟩
      ⟨{f with scopes := ⟨remaining,pending⟩::outer,stack,returning := false},saved⟩ :=
  .hop rfl (.hop rfl (.same _))

-- On a miss, discard exactly the payload before the first fallback.
-- Addresses of pending writes and surrounding operands are untouched.
theorem miss (defaults : List Step) (payload rest : List Datum) :
    Decision.Quiet fs
      ⟨{f with scopes := ⟨.branch p [] (List.replicate payload.length .discard ++ defaults)
                  ::remaining,pending⟩::outer,
               stack := .flag false::(payload ++ rest), returning := false},saved⟩
      (atCode f saved (⟨remaining,pending⟩::outer) defaults rest) :=
  .hop rfl (discardPrefix f saved _ payload rest defaults)

-- Normal propagation abandons every operand of the current expression.
-- It reads the current slots (without re-evaluating their initializers)
-- and preserves deferred work in all scopes, including the current one.
theorem early (slots : List Site) (prior : List Datum)
    (bound : slots.mapM (fun key => f.cells.lookup key) = some prior) :
    advance ⟨f,saved⟩ (.abort p (.propagate slots)) remaining pending outer fs =
      some (.advance p none ⟨{f with scopes := ⟨remaining,pending⟩::outer, stack := prior ++ [.flag false], returning := true},saved⟩) := by
  simp only [advance,bound]
  rfl

theorem unwind (slot : Site) (w : Window) (live : f.cells.lookup slot = some (.view w)) :
    next? fs ⟨{f with scopes := ⟨remaining,(p,slot)::pending⟩::outer, returning := true},saved⟩ =
      some (.release p w ⟨{f with scopes := ⟨[],pending⟩::outer, returning := true},saved⟩) := by
  simp [next?,live,releaseValue,chunk,Datum.storage]

theorem failed (message : String) :
    advance ⟨f,saved⟩ (.abort p (.panic message)) remaining pending outer fs =
      some (.stop (.trapped p message)) := rfl

end Production.Standard.Calls.Results
