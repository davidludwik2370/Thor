import P3PlaceProofs

namespace Production.Standard.Calls.Decision
open PartC
set_option autoImplicit false
set_option maxHeartbeats 2000000

-- All comparisons use signed mathematical values. In particular no
-- endpoint is incremented at the largest signed value.
theorem bounds (x lo hi : BitVec 64) (closed : Bool) :
    truth closed x lo hi = true ↔ lo.toInt ≤ x.toInt ∧
      (if closed then x.toInt ≤ hi.toInt else x.toInt < hi.toInt) := by
  cases closed <;> simp [truth]

theorem reversed (x lo hi : BitVec 64) (closed : Bool) (back : hi.toInt < lo.toInt) :
    truth closed x lo hi = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [bounds] at h
  cases closed <;> simp at h <;> omega

theorem ordered (x lo hi : BitVec 64) (closed : Bool) (rest : List Datum) :
    inside closed (.number hi :: .number lo :: .number x :: rest) =
    some (.flag (truth closed x lo hi) :: rest) := by rfl

-- A control walk with no output, call to a tool, shared read, write,
-- allocation, release or fault. Each hop is the source machine's own
-- next instruction. Its source site may be observable in a trace.
inductive Quiet (fs : Package) : State → State → Prop
  | same (s) : Quiet fs s s
  | hop {s t u p} : next? fs s = some (.advance p none t) → Quiet fs t u → Quiet fs s u

variable {fs : Package}

def atCode (f : Frame) (saved : List Frame) (outer : List Scope)
    (code : List Step) (vs : List Datum) : State :=
  ⟨{f with scopes := ⟨code,[]⟩::outer,stack := vs,returning := false},saved⟩

-- Do not accidentally unwind a surrounding loop or deferred action.
theorem discardPrefix (f saved outer) (skip vs : List Datum) (rest : List Step) :
    Quiet fs (atCode f saved outer (List.replicate skip.length .discard ++ rest) (skip ++ vs))
      (atCode f saved outer rest vs) := by
  induction skip with
  | nil => exact .same _
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.cons_append]
    exact .hop rfl ih

theorem skipPlan (c : Check) (dst : List Parallel.Destination) (terms : List Node)
    (skip : terms.map Node.text = ["break"]) :
    armWrites c dst terms = some (List.replicate
      ((dst.map fun d => !d.capture.isEmpty).count true) .discard) := by
  simp [armWrites,skip]

-- After a matching label the selector is still on the stack. Execute
-- the actual break plan, pop the temporary scope, and resume the
-- original continuation. All saved frames and variable cells survive.
theorem skipAll (c : Check) (dst : List Parallel.Destination) (terms : List Node)
    (code : List Step) (skip : terms.map Node.text = ["break"])
    (planned : armWrites c dst terms = some code)
    (f : Frame) (saved : List Frame) (outer : List Scope)
    (key : Datum) (addresses vs : List Datum)
    (arity : addresses.length = (dst.map fun d => !d.capture.isEmpty).count true) :
    Quiet fs (atCode f saved outer (.discard :: code) (key :: addresses ++ vs))
      ⟨{f with scopes := outer,stack := vs,returning := false},saved⟩ := by
  rw [skipPlan _ _ _ skip,← arity] at planned
  cases planned
  have pops := discardPrefix (fs := fs) f saved outer (key::addresses) vs []
  rw [List.length_cons,List.replicate_succ,List.append_nil] at pops
  have finish : ∀ {a b : State}, Quiet fs a b → ∀ (u : State),
      next? fs b = some (.advance none none u) → Quiet fs a u := by
    intro a b walk
    induction walk with
    | same => exact fun u final => .hop final (.same u)
    | hop h _ ih => exact fun u final => .hop h (ih u final)
  exact finish pops _ rfl

-- A selector stays below the expression being tested. Its code need
-- never be replayed even when a label itself has effects.
theorem savedKey (f saved outer) (key : Datum) (vs : List Datum) (rest : List Step) :
    Quiet fs (atCode f saved outer (.duplicate::rest) (key::vs))
      (atCode f saved outer rest (key::key::vs)) :=
  .hop rfl (.same _)

-- The selected arm alone gets an activation. The other code is absent
-- from the continuation, even if that code would have trapped.
theorem select (f : Frame) (saved outer) (p : Site) (yes no rest : List Step)
    (pending : List (Site × Site)) (b : Bool) (vs : List Datum) :
    Quiet fs
      ⟨{f with scopes := ⟨.branch p yes no::rest,pending⟩::outer,stack := .flag b::vs, returning := false},saved⟩
      (atCode f saved (⟨rest,pending⟩::outer) (if b then yes else no) vs) :=
  .hop rfl (.same _)

-- Each path is a suspension. Even when the fallback was written first
-- it is only reached through the false edges of all ordinary tests.
theorem first (p : Path) (ps : List Path) (fallback : List Step) :
    let more := ladder ps fallback
    ladder (p::ps) fallback = governing p.test (p.result ++ more) ++
      [.branch p.loc (.discard::p.result) more] := by rfl

theorem exhausted (fallback : List Step) : ladder [] fallback = .discard::fallback := rfl

end Production.Standard.Calls.Decision
