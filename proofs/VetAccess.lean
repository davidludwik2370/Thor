/-
The checked, ordinary-buffer fragment of Thor vet. No third-party imports.
Run with "lean --run proofs/VetAccess.lean" to emit the Rust decision table.

An identity denotes one allocation generation. Headers are immutable snapshots.
The front end supplies normalized offsets, allocation identities and extents,
and a trace tree containing every possible continuation. A terminal bounds
trap has no successor. An unsupported fact never establishes a successful step.
-/
import Std
namespace VetAccess

inductive Op where
  | access | project | release
  deriving DecidableEq, Repr

inductive Decision where
  | allow | trap | reject | unknown
  deriving DecidableEq, Repr

open Decision

-- "valid" means an in-bounds element, a valid subrange or the entire
-- allocation respectively. Only ordinary nonempty heap owners enter release.
def check (op : Op) (valid live : Bool) : Decision :=
  match op with
  | .access => if !valid then trap else if live then allow else reject
  | .project => if !valid then trap else if live then allow else unknown
  | .release => if !live then reject else if valid then allow else unknown

structure View where
  id : Nat
  start : Nat
  len : Nat
  deriving Repr

abbrev Extent := Nat → Nat
abbrev Heap := Nat → Bool
def Fits (size : Extent) (v : View) := v.start + v.len ≤ size v.id
def retire (h : Heap) (id : Nat) : Heap := fun i => if i = id then false else h i

def subview (v : View) (lo hi : Nat) : View :=
  ⟨v.id, v.start + lo, hi - lo⟩

theorem allowed (op : Op) (valid live : Bool) :
    check op valid live = allow ↔ valid = true ∧ live = true := by
  cases op <;> cases valid <;> cases live <;> decide

theorem project_preserves (size : Extent) (h : Heap) (v : View) (lo hi : Nat)
    (hv : Fits size v)
    (ok : check .project (decide (lo ≤ hi ∧ hi ≤ v.len)) (h v.id) = allow) :
    Fits size (subview v lo hi) ∧ (subview v lo hi).id = v.id ∧ h v.id = true := by
  simp [allowed] at ok
  simp [Fits, subview] at hv ⊢
  exact ⟨by omega, ok.2⟩

theorem access_within (size : Extent) (h : Heap) (v : View) (i : Nat)
    (hv : Fits size v)
    (ok : check .access (decide (i < v.len)) (h v.id) = allow) :
    h v.id = true ∧ v.start + i < size v.id := by
  simp [allowed] at ok
  unfold Fits at hv
  exact ⟨ok.2, by omega⟩

theorem release_exact (size : Extent) (h : Heap) (v : View) :
    check .release (decide (v.start = 0 ∧ v.len = size v.id)) (h v.id) = allow ↔
      h v.id = true ∧ v.start = 0 ∧ v.len = size v.id := by
  simp [allowed, and_comm]

theorem all_aliases_retired (h : Heap) (owner copy : View) (same : copy.id = owner.id)
    (i : Nat) (inside : i < copy.len) (whole : Bool) :
    check .access (decide (i < copy.len)) (retire h owner.id copy.id) = reject ∧
    check .release whole (retire h owner.id copy.id) = reject := by
  simp [check, retire, same, inside]

theorem unrelated_preserved (h : Heap) (a b : Nat) (different : a ≠ b) :
    retire h a b = h b := by simp [retire, Ne.symm different]

-- Trees are already elaborated. Branches overapproximate runtime choices.
-- 'gap' stands for any omitted continuation, including exhausted search.
inductive Tree where
  | done
  | gap
  | fork (a b : Tree)
  | step (op : Op) (id : Nat) (valid : Bool) (rest : Tree)

def certifies (h : Heap) : Tree → Bool
  | .done => true
  | .gap => false
  | .fork a b => certifies h a && certifies h b
  | .step op id valid rest =>
    match check op valid (h id) with
    | .allow => certifies (if op = .release then retire h id else h) rest
    | .trap => true
    | _ => false

-- Independent safety predicate. Bounds failures stop before the memory
-- operation. A release has no such guard. It must consume one whole live owner.
def Safe (h : Heap) : Tree → Prop
  | .done => True
  | .gap => False
  | .fork a b => Safe h a ∧ Safe h b
  | .step .release id valid rest => valid = true ∧ h id = true ∧ Safe (retire h id) rest
  | .step .access id valid rest | .step .project id valid rest =>
      valid = true → h id = true ∧ Safe h rest

theorem exact_on_trees (t : Tree) (h : Heap) : certifies h t = true ↔ Safe h t := by
  induction t generalizing h with
  | done | gap => simp [certifies, Safe]
  | fork _ _ left right => simp [certifies, Safe, left, right]
  | step op id valid rest ih =>
    cases op <;> cases valid <;> cases hl : h id <;>
      simp [certifies, check, Safe, hl, ih]

-- A second level models variables rather than presupposing that the trace
-- producer always picked the right allocation after a copy or a slice.
-- Each input slot initially holds a well-formed view. Dead views may exist.
abbrev Env := Nat → View
def bind (e : Env) (dst : Nat) (v : View) : Env :=
  fun k => if k = dst then v else e k

def WellFormed (size : Extent) (e : Env) : Prop := ∀ k, Fits size (e k)

theorem bind_preserves {size : Extent} {e : Env} {v : View}
    (dst : Nat) (wf : WellFormed size e) (fits : Fits size v) :
    WellFormed size (bind e dst v) := by
  intro k
  by_cases eq : k = dst
  · simpa [bind, eq] using fits
  · simpa [bind, eq] using wf k

inductive Plan where
  | done
  | gap
  | fork (a b : Plan)
  | copy (dst src : Nat) (next : Plan)
  | slice (dst src lo hi : Nat) (next : Plan)
  | useAt (src i : Nat) (next : Plan)
  | free (src : Nat) (next : Plan)

-- A header copy does not read the payload. A trap makes its suffix unreachable.
def lower (size : Extent) (e : Env) : Plan → Tree
  | .done => .done
  | .gap => .gap
  | .fork a b => .fork (lower size e a) (lower size e b)
  | .copy dst src next => lower size (bind e dst (e src)) next
  | .slice dst src lo hi next =>
    .step .project (e src).id (decide (lo ≤ hi ∧ hi ≤ (e src).len))
      (lower size (bind e dst (subview (e src) lo hi)) next)
  | .useAt src i next =>
    .step .access (e src).id (decide (i < (e src).len)) (lower size e next)
  | .free src next =>
    .step .release (e src).id
      (decide ((e src).start = 0 ∧ (e src).len = size (e src).id)) (lower size e next)

-- The specification also requires the effective address/subrange to fit the
-- original allocation. It never calls check, lower or certifies.
def PlanSafe (size : Extent) (e : Env) (h : Heap) : Plan → Prop
  | .done => True
  | .gap => False
  | .fork a b => PlanSafe size e h a ∧ PlanSafe size e h b
  | .copy dst src next => PlanSafe size (bind e dst (e src)) h next
  | .slice dst src lo hi next =>
    (lo ≤ hi ∧ hi ≤ (e src).len) →
      h (e src).id = true ∧ Fits size (subview (e src) lo hi) ∧
      PlanSafe size (bind e dst (subview (e src) lo hi)) h next
  | .useAt src i next =>
    i < (e src).len →
      h (e src).id = true ∧ (e src).start + i < size (e src).id ∧ PlanSafe size e h next
  | .free src next =>
    ((e src).start = 0 ∧ (e src).len = size (e src).id) ∧ h (e src).id = true ∧
      PlanSafe size e (retire h (e src).id) next

theorem exact_on_plans (size : Extent) (e : Env) (h : Heap) (p : Plan)
    (wf : WellFormed size e) :
    certifies h (lower size e p) = true ↔ PlanSafe size e h p := by
  rw [exact_on_trees]
  induction p generalizing e h with
  | done | gap => simp [lower, Safe, PlanSafe]
  | fork a b aih bih => simp [lower, Safe, PlanSafe, aih e h wf, bih e h wf]
  | copy dst src next ih => exact ih _ h (bind_preserves dst wf (wf src))
  | useAt src i next ih =>
    simp only [lower, Safe, decide_eq_true_eq, PlanSafe, ih e h wf]
    apply forall_congr'
    intro ok
    have inside : (e src).start + i < size (e src).id :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left ok _) (wf src)
    simp [inside]
  | slice dst src lo hi next ih =>
    simp only [lower, Safe, decide_eq_true_eq, PlanSafe]
    apply forall_congr'
    intro ok
    have fits : Fits size (subview (e src) lo hi) := by
      have old := wf src
      simp only [Fits, subview] at old ⊢
      omega
    simp [fits, ih _ h (bind_preserves dst wf fits)]
  | free src next ih =>
    simp [lower, Safe, PlanSafe, ih e (retire h (e src).id) wf]

-- A failed safety certificate is not a witness. Stop at the first gap,
-- checked trap or fork (the arms of a fork need not both be feasible).
-- In particular a stale subview and a *live* partial release are gaps.
def rejects (h : Heap) : Tree → Bool
  | .step op id valid rest =>
    match check op valid (h id) with
    | .reject => true
    | .allow => rejects (if op = .release then retire h id else h) rest
    | _ => false
  | _ => false

-- Independent of the operation table. A definite fault must be reached
-- through an uninterrupted straight-line prefix with every guard satisfied.
def Fault (size : Extent) (e : Env) (h : Heap) : Plan → Prop
  | .done | .gap | .fork _ _ => False
  | .copy dst src next => Fault size (bind e dst (e src)) h next
  | .slice dst src lo hi next =>
    (lo ≤ hi ∧ hi ≤ (e src).len) ∧ h (e src).id = true ∧
      Fault size (bind e dst (subview (e src) lo hi)) h next
  | .useAt src i next =>
    i < (e src).len ∧ (h (e src).id = false ∨ Fault size e h next)
  | .free src next =>
    h (e src).id = false ∨ ((e src).start = 0 ∧ (e src).len = size (e src).id) ∧
      Fault size e (retire h (e src).id) next

theorem rejection_exact (size : Extent) (e : Env) (h : Heap) (p : Plan) :
    rejects h (lower size e p) = true ↔ Fault size e h p := by
  induction p generalizing e h with
  | done | gap | fork => simp [lower, rejects, Fault]
  | copy dst src next ih => exact ih _ _
  | slice dst src lo hi next ih =>
    by_cases ok : lo ≤ hi ∧ hi ≤ (e src).len <;> cases live : h (e src).id <;>
      simp [lower, rejects, check, Fault, live, ok, ih]
  | useAt src i next ih =>
    by_cases ok : i < (e src).len <;> cases live : h (e src).id <;>
      simp [lower, rejects, check, Fault, live, ok, ih]
  | free src next ih =>
    by_cases ok : (e src).start = 0 ∧ (e src).len = size (e src).id <;>
      cases live : h (e src).id <;> simp [lower, rejects, check, Fault, live, ok, ih]

theorem rejection_excludes_certificate (t : Tree) (h : Heap) :
    rejects h t = true → certifies h t = false := by
  induction t generalizing h with
  | step op id valid rest ih =>
    cases effect : check op valid (h id) <;> simp [rejects, certifies, effect]
    exact ih _
  | _ => simp [rejects]

-- A differential test, independent of the generated Rust match. Two fresh
-- buffers are the only initialized slots. Every other slot is assigned before
-- use. The printer is test infrastructure, outside the proof boundary.
def initial (k : Nat) : View := ⟨k, 0, 4⟩
def sizes (_ : Nat) : Nat := 4
def liveInputs (k : Nat) : Bool := decide (k < 2)

theorem initial_fits : WellFormed sizes initial := by
  intro k
  simp [Fits, sizes, initial]

def fixture (p : Plan) : Bool := certifies liveInputs (lower sizes initial p)

theorem fixture_exact (p : Plan) : fixture p = true ↔ PlanSafe sizes initial liveInputs p :=
  exact_on_plans sizes initial liveInputs p initial_fits

def statements : Plan → Option String
  | .done => some ""
  | .gap | .fork _ _ => none
  | .copy dst src next => do
    return s!"x{dst} := x{src}; " ++ (← statements next)
  | .slice dst src lo hi next => do
    return s!"x{dst} := x{src}[{lo}:{hi}]; " ++ (← statements next)
  | .useAt src i next => do
    return s!"_ = x{src}[{i}]; " ++ (← statements next)
  | .free src next => do
    return s!"delete(x{src}); " ++ (← statements next)

def emitFixture (p : Plan) : IO Unit := do
  let some body := statements p | throw (IO.userError "Unsupported fixture")
  let verdict := if fixture p then "safe"
                 else if rejects liveInputs (lower sizes initial p) then "unsafe"
                 else "undetermined"
  IO.println s!"{verdict}\t{body}"

def fixtures : IO Unit := do
  for owner in [0, 1] do
    for released in [0, 1] do
      let other := 1 - released
      let through := fun rest => Plan.slice 2 owner 1 4 (.copy 3 2 (.slice 4 3 1 3 rest))
      for offset in [0, 1, 2] do
        let readAfter : Plan := .free released (.useAt 4 offset (.free other .done))
        emitFixture (through readAfter)
        emitFixture (through (.useAt 4 offset (.free released (.free other .done))))
      emitFixture (through (.free released (.slice 5 4 0 1 (.useAt 5 0 (.free other .done)))))
      emitFixture (through (.free released (.slice 5 4 0 3 (.useAt 5 0 (.free other .done)))))
      emitFixture (through (.free released (.free 4 .done)))
      emitFixture (.copy 2 owner (.free released (.free 2 .done)))

-- Print every possible input rather than relying on an unchecked default.
def rustOp : Op → String
  | .access => "Access"
  | .project => "Project"
  | .release => "Release"

def rustResult : Decision → String
  | .allow => "Allow"
  | .trap => "Trap"
  | .reject => "Reject"
  | .unknown => "Unknown"

end VetAccess
open VetAccess

def main (args : List String) : IO Unit := do
  if args == ["--fixtures"] then
    return ← fixtures
  IO.println "// Generated by lean --run proofs/VetAccess.lean. Do not edit."
  IO.println "#[derive(Clone, Copy)]\npub(super) enum Op { Access, Project, Release }"
  IO.println "#[derive(Clone, Copy)]\npub(super) enum Decision { Allow, Trap, Reject, Unknown }"
  IO.println "pub(super) fn check(op: Op, valid: bool, live: bool) -> Decision {"
  IO.println "    match (op, valid, live) {"
  for op in [Op.access, Op.project, Op.release] do
    for valid in [false, true] do
      for live in [false, true] do
        IO.println s!"        (Op::{rustOp op}, {valid}, {live}) => Decision::{rustResult (check op valid live)},"
  IO.println "    }\n}"
