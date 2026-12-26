import ThorStageProgram
import ThorHelpers

/- One result register per helper. A divergence carries the prefix so far.
   Storage and observable effects (including cleanup) belong to W. -/
namespace ThorHelperEffects
variable {W A B C : Type}

inductive Step (W A : Type) where
  | ok (w : W) (a : A)
  | leave (kind : Nat) (w : W)
  | diverge (w : W)
  deriving DecidableEq

abbrev Act (W A : Type) := W → Step W A

def bind (r : Step W A) (k : A → Act W B) : Step W B :=
  match r with
  | .ok w a => k a w
  | .leave n w => .leave n w
  | .diverge w => .diverge w

theorem chain (r : Step W A) (f : A → Act W B) (g : B → Act W C) :
    bind (bind r f) g = bind r (fun a w => bind (f a w) g) := by
  cases r <;> rfl

-- Code 4 is reserved by the invocation machine for an observation
-- that stops inside a callee. A real helper error must settle. Conversely
-- a pending callback still owns its capture, so do not unwind yet.
def failureCode (n : Nat) := if n = 4 then 1 else n

theorem settled (n) : failureCode n ≠ 4 := by
  unfold failureCode
  split <;> omega

def close (release : W → W) : Step W A → Step W A
  | .ok w a => .ok (release w) a
  | .leave n w => .leave n (if n = 4 then w else release w)
  | .diverge w => .diverge w

theorem lifo (outer inner : W → W) (x : Step W A) :
    close outer (close inner x) = close (outer ∘ inner) x := by
  cases x with
  | leave n w => by_cases h : n = 4 <;> simp [close,h]
  | _ => rfl

theorem suspended (release : W → W) (w) :
    close release (.leave 4 w : Step W A) = .leave 4 w := rfl

theorem released (release : W → W) (w err) :
    close release (.leave (failureCode err) w : Step W A) =
      .leave (failureCode err) (release w) := by simp [close,settled]

-- A descriptor may report success with a short (even empty) view.
structure Receipt where
  count : Nat
  failed : Bool
  deriving DecidableEq

def fits (limit bytes rows : Nat) := decide (rows ≤ limit / max 1 bytes)

theorem extent (limit bytes rows) :
    fits limit bytes rows ↔ rows ≤ limit ∧ rows * bytes ≤ limit := by
  simp only [fits,decide_eq_true_eq,Nat.le_div_iff_mul_le (by omega : 0 < max 1 bytes)]
  cases bytes with
  | zero => simp
  | succ b =>
    rw [Nat.max_eq_right (by omega)]
    exact ⟨fun h => ⟨Nat.le_trans (Nat.le_mul_of_pos_right rows (by omega)) h,h⟩,And.right⟩

def supplied (limit bytes rows : Nat) (r : Receipt) :=
  fits limit bytes rows && !r.failed && r.count == rows

theorem usable (limit bytes rows r) : supplied limit bytes rows r ↔
    rows ≤ limit ∧ rows * bytes ≤ limit ∧ r.failed = false ∧ r.count = rows := by
  simp [supplied,extent,and_assoc]

theorem refused (limit bytes rows) (p : 0 < rows) :
    supplied limit bytes rows ⟨0,false⟩ = false := by
  simp [supplied,Nat.ne_of_lt p]

-- If the read borrows the destination, a grow invalidates the old
-- generation. A private buffer holds the same elements independently.
def appendView (buf : List A) (off n : Nat) (grows copied : Bool) : Option (List A) :=
  let snapshot := if copied then some ((buf.drop off).take n) else none
  let old := if grows then none else some buf
  let src := snapshot.or (old.map (fun xs => (xs.drop off).take n))
  src.map (buf ++ ·)

theorem overlap (buf : List A) (off n : Nat) (grows : Bool) :
    appendView buf off n grows grows = some (buf ++ (buf.drop off).take n) ∧
    (appendView buf off n grows false = none ↔ grows = true) := by
  cases grows <;> simp [appendView]

theorem preserved (buf : List A) (off n : Nat) (grows : Bool) :
    appendView buf off n grows true = some (buf ++ (buf.drop off).take n) := by
  cases grows <;> rfl

-- The private builder has one outer owner. A slice/string takes
-- an exact-size copy, while a dynamic container moves its backing.
inductive Sink where | copy | move deriving DecidableEq
inductive Event where | acquire | release | deliver deriving DecidableEq

def publish (mode : Sink) (limit bytes : Nat) (r : Receipt) (xs : List A) :
    Option (List A) × List Event :=
  match mode with
  | .move => (some xs,[.deliver])
  | .copy =>
    if supplied limit bytes xs.length r then
      (some (xs.take r.count),[.acquire,.release,.deliver])
    else (none,[.release])

theorem transfer (mode limit bytes r) (xs : List A) :
    publish mode limit bytes r xs =
      if mode = .move then (some xs,[.deliver])
      else if xs.length ≤ limit ∧ xs.length*bytes ≤ limit ∧
              r.failed = false ∧ r.count = xs.length then
        (some xs,[.acquire,.release,.deliver])
      else (none,[.release]) := by
  cases mode
  · simp only [publish,usable]
    split <;> simp_all
  · rfl

-- The specification builds the result by concatenating successful
-- contributions. The emitted loop passes a private builder forward.
def join : List (Act W (List A)) → Act W (List A)
  | [],w => .ok w []
  | f::fs,w => bind (f w) fun xs u =>
    bind (join fs u) fun ys v => .ok v (xs ++ ys)

def push : List (Act W (List A)) → List A → Act W (List A)
  | [],rev,w => .ok w rev.reverse
  | f::fs,rev,w =>
    match f w with
    | .ok u xs => push fs (xs.reverse ++ rev) u
    | .leave k u => .leave k u
    | .diverge u => .diverge u

theorem builder (fs : List (Act W (List A))) (rev w) :
    push fs rev w = bind (join fs w) (fun xs u => .ok u (rev.reverse ++ xs)) := by
  induction fs generalizing rev w with
  | nil => simp [push,join,bind]
  | cons f fs ih =>
    cases e : f w <;> simp only [push,join,e,bind]
    rw [ih]
    cases join fs _ <;> simp [bind]

theorem stream (fs : List (Act W (List A))) (w) : push fs [] w = join fs w := by
  rw [builder]
  cases join fs w <;> rfl

-- The same statement holds for an arbitrary changed traversal when
-- each lowered item implements its own source action.
theorem compiled (read : A → Act W (List C)) (run : B → Act W (List C))
    (lower : A → B) (h : ∀ a, run (lower a) = read a) (xs : List A) (w) :
    push ((xs.map lower).map run) [] w = join (xs.map read) w := by
  rw [stream,List.map_map,show run ∘ lower = read from funext h]

end ThorHelperEffects
