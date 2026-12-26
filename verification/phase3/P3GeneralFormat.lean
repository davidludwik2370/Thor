import P3GeneralDecimal
import P3GeneralExact

namespace Production.Standard.General.Formatting
open PartC Control ThorHelperText Interpolation
set_option autoImplicit false

inductive LifetimeMode where
  | transient
  | named
  | retained
  | manual
  deriving DecidableEq

variable {α : Type} {p : Project α}

-- Each piece emits to the current destination before the next starts.
-- 'snapshot' copies a borrowed logical number before a width expression
-- may mutate its storage. Shallow operands preserve their identities.
structure Hole (α : Type) where
  value : Term α
  snapshot : List α → Term α
  minWidth : Term α
  format : List α → List α → Term α
  cleanup : List α → Term α

def evaluate (f : Hole α) : Term α :=
  .bind f.value fun vs => .bind (f.snapshot vs) fun saved =>
    .ensure (.bind f.minWidth (f.format saved)) (fun _ => f.cleanup saved)

theorem ordered {f : Hole α} {h n xs a k j ys b t l zs c u i ws vs v o rs q z}
    (value : Runs p f.value h n xs (.normal a) k j)
    (snapshot : Runs p (f.snapshot a) k j ys (.normal b) t l)
    (minimum : Runs p f.minWidth t l zs (.normal c) u i)
    (emit : Runs p (f.format b c) u i ws (.normal vs) v o)
    (done : Runs p (f.cleanup b) v o rs (.normal []) q z) :
    Runs p (evaluate f) h n (xs ++ (ys ++ ((zs ++ ws) ++ rs))) (.normal vs) q z :=
  bind value (bind snapshot (unwind (bind minimum emit) done))

def interpolate (pieces : List (Term α)) (finalize : Term α) (mode : LifetimeMode)
    (use release : List α → Term α) : Term α :=
  sequence (pieces.foldr sequence skip) (.bind finalize fun vs =>
    if mode == .transient then .ensure (use vs) (fun _ => release vs) else use vs)

-- Output destinations use bytes. A returned view retains only the
-- destination's authority. Padding, in contrast, is counted in runes.
def into (w : Window) (offset : Nat) (bs : ThorInput.Bytes) : Option Window :=
  if w.mutable then w.project offset bs.length false else none

theorem borrowed {w off bs view} (written : into w off bs = some view) (h : Heap) :
    off + bs.length ≤ w.size ∧ ¬view.owns h.shared := by
  unfold into at written
  split at written
  · exact ⟨by unfold Window.project at written; split at written <;> simp_all,
      viewNotOwner written _⟩
  · contradiction

end Production.Standard.General.Formatting
