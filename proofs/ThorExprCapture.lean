import ThorExprScope

/- A helper has its own zero-based namespace. Its actuals are relative to
   the parent namespace. Slot numbers denote locations, never their current
   contents. The enclosing language supplies the immutability of value params. -/
namespace ThorExprCapture
open ThorInput ThorEvaluation ThorExprScope

inductive IR where
  | literal (ds : Bytes)
  | slot (n : Nat)
  | neg (x : IR)
  | call (f : Bytes) (x : IR)
  | replace (f : Bytes) (i j : Nat)
  | helper (actuals : List Nat) (base : Nat) (key : IR)
  deriving Repr, DecidableEq

abbrev Frame := Nat → Nat

def close (ρ : Frame) : Term → IR
  | .literal ds => .literal ds
  | .localRef i => .slot (ρ i)
  | .neg x => .neg (close ρ x)
  | .call f x => .call f (close ρ x)
  | .replace f i j => .replace f (ρ i) (ρ j)
  | .subscript i x =>
    let ids := layout (i :: free x)
    .helper (ids.map ρ) (ids.idxOf i) (close (fun j => ids.idxOf j) x)

def frame (missing : Nat) (σ : Frame) (args : List Nat) : Frame :=
  fun j => σ (args[j]?.getD missing)

def decode (missing : Nat) (σ : Frame) : IR → Code
  | .literal ds => .number (decimal ds)
  | .slot i => .slot (σ i)
  | .neg x => .minus (decode missing σ x)
  | .call f x => .apply f (decode missing σ x)
  | .replace f i j => .change f (σ i) (σ j)
  | .helper args i x =>
    let inner := frame missing σ args
    .access (inner i) (decode missing inner x)

theorem actual {i : Nat} {xs : List Nat} (h : i ∈ xs) (ρ : Frame) :
    (xs.map ρ)[xs.idxOf i]? = some (ρ i) := by
  have lt := List.idxOf_lt_length_iff.mpr h
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem environment (t : Term) (missing : Nat) (ρ σ : Frame)
    (inv : ∀ i ∈ free t, σ (ρ i) = i) :
    decode missing σ (close ρ t) = lower t := by
  induction t generalizing ρ σ with
  | literal => rfl
  | localRef i => simp only [close,decode,lower,inv i (by simp [free])]
  | replace f i j =>
    simp only [close,decode,lower,inv i (by simp [free]),inv j (by simp [free])]
  | call _ _ ih | neg _ ih => simp only [close,decode,lower,ih ρ σ inv]
  | subscript i x ih =>
    let ids := layout (i :: free x)
    have inner : ∀ j ∈ i :: free x, frame missing σ (ids.map ρ) (ids.idxOf j) = j := by
      intro j hj
      have mem : j ∈ ids := (member j _).mpr hj
      rw [frame, actual mem]
      exact inv j hj
    simp only [close,decode,lower]
    rw [inner i (by simp)]
    rw [ih (fun j => ids.idxOf j) (frame missing σ (ids.map ρ))
      (fun j h => inner j (List.mem_cons_of_mem _ h))]

def compiled (t : Term) := decode 0 id (close id t)

theorem exactCode (t : Term) : compiled t = lower t :=
  environment t 0 id id (fun _ _ => rfl)

theorem value (m : Bounds) (f : Calls) (t : Term) :
    execute m f (compiled t) = evaluate m f t := by rw [exactCode,expression]

theorem address (m : Bounds) (f : Calls) (t : Term) :
    pointer m f (compiled t) = destination m f t := by rw [exactCode,pinning]

theorem simultaneous (m : Bounds) (f : Calls) (left right : List Term) :
    emit m f (left.map compiled) (right.map compiled) = parallel m f left right := by
  rw [show compiled = lower from funext exactCode, ThorEvaluation.assignment]

end ThorExprCapture
