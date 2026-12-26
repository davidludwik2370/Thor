/- Success-path contracts for thor:basic. Element operations, allocator
   provenance and SDK parsing are parameters. Do not infer sort stability,
   sequential callback purity, hash injectivity, or equal column lengths. -/
namespace ThorCollections

def mapped (f : α → α) (xs : List α) :=
  (xs.foldl (fun acc x => f x :: acc) []).reverse

theorem map_order (f : α → α) (xs : List α) : mapped f xs = xs.map f := by
  simp [mapped]

-- Fold without reassociation or any arithmetic assumptions.
def reduce (step : α → β → α) (acc : α) : List β → α
  | [] => acc
  | x :: xs => reduce step (step acc x) xs

theorem pieces (step : α → β → α) (acc : α) (xs ys : List β) :
    reduce step acc (xs ++ ys) = reduce step (reduce step acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih _

def stop (identity : Bool) : List Bool → Bool
  | [] => identity
  | x :: xs => if x = identity then stop identity xs else x

theorem short (identity : Bool) (xs : List Bool) :
    stop identity xs = identity ↔ ∀ x ∈ xs, x = identity := by
  induction xs with
  | nil => simp [stop]
  | cons x xs ih => by_cases h : x = identity <;> simp [stop,h,ih]

def orderedCopy [DecidableEq α] (less : α → α → Bool) (src out : List α) : Bool :=
  decide (src.Perm out) && decide (out.Pairwise (fun x y => less y x = false))

theorem sorted [DecidableEq α] (less : α → α → Bool) (src out : List α)
    (ok : orderedCopy less src out) :
    src.length = out.length ∧ (∀ x, src.count x = out.count x) ∧
    out.Pairwise (fun x y => less y x = false) := by
  simp only [orderedCopy, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.length_eq, ok.1.count_eq, ok.2⟩

-- Two lanes suffice by induction over nested pairs of named columns.
def row (xs : List α) (ys : List β) (i : Nat) :=
  xs[i]?.bind (fun x => ys[i]?.map (fun y => (x,y)))

theorem zip (xs : List α) (ys : List β) (i : Nat) :
    (xs.zip ys)[i]? = row xs ys i := by
  induction xs generalizing ys i with
  | nil => simp [row]
  | cons x xs ih =>
    cases ys with
    | nil => simp [row]
    | cons y ys => cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem shortest (xs : List α) (ys : List β) :
    (xs.zip ys).length = min xs.length ys.length := List.length_zip

-- Generation and interior byte offset. All owners are in the supported
-- clone subgraph. The base is fresh above the original generation range.
abbrev Ref := Nat × Nat
abbrev Edges := Ref → Nat → Option Ref

def move (base : Nat) (r : Ref) : Ref := (base+r.1,r.2)

def cloned (base : Nat) (graph : Edges) : Edges := fun r field =>
  if r.1 < base then none else (graph (r.1-base,r.2) field).map (move base)

def follow (g : Edges) (r : Ref) : List Nat → Option Ref
  | [] => some r
  | f::fs => (g r f).bind (fun next => follow g next fs)

-- No acyclicity assumption. Two paths end at the same interior location
-- exactly when their relocated paths do, for any finite observation.
theorem topology (g : Edges) (base : Nat) (r : Ref) (path : List Nat) :
    follow (cloned base g) (move base r) path = (follow g r path).map (move base) := by
  induction path generalizing r with
  | nil => rfl
  | cons f fs ih =>
    have step : cloned base g (move base r) f = (g r f).map (move base) := by
      simp [cloned, move, Nat.not_lt_of_ge (Nat.le_add_right base r.1)]
    simp only [follow, step]
    cases g r f with
    | none => rfl
    | some x => exact ih x

theorem alias (base : Nat) (r s : Ref) : move base r = move base s ↔ r = s := by
  cases r; cases s; simp [move]

def destroy (arena : Nat) (live : List (Nat × Nat)) :=
  live.filter (fun entry => entry.1 != arena)

theorem scoped_arena (arena : Nat) (live : List (Nat × Nat)) (x : Nat × Nat) :
    x ∈ destroy arena live ↔ x ∈ live ∧ x.1 ≠ arena := by
  simp [destroy]

-- Input is the canonical byte stream after the schema has selected
-- observable fields. Chunk boundaries in this sequential fold are invisible.
theorem hash_chunks (step : α → UInt8 → α) (seed : α) (parts : List (List UInt8)) :
    parts.foldl (reduce step) seed = reduce step seed parts.flatten := by
  induction parts generalizing seed with
  | nil => rfl
  | cons x xs ih => simp [ih,pieces]

-- A conversion must preserve the optional status as well as the value.
def parsed [DecidableEq α] (p : String → α × Bool) (text : String) (x : α) (ok : Bool) :=
  decide (p text = (x,ok))

theorem status [DecidableEq α] (p : String → α × Bool) (s : String) (x : α) (ok : Bool)
    (h : parsed p s x ok) : (p s).1 = x ∧ (p s).2 = ok := by
  rw [of_decide_eq_true h]; exact ⟨rfl,rfl⟩

end ThorCollections
