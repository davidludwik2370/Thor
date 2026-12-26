import P3GeneralTable

namespace Production.Standard.General.Table.Native
set_option autoImplicit false
variable {K : Type}

-- For keys without an equivalence-class identity use Odin's native
-- key test at each lookup. A table iteration visits occurrences, not
-- equivalence classes. Each step reads an already-evaluated operand.
structure Keys (K : Type) where
  same : K → K → Bool
  replaceRepresentative : Bool

def found (k : Keys K) (x : K) (xs : List K) := xs.any (k.same x)
def insert (k : Keys K) (x : K) : List K → List K
  | [] => [x]
  | a :: rest => if k.same x a then (if k.replaceRepresentative then x else a)::rest
                 else a :: insert k x rest

def remove (k : Keys K) (x : K) : List K → List K
  | [] => []
  | a :: rest => if k.same x a then rest else a :: remove k x rest

def addAll (k : Keys K) (rows : List K) := rows.foldl (fun xs x => insert k x xs) []
def toggle (k : Keys K) (xs : List K) (x : K) :=
  if found k x xs then remove k x xs else insert k x xs

-- The in-place target already exists. An out-of-place operation
-- creates a new table and never places a deep-copy obligation on keys.
def apply (k : Keys K) (a b : List K) (inPlace : Bool) (op : Op) :=
  let left := if inPlace then a else addAll k a
  match op with
  | .union => b.foldl (fun xs x => insert k x xs) left
  | .intersection =>
    if inPlace then a.foldl (fun xs x => if found k x b then xs else remove k x xs) a
    else addAll k (a.filter fun x => found k x b)
  | .difference =>
    if inPlace then b.foldl (fun xs x => remove k x xs) a
    else addAll k (a.filter fun x => !(found k x b))
  | .symmetric => b.foldl (toggle k) left

def combine (k : Keys K) (a b result : List K) (inPlace : Bool) (op : Op) :=
  ∃ x y, x.Perm a ∧ y.Perm b ∧ result.Perm (apply k x y inPlace op)

def equal (k : Keys K) (a b : List K) :=
  a.length == b.length && a.all (fun x => found k x b)

theorem witnesses (k : Keys K) (a b : List K) (inPlace : Bool) (op : Op) :
    combine k a b (apply k a b inPlace op) inPlace op :=
  ⟨a,b,.refl _,.refl _,.refl _⟩

theorem noMatch (k : Keys K) (x : K) (xs : List K) (missing : found k x xs = false) :
    insert k x xs = xs ++ [x] ∧ remove k x xs = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    simp [found] at missing
    have result := ih (by simpa [found] using missing.2)
    simp [insert,remove,missing.1,result]

theorem contents (k : Keys K) (x : K) (xs : List K) (hit : found k x xs = true) :
    (insert k x xs).length = xs.length := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    cases success : k.same x a with
    | true => simp [insert,success]
    | false =>
      have more : found k x rest = true := by simpa [found,success] using hit
      simp [insert,success,ih more]

-- Two equal keys can have different backing storage. Distinguish
-- order, representative identity, and the comparison itself.
theorem representatives :
    let old : Keys (Nat × Nat) := ⟨fun x y => x.1 == y.1,false⟩
    let replace := {old with replaceRepresentative := true}
    insert old (1,2) [(1,1)] = [(1,1)] ∧
    insert replace (1,2) [(1,1)] = [(1,2)] ∧
    equal old [(1,1)] [(1,2)] ∧ ¬equal old [(1,1)] [(1,1),(1,2)] := by decide +kernel

theorem exceptional (k : Keys K) (x : K) (unmatched : k.same x x = false) :
    equal k [x] [x] = false ∧ insert k x [x] = [x,x] ∧ remove k x [x] = [x] := by
  simp [equal,found,insert,remove,unmatched]

end Production.Standard.General.Table.Native
