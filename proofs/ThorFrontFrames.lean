import ThorFrontSyntax
import ThorFrontRoles
import ThorFrontLookup

/- The syntax index is constructed once in parent-before-child order.
   In contrast, the specification walks every parent from the use site.
   Neither algorithm takes a supplied scope chain. -/
namespace ThorFrontFrames
open ThorIndexFrontend ThorFrontRoles ThorFrontLookup

theorem installed : (include_str "../rust/src/frontend_rules.rs") = ThorFrontSyntax.rust :=
  by decide +kernel

def upId (w : Wire) (i : Nat) := (w[i]?.bind Row.parent).getD 0

def tag (w : Wire) (i : Nat) := (w[i]?.map Row.kind).getD ""

def opensAt (w : Wire) (i : Nat) :=
  let p := upId w i
  ThorFrontSyntax.opens (tag w i) (tag w p) (tag w (upId w p))

-- A missing parent inherits the file sentinel. Even an unusually deep
-- syntax tree has at most i strict ancestors at row i.
theorem smaller {w : Wire} (order : Ordered w) {i : Nat} (pos : 0 < i) :
    upId w i < i := by
  unfold upId
  cases h : w[i]?.bind Row.parent with
  | none => exact pos
  | some p => exact order i p h

structure Entry where
  head : Nat
  outer : Nat
  deriving DecidableEq, Repr

abbrev Table := List Entry

def headAt (a : Table) (i : Nat) := (a[i]?.map Entry.head).getD 0
def outerAt (a : Table) (i : Nat) := (a[i]?.map Entry.outer).getD 0

def entry (w : Wire) (i : Nat) (a : Table) : Entry :=
  let p := headAt a (upId w i)
  ⟨if opensAt w i then i else p,p⟩

def build (w : Wire) : Nat → Table
  | 0 => []
  | i+1 => let a := build w i; a ++ [entry w i a]

theorem size (w : Wire) (n : Nat) : (build w n).length = n := by
  induction n <;> simp_all [build]

theorem retained (w : Wire) {i n m : Nat} (hi : i < n) (hn : n ≤ m) :
    (build w m)[i]? = (build w n)[i]? := by
  induction hn with
  | refl => rfl
  | @step m h ih =>
    rw [build,List.getElem?_append_left (by rw [size]; exact Nat.lt_of_lt_of_le hi h),ih]

theorem built (w : Wire) {i n : Nat} (hi : i < n) :
    (build w n)[i]? = some (entry w i (build w i)) := by
  rw [retained w (n := i+1) (by omega) hi,build]
  simpa only [size] using List.getElem?_concat_length (l := build w i) (a := entry w i (build w i))

theorem exactEntry {w : Wire} (order : Ordered w) {i n : Nat} (pos : 0 < i) (hi : i < n) :
    (build w n)[i]? = some (entry w i (build w n)) := by
  rw [built w hi]
  unfold entry headAt
  rw [retained w (smaller order pos) (Nat.le_of_lt hi)]

def walk (a : Table) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i => if i = 0 then [0] else i :: walk a k (outerAt a i)

def lexical (w : Wire) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i =>
    if i = 0 then [0] else
    let rest := lexical w k (upId w i)
    if opensAt w i then i :: rest else rest

theorem compressed {w : Wire} (order : Ordered w) {i n f g : Nat}
    (hi : i < n) (hf : i < f) (hg : i < g) :
    walk (build w n) f (headAt (build w n) i) = lexical w g i := by
  induction i using Nat.strongRecOn generalizing f g with
  | ind i ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [lexical]
      by_cases root : i = 0
      · subst i
        cases f with
        | zero => omega
        | succ f => simp [headAt,built w hi,entry,build,walk]
      have pos : 0 < i := by omega
      have earlier := smaller order pos
      have eq := exactEntry order pos hi
      rw [ite_eq_right root]
      cases h : opensAt w i with
      | false =>
        have link : headAt (build w n) i = headAt (build w n) (upId w i) := by
          simp only [headAt,eq,entry,h]; rfl
        rw [link]
        exact ih _ earlier (by omega) (Nat.lt_trans earlier hf) (by omega)
      | true =>
        cases f with
        | zero => omega
        | succ f =>
          have head : headAt (build w n) i = i := by simp [headAt,eq,entry,h]
          have link : outerAt (build w n) i = headAt (build w n) (upId w i) := by
            simp only [outerAt,eq,entry]; rfl
          rw [head,walk,ite_eq_right root,link]
          exact congrArg (List.cons i) (ih _ earlier (by omega) (by omega) (by omega))

def query (w : Wire) (i : Nat) (buckets : Nat → Frame) (name : String) :=
  let a := build w w.length
  search name ((walk a w.length (headAt a i)).map buckets)

theorem nearest {w : Wire} (order : Ordered w) {i : Nat} (site : i < w.length)
    (buckets : Nat → Frame) (name : String) (c : Candidate) :
    query w i buckets name = some c ↔ Admits name c ∧ ∃ before after,
      ((lexical w w.length i).map buckets).flatten = before ++ c :: after ∧
      ∀ d ∈ before, ¬Admits name d := by
  simp only [query]
  rw [compressed order site site site,ThorFrontLookup.first]

end ThorFrontFrames
