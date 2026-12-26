import P3GeneralCollection

namespace Production.Standard.General.Iteration
open PartC Control
set_option autoImplicit false

-- k is the actual resolved annotation's width and signedness. A
-- pointer to an iterable collection uses the pointee's index domain.
-- A fixed capacity is a bound on storage, not the visited length.
inductive Source where
  | array (length : Nat)
  | slice
  | dynamic
  | inlineDynamic
  | other
  deriving DecidableEq

def indexable (k : Integer) : Source → Prop
  | .array n => ∀ i : Nat, i < n → k.Fits i
  | .other => False
  | _ => True

theorem last (k : Integer) (n : Nat) :
    indexable k (.array (n+1)) ↔ k.Fits n := by
  constructor
  · intro all
    exact all n (Nat.lt_succ_self _)
  · intro top i bound
    simp only [Integer.Fits] at top ⊢
    split <;> split at top <;> omega

-- The expression supplying an element is suspended until its visit.
-- It may read a cell or take a reference to it. The counter is never
-- narrowed in the recursive call.
variable {α : Type} {p : Project α}

def narrow (site : Site) (k : Numeric) (i : Nat) (body : Number k → Term α) :
    Term α :=
  if h : k.format.Fits i then body ⟨i,h⟩ else trap site "iteration index out of range"

def visit (label site : Site) (k : Numeric) (body : Number k → List α → Term α) :
    Nat → List (Term α) → Term α
  | _,[] => skip
  | i,get::tail => narrow site k i fun index =>
    .handle (.bind get (body index)) fun
      | .normal _ => visit label site k body (i+1) tail
      | .again pos target => if label = target then visit label site k body (i+1) tail
          else .finish (.again pos target)
      | .leave pos target => if label = target then skip else .finish (.leave pos target)
      | r => .finish r

theorem overflow {i : Nat} {k : Numeric} (bad : ¬k.format.Fits i)
    (label site) (body : Number k → List α → Term α) (get tail) :
    visit label site k body i (get::tail) = trap site "iteration index out of range" := by
  simp [visit,narrow,bad]

theorem early {i : Nat} {k : Numeric} (ok : k.format.Fits i) {label pos get h n xs t l} {body : Number k → List α → Term α}
    (work : Runs p (.bind get (body ⟨i,ok⟩)) h n xs (.leave pos label) t l)
    (site tail) : Runs p (visit label site k body i (get::tail)) h n xs (.normal []) t l := by
  simp only [visit,narrow,dite_eq_left ok]
  rw [← List.append_nil xs]
  apply handle work
  simp
  exact finish _ _ _

-- Filtered construction consumes the native visit stream. A produced
-- row is a list of elements, or an alternating sequence of key/value
-- pairs for a map. A spread supplies all rows from a single evaluation.
-- push and complete return the current outer handle and a status. On
-- failure the handle names all outer storage still to be released.
structure Builder (α : Type) where
  test : List α → Bool
  insert : α → List α → Term α
  complete : α → Term α
  release : α → Term α

def checked (b : Builder α) (pos : Site) (action : Term α) (next : α → Term α) : Term α :=
  .bind action fun
    | [buf,status] => if b.test [status] then next buf else
        sequence (b.release buf) (trap pos "Comprehension allocation failed")
    | _ => Choice.bad

structure Row (α : Type) where
  fetch : Term α
  filter : List α → Option (Term α)
  produce : List α → Term α

def build (b : Builder α) (pos : Site) : List (Row α) → α → Term α
  | [],buf => checked b pos (b.complete buf) fun result => values [result]
  | row::tail,buf =>
    .bind row.fetch fun input =>
      let next := build b pos tail
      let keep := Term.bind (row.produce input) fun flat =>
        checked b pos (b.insert buf flat) next
      match row.filter input with
      | none => keep
      | some test => branch b.test test keep (next buf)

def pair (key value : Term α) := Control.ordered [key,value]

theorem orderedPair {key value h n xs k t j ys v u l}
    (first : Runs p key h n xs (.normal [k]) t j)
    (second : Runs p value t j ys (.normal [v]) u l) :
    Runs p (pair key value) h n (xs ++ ys) (.normal [k,v]) u l := by
  have args := Arguments.next first (Arguments.next second (.empty u l))
  rw [List.append_nil] at args
  exact args.done

theorem skipped {b : Builder α} {row : Row α} {pos tail buf h n xs input k j test ys decision t l zs r u q}
    (get : Runs p row.fetch h n xs (.normal input) k j)
    (guarded : row.filter input = some test)
    (testRun : Runs p test k j ys (.normal decision) t l)
    (declined : b.test decision = false)
    (rest : Runs p (build b pos tail buf) t l zs r u q) :
    Runs p (build b pos (row::tail) buf) h n (xs ++ (ys ++ zs)) r u q := by
  rw [build]
  apply bind get
  simp only [guarded]
  apply selected testRun
  simpa [declined] using rest

end Production.Standard.General.Iteration
