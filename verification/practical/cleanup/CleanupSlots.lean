import CleanupOrder
import CleanupPublication

namespace Practical.Cleanup.Program
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Lifetime Order Publication

-- Slots have already been resolved. A row index is part of its location,
-- not part of its allocation identity. A visit can overwrite an old slot.
inductive Place where
  | local (i : Nat)
  | temp (i : Nat)
  | row (base index : Nat)
  deriving DecidableEq

def source : Place → Site
  | .local i => ("local",i,0)
  | .temp i => ("temporary",i,0)
  | .row i j => ("row",i,j)

structure Handle where
  window : Window
  arena : Nat
  epoch : Option Nat
  deriving DecidableEq

def issued (w : Window) (arena : Nat) : Handle := ⟨w,arena,w.owner⟩

def path (p : Place) (v : Handle) : AccessPath :=
  ⟨slot (source p,[]) false 1,[],v.window,v.epoch,[]⟩

abbrev Slots := List (Place × Handle)
abbrev Flags := List (Nat × Bool)

inductive Result where
  | scalar (n : Nat)
  | allocation (h : Handle)
  deriving DecidableEq

def value : Result → Value
  | .scalar n => ⟨"scalar",[n],[]⟩
  | .allocation h => ⟨"owner",List.replicate 8 0,[(0,h.window.base)]⟩

inductive Operand where
  | status (i : Nat)
  | place (p : Place)

def operand (xs : Slots) (fs : Flags) : Operand → Option Result
  | .status i => (fs.lookup i).map (fun b => .scalar b.toNat)
  | .place p => (xs.lookup p).map .allocation

inductive Delivery where
  | now (values : List Result)
  | final (places : List Operand)

structure Store where
  slots : Slots := []
  flags : Flags := []
  publish : Delivery := .now []
  edges : List ((Ref × Nat) × Handle) := []

def results (s : Store) : Option (List Result) :=
  match s.publish with
  | .now vs => some vs
  | .final ps => ps.mapM (operand s.slots s.flags)

def save (s : Store) (ps : List Operand) (promote : Bool) : Option Store := do
  let vs ← ps.mapM (operand s.slots s.flags)
  return {s with publish := if promote then .final ps else .now vs}

def put (s : Store) (p : Place) (v : Handle) :=
  {s with slots := (p,v)::s.slots.filter (·.1 != p)}

def clear (s : Store) (p : Place) := {s with slots := s.slots.filter (·.1 != p)}

def flag (s : Store) (i : Nat) (b : Bool) :=
  {s with flags := (i,b)::s.flags.filter (·.1 != i)}

-- A blank destination consumes its RHS position but leaves all places
-- unchanged. The RHSs came from the same snapshot before the first put.
def write (s : Store) (p : Option Place) (v : Handle) :=
  match p with
  | none => s
  | some k => put s k v

def placeAll : Store → List (Option Place) → List Handle → Option Store
  | s, [], [] => some s
  | s, p::ps, v::vs => placeAll (write s p v) ps vs
  | _,_,_ => none

def assign (s : Store) (ps : List (Option Place)) (rhs : List Place) := do
  let vs ← rhs.mapM (fun p => s.slots.lookup p)
  let k ← placeAll s ps vs
  return (k,ps.zip vs)

def named : Option Place × Handle → Safety.BindingEvent
  | (some (.temp _),_) | (none,_) => []
  | (some p,v) => if v.window.owner.isSome then [(source p,v.window)] else []

theorem stored (s p v) : (put s p v).slots.lookup p = some v := by simp [put]
theorem apart (s p q v) (diff : q ≠ p) :
    (put s p v).slots.lookup q = s.slots.lookup q := by
  simp only [put,List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
  induction s.slots with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨r,w⟩ := e
    by_cases same : r = p
    · subst r
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr diff] using ih
    · simp [List.lookup_cons,same,ih]

theorem position (s ps vs k) (ok : placeAll s ps vs = some k) :
    ps.length = vs.length ∧ k.publish = s.publish ∧ k.flags = s.flags := by
  induction ps generalizing s vs with
  | nil => cases vs <;> simp [placeAll] at ok <;> subst_vars <;> simp
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨n,left,right⟩ := ih _ _ ok
      cases p <;> exact ⟨congrArg Nat.succ n,left,right⟩

theorem untouched (s ps vs k) (ok : placeAll s ps vs = some k) (q) (miss : some q ∉ ps) :
    k.slots.lookup q = s.slots.lookup q := by
  induction ps generalizing s vs with
  | nil => cases vs <;> simp [placeAll] at ok; exact congrArg (fun x => x.slots.lookup q) ok.symm
  | cons p ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp at miss
      refine (ih _ _ ok miss.2).trans ?_
      cases p with
      | none => rfl
      | some p => exact apart _ _ _ _ (fun same => miss.1 (congrArg some same))

theorem finalWrite (s p ps v vs k) (ok : placeAll s (some p::ps) (v::vs) = some k)
    (last : some p ∉ ps) : k.slots.lookup p = some v :=
  (untouched (put s p v) ps vs k ok p last).trans (stored ..)

theorem snapshot (s : Store) (ps : List Operand) (bs : Store) (vs : List Result) (got : ps.mapM (operand s.slots s.flags) = some vs) :
    save s ps false = some {s with publish := .now vs} ∧
    results {bs with publish := Delivery.now vs} = some vs ∧
    save s ps true = some {s with publish := .final ps} ∧
    results {bs with publish := Delivery.final ps} = ps.mapM (operand bs.slots bs.flags) := by
  simp [save,got,results]

theorem polarity (s i b) : (flag s i b).flags.lookup i = some b := by simp [flag]
theorem scratch (i v) : named (some (.temp i),v) = [] := rfl
theorem charge (i) (w : Window) (a t) (owns : w.owner = some t) :
    named (some (.local i),issued w a) = [(source (.local i),w)] := by simp [named,issued,owns]

end Practical.Cleanup.Program
