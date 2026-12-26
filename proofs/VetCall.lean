import VetFloor

/- Checked calls use read-only slice arguments. Scalar arguments have no
   backing storage. The callee may read overlapping arguments and can transfer
   one fresh whole result. Generations are logical names, never addresses. -/
namespace VetFn
open VetAccess VetStorage

inductive Elem where | word | byte | text
  deriving DecidableEq, Repr

structure Signature where
  params : List (Bool × Elem)
  result : Elem
  owns : Bool
  deriving DecidableEq, Repr

-- Callback parameters are first order. Distinguish overloads of the same
-- shape by declaration and specialization, even when the result is scalar.
abbrev Target := Nat × List (String × Elem) × Signature

structure Key where
  declaration : Nat
  types : List (String × Elem)
  callbacks : List (List Target)
  signature : Signature
  deriving DecidableEq, Repr

def Key.target (k : Key) : Target := (k.declaration,k.types,k.signature)

structure Link where
  via : Option Nat
  targets : List Key
  signature : Signature
  args : List Place
  -- For each callback argument, either a static singleton or the position
  -- of a callback in the current frame, even when passed through an alias.
  forwards : List (Option Nat)

abbrev Post := Extent → Nat → Prop

-- n in a Post counts locals. The absolute number is high+n.
def callPre (c : Caller) (l : Link) (q : Post) : Post := fun h n =>
  (∀ p ∈ l.args, CanAccess c h p false) ∧
  (if l.signature.owns then h (c.high+n) = 0 ∧
      ∀ m, 0 < m → q (install h (c.high+n) m) (n+1)
   else q h n)

def reads : List Place → Body → Body
  | [], k => k
  | p :: rest, k => .use p false (reads rest k)

def invoke (l : Link) (k : Body) :=
  reads l.args (if l.signature.owns then .alloc k else k)

theorem read_args (c : Caller) (h : Extent) (n : Nat) (args : List Place) (k : Body) :
    Pre c h n (reads args k) ↔ (∀ p ∈ args, CanAccess c h p false) ∧ Pre c h n k := by
  induction args with
  | nil => simp [reads]
  | cons p ps ih => simp [reads, Pre, ih, and_assoc]

theorem invoke_exact (c : Caller) (h : Extent) (n : Nat) (l : Link) (k : Body) :
    Pre c h n (invoke l k) ↔ callPre c l (fun h n => Pre c h n k) h n := by
  simp only [invoke, read_args, callPre]
  cases l.signature.owns <;> simp [Pre]

-- Passing a live local to a child makes it a borrow, even when the parent
-- owns it. Unused argument slots are padded with a valid empty view.
def Actuals (c : Caller) (h : Extent) (ps : List Place) (vs : Nat → View) :=
  ∀ i, match ps[i]? with
       | some p => Select c h p (vs i)
       | none => vs i = ⟨0,0,0⟩

theorem child_frame (c : Caller) (h : Extent) (n : Nat) (l : Link) (q : Post)
    (call : callPre c l q h n) (fresh : ∀ i, c.high+n ≤ i → h i = 0)
    (vs : Nat → View) (args : Actuals c h l.args vs) :
    ∃ child : Caller, child.arg = vs ∧ child.initial = h ∧ child.high = c.high+n := by
  refine ⟨⟨c.high+n,h,vs,fresh,?_⟩, rfl,rfl,rfl⟩
  intro i
  have selected := args i
  cases found : l.args[i]? with
  | none =>
    simp [found] at selected
    have := (c.valid 0).1
    simp [selected, Fits]
    omega
  | some p =>
    simp [found] at selected
    have a := call.1 p (List.mem_of_getElem? found) (vs i) selected
    refine ⟨?_, a.1⟩
    apply Nat.lt_of_not_ge
    intro out
    have := a.2.1 (by omega)
    rw [fresh _ out] at this
    omega

-- A helper can use private temporaries before choosing its surviving owner.
-- Import that generation into the parent's next free slot. No preexisting
-- view into the new private region is live.
theorem import_result (c : Caller) (l : Link) (q : Post) (h : Extent) (n : Nat)
    (call : callPre c l q h n) (owns : l.signature.owns = true)
    (final : Extent) (v : View) (new : c.high+n ≤ v.id)
    (whole : Whole final v) (restore : drop final v.id = h) :
    let out := install h (c.high+n) v.len
    q out (n+1) ∧ Whole out ⟨c.high+n,0,v.len⟩ ∧
      ∀ i, i < c.high+n → out i = final i := by
  have pos : 0 < v.len := whole.2.2.symm ▸ whole.1.1
  have continuation := call.2
  simp only [owns, ↓reduceIte] at continuation
  refine ⟨continuation.2 _ pos, by simp [Whole, Live, Fits, install, pos], ?_⟩
  intro i bound
  simp [install, drop, ← restore, show i ≠ v.id by omega, Nat.ne_of_lt bound]

theorem import_scalar (c : Caller) (l : Link) (q : Post) (h : Extent) (n : Nat)
    (call : callPre c l q h n) (plain : l.signature.owns = false)
    (final : Extent) (restore : final = h) : q final n := by
  simpa [restore, plain] using call.2

end VetFn
