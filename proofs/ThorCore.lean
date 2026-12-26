import ThorSemantics
import ThorExpr

/- Shared meanings for a resolved subset of ordinary Odin. Type checking and
   declaration identity are prior obligations. This model concerns source
   semantics, not backend optimizations or representation padding. -/
namespace ThorCore
open ThorSemantics
def integer (x : Nat) : Action Int :=
  ThorSemantics.bind (load x .integer) fun
    | .num n => done n
    | _ => stop .rejected

def letInt (x : Nat) (rhs : Action Int) : Cmd :=
  ThorSemantics.bind rhs fun n => assign x .integer (.num n)

def ret (x : Action Int) : Cmd :=
  ThorSemantics.bind x fun n => stop (.returned [.num n])

-- Scope exit removes only the declarations owned by this block. Writes to
-- an outer declaration survive. Each activation gets a fresh frame.
def block (locals : List Nat) (body : Cmd) : Cmd := fun s =>
  let (r,t) := body s
  (r,{t with vars := t.vars.filter fun p => !locals.contains p.1})

theorem outer (x : Nat) (ids : List Nat) (body : Cmd) (s : World) (h : x ∉ ids) :
    (block ids body s).2.vars.lookup x = (body s).2.vars.lookup x := by
  simp only [block]
  generalize (body s).2.vars = vs
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    obtain ⟨y,v⟩ := a
    by_cases eq : x = y
    · subst y; simp [List.lookup,h]
    · simp at ih
      by_cases local_y : y ∈ ids <;> simp [List.lookup,beq_eq_false_iff_ne.mpr eq,local_y,ih]

-- An activation has private declaration identities. The caller's bindings
-- survive all exits, even when the same declaration is active recursively.
-- Heap and trace effects pass through.
def frame (body : Cmd) : Cmd := fun s =>
  let (r,t) := body {s with vars := []}
  (r,{t with vars := s.vars})

theorem frame_preserves (body : Cmd) (s : World) :
    (frame body s).2.vars = s.vars := rfl

def call (param : Nat) (arg : Action Int) (body : Cmd) : Action Int :=
  ThorSemantics.bind arg fun n s =>
    let (result,t) := body {s with vars := [(param,.num n)]}
    let caller := {t with vars := s.vars}
    match result with
    | .error (.returned [.num answer]) => (.ok answer,caller)
    | .error .trap => (.error .trap,caller)
    | .error .invalid => (.error .invalid,caller)
    | .error .limit => (.error .limit,caller)
    | _ => (.error .rejected,caller)

theorem returned (x : Nat) (arg : Action Int) (body : Cmd) (s t u : World) (n v : Int)
    (once : arg s = (.ok n,t))
    (exit : body {t with vars := [(x,.num n)]} = (.error (.returned [.num v]),u)) :
    call x arg body s = (.ok v,{u with vars := t.vars}) := by
  simp [call,ThorSemantics.bind,once,exit]

def both (x y : Action Bool) := choose x y (done false)
def either (x y : Action Bool) := choose x (done true) y
def check (enabled : Bool) (guard : Action Bool) : Cmd :=
  if enabled then choose guard (done ()) (stop .trap) else done ()

theorem elide (g : Action Bool) : check false g = done () := rfl

-- Width counts all bits. The high bit of a signed value changes its
-- interpretation for comparison, not the low bits of +, - or *.
structure Machine where
  high : Nat -- width minus one
  signed : Bool

def reprInt (m : Machine) (n : Int) : Int :=
  let u := ThorExpr.bits (m.high+1) n
  if m.signed && u ≥ 2^m.high then u - 2^(m.high+1) else u

theorem fits (m : Machine) (n : Int) :
    let h := (2:Int)^m.high
    if m.signed then -h ≤ reprInt m n ∧ reprInt m n < h
    else 0 ≤ reprInt m n ∧ reprInt m n < 2*h := by
  have pos : 0 < (2:Int)^(m.high+1) := Int.pow_pos (by decide)
  have lo := Int.emod_nonneg n (b := 2^(m.high+1)) (by omega)
  have hi := Int.emod_lt_of_pos n pos
  simp only [reprInt,ThorExpr.bits,Int.pow_succ] at lo hi ⊢
  cases m with
  | mk w sign =>
    cases sign <;> simp at * <;> (try split) <;> omega

inductive Bin where | plus | minus | times

def binary (m : Machine) (op : Bin) (a b : Action Int) : Action Int :=
  ThorSemantics.bind a fun x => ThorSemantics.bind b fun y =>
    done (reprInt m (match op with | .plus => x+y | .minus => x-y | .times => x*y))

def compare (op : ThorTranslation.Rel) (a b : Action Int) : Action Bool :=
  ThorSemantics.bind a fun x => ThorSemantics.bind b fun y =>
    done (ThorTranslation.compareInt op x y)

-- The guard, body and post are the common command actions. Compare every
-- finite observation. No exhaustion of the observation budget is a return.
def whileLoop (label : Nat) (g : Action Bool) (body post : Cmd) := loop label g body post

def Completes (run : Nat → Cmd) (s : World) (r : Except Stop Unit × World) :=
  r.1 ≠ .error .limit ∧ ∃ n, run n s = r

theorem deterministic (k : Nat) (g : Action Bool) (b p : Cmd) (s : World) (r t)
    (first : Completes (whileLoop k g b p) s r)
    (second : Completes (whileLoop k g b p) s t) : r = t := by
  obtain ⟨hr,n,rfl⟩ := first
  obtain ⟨ht,m,rfl⟩ := second
  exact (more_fuel k g b p n m s hr).symm.trans
    ((congrArg (fun i => loop k g b p i s) (Nat.add_comm n m)).trans (more_fuel k g b p m n s ht))

-- A scalar record or array is an ordered product. A resolved field index
-- ignores padding. Value updates yield a new aggregate, unlike a view write.
abbrev Product := List Scalar

def update (xs : Product) (j : Nat) (v : Scalar) : Option Product := do
  let old ← xs[j]?
  if old.ty = v.ty then some (xs.set j v) else none

theorem update_field (xs ys : Product) (j : Nat) (v : Scalar)
    (ok : update xs j v = some ys) :
    ys.length = xs.length ∧ ys[j]? = some v ∧ (∀ i, i ≠ j → ys[i]? = xs[i]?) := by
  unfold update at ok
  cases h : xs[j]? with
  | none => simp [h] at ok
  | some old =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp [h] at ok
    rw [← ok.2]
    exact ⟨List.length_set ..,List.getElem?_set_self lt,fun _ ne => List.getElem?_set_ne (Ne.symm ne)⟩

-- Ordinary Odin subscripts never normalize a negative position. Thor
-- normalizes first, exactly once. Views share the same live backing cells.
def nativeRead (v : View) (i : Int) : Action Int :=
  ThorSemantics.bind (ThorTranslation.nativeLocation v i false) fun j s =>
    match (contents s v.header)[j]? with
    | some x => (.ok x,s)
    | none => (.error .invalid,s)

theorem normalized (v : View) (i : Int) :
    nativeRead v (ThorTranslation.widen v.size i) = readAt v i := by
  rw [nativeRead,ThorTranslation.location]
  rfl
end ThorCore
