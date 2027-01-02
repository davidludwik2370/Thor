import Std

namespace Practical.Hardening.Order
set_option autoImplicit false

-- A source event identifies a particular operand, not its result. A later
-- operand can observe or overwrite shared storage before a final reduction.
structure State where
  cell : Nat
  events : List Nat
  deriving DecidableEq

def note (s : State) (i : Nat) := { s with events := s.events ++ [i] }

inductive Answer where
  | value (v : Nat) (s : State)
  | exit (site : Nat) (s : State)
  deriving DecidableEq

def next (x : Answer) (k : Nat → State → Answer) : Answer :=
  match x with
  | .value v s => k v s
  | .exit i s => .exit i s

inductive Rule where
  | range (closed negate : Bool)
  | member (negate : Bool)
  | power
  | reduce (largest borrow : Bool)
  | digits

-- The first reduction operand is either a snapshot or a borrow of the
-- shared element. Its expression runs in either case. Read the borrowed
-- element at reduction time, after the other arguments have been taken.
def applyRule (r : Rule) (x y z cell : Nat) : Nat :=
  match r with
  | .range closed neg =>
    let hit := decide (y ≤ x) && (if closed then decide (x ≤ z) else decide (x < z))
    (hit != neg).toNat
  | .member neg => ((decide (x = y) || decide (x = z)) != neg).toNat
  | .power => x ^ (y ^ z)
  | .reduce largest borrow =>
    let a := if borrow then cell else x
    if largest then max a (max y z) else min a (min y z)
  | .digits => x*100+y*10+z

-- The reduction implementation folds from the left. It also uses an
-- explicit first-match test and a strict less-than test for both intervals.
def combine (r : Rule) (x y z cell : Nat) : Nat :=
  match r with
  | .range closed neg =>
    let hit := !(decide (x < y) || (if closed then decide (z < x) else decide (z ≤ x)))
    (if neg then !hit else hit).toNat
  | .member neg =>
    let hit := if x = y then true else decide (x = z)
    (if neg then !hit else hit).toNat
  | .reduce largest borrow =>
    let a := if borrow then cell else x
    if largest then max (max a y) z else min (min a y) z
  | .power => x ^ y ^ z
  | .digits => (x*10+y)*10+z

theorem sameRule (r x y z cell) : combine r x y z cell = applyRule r x y z cell := by
  cases r with
  | digits => simp [combine,applyRule]; omega
  | power => rfl
  | reduce largest borrow =>
    cases largest <;> simp [combine,applyRule,Nat.max_assoc,Nat.min_assoc]
  | member neg =>
    by_cases h : x = y <;> by_cases k : x = z <;> cases neg <;> simp [combine,applyRule,h,k]
  | range closed neg =>
    have lt (a b : Nat) : decide (b < a) = !decide (a ≤ b) := by
      by_cases h : b < a
      · simp [h,Nat.not_le_of_lt h]
      · simp [h,Nat.le_of_not_lt h]
    have le (a b : Nat) : decide (b ≤ a) = !decide (a < b) := by
      rw [lt b a, Bool.not_not]
    cases closed <;> cases neg <;>
      simp [combine,applyRule,lt y x,lt x z,le x z,Bool.not_or]

inductive Expr where
  | lit (n : Nat)
  | read
  | visit (site : Nat) (body : Expr)
  | write (n : Nat) (body : Expr)
  | leave (site : Nat)
  | query (witness : Expr) (result : Nat)
  | strict (r : Rule) (a b c : Expr)
  | choose (guard yes no : Expr)
  | helper (body : Expr)

def eval : Expr → State → Answer
  | .lit n,s => .value n s
  | .read,s => .value s.cell s
  | .visit i e,s => eval e (note s i)
  | .write n e,s => eval e {s with cell := n}
  | .leave i,s => .exit i s
  | .query _ n,s => .value n s
  | .strict r a b c,s =>
    next (eval a s) fun x s₁ => next (eval b s₁) fun y s₂ =>
      next (eval c s₂) fun z s₃ => .value (applyRule r x y z s₃.cell) s₃
  | .choose g a b,s =>
    next (eval g s) fun v t => if v = 0 then eval b t else eval a t
  | .helper e,s => eval e s

-- Target code uses an explicit operand stack. Every generated procedure
-- has a private stack. Its failed status must bypass the caller continuation.
inductive Code where
  | done
  | push (n : Nat) (k : Code)
  | load (k : Code)
  | store (n : Nat) (k : Code)
  | mark (i : Nat) (k : Code)
  | fail (site : Nat)
  | combine (r : Rule) (k : Code)
  | branch (yes no : Code)
  | call (body k : Code)

inductive Result where
  | normal (stack : List Nat) (s : State)
  | early (site : Nat) (s : State)
  | malformed
  deriving DecidableEq

def run : Code → List Nat → State → Result
  | .done,xs,s => .normal xs s
  | .push x k,xs,s => run k (x::xs) s
  | .load k,xs,s => run k (s.cell::xs) s
  | .store n k,xs,s => run k xs {s with cell := n}
  | .mark i k,xs,s => run k xs (note s i)
  | .fail i,_,s => .early i s
  | .combine r k,z::y::x::xs,s => run k (combine r x y z s.cell::xs) s
  | .branch a b,x::xs,s => if x = 0 then run b xs s else run a xs s
  | .call body k,xs,s =>
    match run body [] s with
    | .normal [v] t => run k (v::xs) t
    | .early i t => .early i t
    | _ => .malformed
  | _,_,_ => .malformed

def lower : Expr → Code → Code
  | .lit n,k => .push n k
  | .read,k => .load k
  | .visit i e,k => .mark i (lower e k)
  | .write n e,k => .store n (lower e k)
  | .leave i,_ => .fail i
  | .query _ n,k => .push n k
  | .strict r a b c,k => lower a (lower b (lower c (.combine r k)))
  | .choose g a b,k => lower g (.branch (lower a k) (lower b k))
  | .helper e,k => .call (lower e .done) k

def resume (k : Code) (xs : List Nat) : Answer → Result
  | .value v s => run k (v::xs) s
  | .exit i s => .early i s

theorem preserve (e k xs s) :
    run (lower e k) xs s = resume k xs (eval e s) := by
  induction e generalizing k xs s with
  | lit | read | leave | query => rfl
  | visit i e ih => rw [lower,run,eval,ih]
  | write i e ih => rw [lower,run,eval,ih]
  | strict r a b c ha hb hc =>
    rw [eval,lower,ha]
    cases eval a s with
    | exit => rfl
    | value x t =>
      rw [next,resume,hb]
      cases eval b t with
      | exit => rfl
      | value y u =>
        rw [next,resume,hc]
        cases eval c u <;> simp [resume,run,next,sameRule]
  | choose g a b hg ha hb =>
    rw [eval,lower,hg]
    cases eval g s with
    | exit => rfl
    | value x t =>
      rw [next,resume,run]
      split <;> simp_all only
  | helper e ih =>
    rw [eval,lower,run,ih]
    cases eval e s <;> rfl

theorem exactResult (e s) :
    run (lower e .done) [] s = match eval e s with
      | .value x t => .normal [x] t
      | .exit i t => .early i t := by
  rw [preserve]
  cases eval e s <;> rfl

theorem stop {e s i t} (h : eval e s = .exit i t) (k xs) :
    run (lower e k) xs s = .early i t := by rw [preserve,h,resume]

theorem call (e k xs s) :
    run (lower (.helper e) k) xs s = run (lower e k) xs s := by
  rw [preserve,preserve,eval]

theorem order {a b c s t u v x y z}
    (ha : eval a s = .value x t) (hb : eval b t = .value y u) (hc : eval c u = .value z v)
    (r k xs) : run (lower (.strict r a b c) k) xs s =
      run k (applyRule r x y z v.cell :: xs) v := by
  rw [preserve,eval,ha,next,hb,next,hc,next,resume]

theorem afterFirst {a b s t u x i}
    (ha : eval a s = .value x t) (hb : eval b t = .exit i u)
    (r c k xs) : run (lower (.strict r a b c) k) xs s = .early i u := by
  rw [preserve,eval,ha,next,hb,next,resume]

theorem branch {g s v t} (h : eval g s = .value v t) (a b k xs) :
    run (lower (.choose g a b) k) xs s = run (lower (if v = 0 then b else a) k) xs t := by
  rw [preserve,eval,h,next]
  split <;> rw [preserve]

theorem erased (e n k xs s) :
    run (lower (.query e n) k) xs s = run k (n::xs) s := rfl

theorem once (r a b c x y z k xs s) :
    run (lower (.strict r (.visit a (.lit x)) (.visit b (.lit y)) (.visit c (.lit z))) k) xs s =
    run k (applyRule r x y z s.cell :: xs) (note (note (note s a) b) c) := by
  rw [preserve]
  rfl

theorem borrowed (largest borrow i j k s new y z) :
    run (lower (.helper (.strict (.reduce largest borrow) (.visit i .read)
      (.visit j (.write new (.lit y))) (.visit k (.lit z)))) .done) [] s =
    .normal [applyRule (.reduce largest borrow) s.cell y z new]
      {cell := new, events := s.events ++ [i,j,k]} := by
  simp [preserve,eval,next,resume,run,note]

-- Capture the named result on a failed helper exit. The trailing user
-- operation executes only after success. The deferred operation runs last
-- in both cases. Other stack shapes remain observable failures.
def finish (saved after cleanup : Nat) : Result → Result
  | .normal [v] t => .normal [v,0] (note (note t after) cleanup)
  | .early i t => .normal [saved,i] (note t cleanup)
  | _ => .malformed

theorem returned {e s t v} (h : eval e s = .value v t) (saved after cleanup) :
    finish saved after cleanup (run (lower e .done) [] s) =
      .normal [v,0] (note (note t after) cleanup) := by
  rw [preserve,h,resume,run,finish]

theorem unwound {e s t i} (h : eval e s = .exit i t) (saved after cleanup) :
    finish saved after cleanup (run (lower e .done) [] s) =
      .normal [saved,i] (note t cleanup) := by
  rw [stop h,finish]

-- A nonlocal control transfer propagates through any number of wrappers.
def nest : Nat → Expr → Expr
  | 0,e => e
  | n+1,e => .helper (nest n e)

theorem nesting (n e k xs s) :
    run (lower (nest n e) k) xs s = run (lower e k) xs s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nest,call,ih]

end Practical.Hardening.Order
