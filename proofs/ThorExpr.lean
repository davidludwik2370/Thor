import ThorTranslation

/- The compiler selects the integer width. A power's observable bits are
   independent of whether the recipient interprets them as signed. -/
namespace ThorExpr
open ThorSemantics

def bits (w : Nat) (x : Int) := x % (2^w : Int)
def times (w : Nat) (x y : Int) := bits w (x*y)

theorem product (w : Nat) (x y : Int) :
    times w (bits w x) (bits w y) = bits w (x*y) :=
  (Int.mul_emod x y _).symm

-- Invariant of the two binary algorithms. The accumulator has processed
-- the low digits and the current chunk represents exactly k copies.
def binary (op : α → α → α) (a x : α) (n : Nat) : α :=
  if n = 0 then a else
    binary op (if n%2 = 1 then op a x else a) (op x x) (n/2)
termination_by n

theorem doubling (op : α → α → α) (f : Nat → α)
    (combine : ∀ i j, op (f i) (f j) = f (i+j)) (i k n : Nat) :
    binary op (f i) (f k) n = f (i+k*n) := by
  rw [binary]
  split
  · subst n; simp
  · rw [combine]
    split
    · rw [combine, doubling op f combine _ _ (n/2)]
      have h : n = 1 + (n/2+n/2) := by omega
      conv => rhs; rw [h, Nat.mul_add, Nat.mul_one, Nat.mul_add]
      rw [Nat.add_mul, Nat.add_assoc]
    · rw [combine, doubling op f combine _ _ (n/2)]
      have h : n = n/2+n/2 := by omega
      conv => rhs; rw [h, Nat.mul_add]
      rw [Nat.add_mul]
termination_by n

theorem power (w : Nat) (x : Int) (n : Nat) :
    binary (times w) (bits w 1) (bits w x) n = bits w (x^n) := by
  have h : ∀ a b : Nat, times w (bits w (x^a)) (bits w (x^b)) = bits w (x^(a+b)) :=
    fun a b => by rw [product, Int.pow_add]
  simpa [Int.pow_one] using doubling _ (fun j => bits w (x^j)) h 0 1 n

def copies (xs : List Int) : Nat → List Int
  | 0 => []
  | n+1 => xs ++ copies xs n

theorem repetition (xs : List Int) (n : Nat) :
    binary (· ++ ·) [] xs n = copies xs n := by
  have h : ∀ i j, copies xs i ++ copies xs j = copies xs (i+j) := by
    intro i j
    induction i with
    | zero => simp [copies]
    | succ i ih => simp [Nat.succ_add, copies, ih]
  simpa [copies] using doubling (· ++ ·) (copies xs) h 0 1 n

def find (x : Int) : List Int → Bool
  | [] => false
  | v::vs => if v == x then true else find x vs

theorem membership (x : Int) (xs : List Int) : find x xs = decide (x ∈ xs) := by
  induction xs with
  | nil => simp [find]
  | cons y ys ih => by_cases h : x = y <;> simp [find,ih,h,Ne.symm]

def reduce (op : Int → Int → Int) (seed : Option Int) : List Int → Option Int
  | [] => seed
  | v::vs => reduce op (some (match seed with | none => v | some a => op a v)) vs

theorem seeded (op : Int → Int → Int) (s : Int) (xs : List Int) :
    reduce op (some s) xs = some (xs.foldl op s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih => simp [reduce,ih]

theorem extrema (high : Bool) (xs : List Int) :
    reduce (if high then max else min) none xs = (if high then xs.max? else xs.min?) := by
  cases high <;> cases xs <;> simp [List.max?, List.min?, reduce, seeded]

-- The source assigns each expression to a position, the target initializes
-- a reversed stack. All actions include operand failure and side effects.
def values (e : Nat → Action α) : List Nat → Action (List α)
  | [] => done []
  | i::is => ThorSemantics.bind (e i) fun x =>
    ThorSemantics.bind (values e is) fun xs => done (x::xs)

def push (e : Nat → Action α) (stack : List α) : List Nat → Action (List α)
  | [] => done stack.reverse
  | i::is => ThorSemantics.bind (e i) fun x => push e (x::stack) is

theorem save (e : Nat → Action α) (stack : List α) (ids : List Nat) :
    push e stack ids = ThorSemantics.bind (values e ids) (fun xs => done (stack.reverse ++ xs)) := by
  induction ids generalizing stack with
  | nil => funext s; simp [push,values,ThorSemantics.bind,done]
  | cons i ids ih =>
    funext s
    simp only [values,push,ih,ThorSemantics.bind,done]
    cases e i s with
    | mk r t =>
      cases r
      · rfl
      · cases h : values e ids t with | mk result _ => cases result <;> simp [h]

theorem ordered (e : Nat → Action α) (ids : List Nat) :
    push e [] ids = values e ids := by
  rw [save]
  funext s
  simp only [ThorSemantics.bind,done]
  cases values e ids s with | mk r t => cases r <;> rfl

def fields (op : Int → Int → Int) : List Int → List Int → List Int
  | x::xs, y::ys => op x y :: fields op xs ys
  | _, _ => []

theorem pointwise (f : Int → Int → Int) (xs ys : List Int) :
    fields f xs ys = List.zipWith f xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih => cases ys <;> simp [fields,ih]

-- The per-visit test happens before entering the body, including in
-- builds with assertions off. A skipped iteration has no conversion.
def narrow (w : Nat) (k : Nat) (body : Nat → Cmd) :=
  if k ≥ 2^w then stop .trap else body (k % 2^w)

theorem visited (w k : Nat) (body : Nat → Cmd) :
    narrow w k body = if k < 2^w then body k else stop .trap := by
  unfold narrow
  split <;> split <;> first | omega | rfl | rw [Nat.mod_eq_of_lt (by omega)]

-- For a representable half-open, nonnegative typed range the converted
-- boundaries generate exactly the same visited positions.
def rangeValues (a b : Nat) := (List.range (b-a)).map (a+·)
theorem range_same (w a b : Nat) (lo : a < 2^w) (hi : b < 2^w) :
    rangeValues (a % 2^w) (b % 2^w) = rangeValues a b := by
  rw [Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt hi]

inductive Op where
  | array | member (neg : Bool) | extreme (high slice : Bool)
  | repeatBytes (count : Nat) | concat | pow | record (sub : Bool)
  deriving DecidableEq

-- Integers and booleans use one cell, sequences use their ordered cells.
-- Array spreads have one result. Slice spreads have two, even on a miss.
abbrev Value := List Int
def spread (slice : Bool) : Option Int → Action Value
  | none => if slice then done [0,0] else stop .rejected
  | some v => if slice then done [v,1] else done [v]

def applyOp (native : Bool) (w : Nat) : Op → List Value → Action Value
  | .array, vs => done vs.flatten
  | .concat, [a,b] => done (a++b)
  | .member neg, [[x],xs] =>
    let found := if native then find x xs else decide (x ∈ xs)
    done [if found != neg then 1 else 0]
  | .extreme high slice, [xs] =>
    let v := if native then reduce (if high then max else min) none xs
             else if high then xs.max? else xs.min?
    spread slice v
  | .repeatBytes n, [xs] => done (if native then binary (· ++ ·) [] xs n else copies xs n)
  | .pow, [[x],[n]] =>
    if n < 0 then stop .trap else
      done [if native then binary (times w) (bits w 1) (bits w x) n.toNat else bits w (x^n.toNat)]
  | .record sub, [a,b] =>
    let f := fun x y => bits w (if sub then x-y else x+y)
    if a.length != b.length then stop .rejected else
      done (if native then fields f a b else List.zipWith f a b)
  | _, _ => stop .rejected

theorem empty_spread (high native : Bool) (w : Nat) :
    applyOp native w (.extreme high true) [[]] = done [0,0] ∧
    applyOp native w (.extreme high false) [[]] = stop .rejected := by
  cases high <;> cases native <;> exact ⟨rfl,rfl⟩

theorem sameOp (w : Nat) (op : Op) (vs : List Value) :
    applyOp true w op vs = applyOp false w op vs := by
  unfold applyOp
  split <;> simp [membership, extrema, repetition, power, pointwise]

inductive Source where
  | args (op : Op) (ids : List Nat)
  | ternary (guard yes no : Nat)
  | visit (width index : Nat)
  | range (width a b : Nat)
inductive Target where
  | call (ids : List Nat) (op : Op)
  | branch (guard yes no : Nat)
  | checked (index width : Nat)
  | loop (a b width : Nat)
  deriving DecidableEq

def lower : Source → Target
  | .args op ids => .call ids op
  | .ternary g a b => .branch g a b
  | .visit w j => .checked j w
  | .range w a b => .loop a b w

structure Env where
  width : Nat
  expr : Nat → Action Value
  test : Nat → Action Bool
  position : Nat → Nat
  body : Nat → Cmd

def source (e : Env) : Source → Action Value
  | .args op ids => ThorSemantics.bind (values e.expr ids) (applyOp false e.width op)
  | .ternary g a b => ThorSemantics.bind (e.test g) fun t => if t then e.expr a else e.expr b
  | .visit w j => ThorSemantics.bind (if e.position j < 2^w then e.body (e.position j)
                                     else stop .trap) fun _ => done []

  | .range w a b => if a < 2^w ∧ b < 2^w then done ((rangeValues a b).map Int.ofNat)
    else stop .rejected

def target (e : Env) : Target → Action Value
  | .call ids op => ThorSemantics.bind (push e.expr [] ids) (applyOp true e.width op)
  | .branch g a b => choose (e.test g) (e.expr a) (e.expr b)
  | .checked j w => ThorSemantics.bind (narrow w (e.position j) e.body) fun _ => done []

  | .loop a b w => if a < 2^w ∧ b < 2^w then
      done ((rangeValues (a % 2^w) (b % 2^w)).map Int.ofNat) else stop .rejected

def Sound (s : Source) (t : Target) := ∀ e, target e t = source e s

theorem replay (s : Source) (t : Target) (h : lower s = t) : Sound s t := by
  subst t
  intro e
  cases s with
  | args op ids =>
    have eq : applyOp true e.width op = applyOp false e.width op := funext (sameOp _ _)
    simp only [target, source, lower, ordered, eq]
  | ternary => rfl
  | visit => simp only [target, source, lower, visited]

  | range w a b =>
    simp only [target, source, lower]
    split
    · rename_i h
      rw [range_same w a b h.1 h.2]
    · rfl

end ThorExpr
