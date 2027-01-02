import ThorC15Escape

/- Execute the recovered escape loop, including truncated input and the
   original error cursor. The accumulator proof justifies Nat arithmetic
   for the u32 expression in the installed tokenizer. -/
namespace ThorC15Digits
open ThorC15Escape ThorInput
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

inductive Reason where
  | short | unknown | illegal (c : Nat) | codepoint
  deriving DecidableEq, Repr

abbrev Outcome := Except (Nat × Reason) Nat

def digits (table : List Digit) (radix : Nat) : Nat → Nat → Nat → Bytes → Outcome
  | 0, _, x, _ => .ok x
  | _+1, pos, _, [] => .error (pos,.short)
  | n+1, pos, x, c::rest =>
    let d := value table c
    if d ≥ radix then .error (pos,.illegal c)
    else digits table radix n (pos+1) (x*radix+d) rest

def finish (scalarOnly : Bool) (table : List Digit) (op : Op) (skip pos : Nat) (bs : Bytes) : Outcome := do
  let (n,base,limit) := op
  let x ← digits table base n (pos + skip) 0 bs
  if x > limit || (scalarOnly && 0xd800 ≤ x && x ≤ 0xdfff) then Except.error (pos,.codepoint) else return n+skip

def executeIn (scalarOnly : Bool) (p : Code) (pos : Nat) : Bytes → Outcome
  | [] => .error (pos,.short)
  | c::cs =>
    if [97,98,101,102,110,116,118,114,92,39,34].contains c then .ok 1
    else if 48 ≤ c && c ≤ 55 then finish scalarOnly p.1 p.2.1 0 pos (c::cs)
    else if c == 120 then finish scalarOnly p.1 p.2.2.1 1 pos cs
    else if c == 117 then finish scalarOnly p.1 p.2.2.2.1 1 pos cs
    else if c == 85 then finish scalarOnly p.1 p.2.2.2.2 1 pos cs
    else .error (pos,.unknown)

abbrev execute := executeIn false

-- The implementation takes one step at a time. The specification
-- validates a fixed-width prefix and then folds over its digits.
def folded (xs : Bytes) (n base x : Nat) : Option Nat := do
  let ds := (xs.take n).map ThorFrontLex.hex
  guard (ds.length == n && ds.all (· < base))
  return ds.foldl (fun a d => base*a+d) x

theorem loop (xs n base pos x) :
    (digits installed.1 base n pos x xs).toOption = folded xs n base x := by
  induction n generalizing xs x pos with
  | zero => simp [digits,Except.toOption,folded,guard]
  | succ n ih =>
    cases xs with
    | nil => simp [digits,Except.toOption,folded,guard]; rfl
    | cons c cs =>
      rw [digits,hexDigit]
      by_cases ok : ThorFrontLex.hex c < base
      · simp only [Nat.not_le.mpr ok,ite_false,ih]
        simp [folded,ok,Nat.mul_comm]
      · simp [Nat.le_of_not_gt ok,Except.toOption,folded,ok,guard]; rfl

theorem checked (scalarOnly : Bool) (n base limit skip pos xs) :
    (finish scalarOnly installed.1 (n,base,limit) skip pos xs).toOption =
    (do let x ← folded xs n base 0
        guard (x ≤ limit && !(scalarOnly && 0xd800 ≤ x && x ≤ 0xdfff))
        return n+skip) := by
  rw [← loop xs n base (pos+skip)]
  simp only [finish]
  cases digits installed.1 base n (pos+skip) 0 xs with
  | error => rfl
  | ok x =>
    simp only [Except.toOption,bind,Except.bind,Option.bind_some,guard]
    have flip : decide (x > limit) = !decide (x ≤ limit) := by apply Bool.eq_iff_iff.mpr; simp
    rw [flip]
    cases decide (x ≤ limit) <;> cases (scalarOnly && decide (55296 ≤ x) && decide (x ≤ 57343)) <;> rfl

theorem exactWidthIn (scalarOnly : Bool) (pos xs) :
    (executeIn scalarOnly installed pos xs).toOption = ThorFrontLex.escapeWidthIn scalarOnly xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    rw [executeIn,ThorFrontLex.escapeWidthIn]
    split
    · rfl
    · have rule := checked scalarOnly
      simp only [installed] at rule ⊢
      repeat' first | split | rfl
      all_goals
        rw [rule]
        simp only [folded,bind,Option.bind_some,pure,Option.bind_assoc]

theorem exactWidth (pos xs) :
    (execute installed pos xs).toOption = ThorFrontLex.escapeWidth xs :=
  exactWidthIn false pos xs

-- Do not assume that the native expression can be evaluated with
-- unlimited precision. Bound every intermediate product and sum.
def Fits (table : List Digit) (base : Nat) : Nat → Nat → Bytes → Prop
  | 0, x, _ => x < 2^32
  | _+1, _, [] => True
  | n+1, x, c::cs =>
    let d := value table c
    d < base → x*base < 2^32 ∧ x*base+d < 2^32 ∧ Fits table base n (x*base+d) cs

theorem fits (table base n prior x xs) (r : base ≤ 16) (size : prior+n ≤ 8)
    (acc : x < 16^prior) : Fits table base n x xs := by
  induction n generalizing prior x xs with
  | zero =>
    have lim := Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : prior ≤ 8)
    rw [Fits]
    omega
  | succ n ih =>
    cases xs with
    | nil => exact True.intro
    | cons c cs =>
      intro digit
      let d := value table c
      change d < base at digit
      have step : x*base+d < 16^(prior+1) := by
        have mul := Nat.mul_le_mul_left x r
        rw [Nat.pow_succ]
        omega
      have lim := Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : prior+1 ≤ 8)
      exact ⟨by omega,by omega,ih (prior+1) _ cs (by omega) step⟩

-- Both diagnostics stop at the first missing or invalid byte. In the
-- illegal case c is the lead byte, not the formatted Unicode codepoint.
def fault : Bytes → Reason
  | [] => .short
  | c::_ => .illegal c

theorem firstError (pre tail : Bytes) (width base start acc : Nat)
    (short : pre.length < width) (valid : ∀ c ∈ pre, ThorFrontLex.hex c < base)
    (bad : ∀ c ∈ tail.head?, base ≤ ThorFrontLex.hex c) :
    digits installed.1 base width start acc (pre ++ tail) =
      .error (start+pre.length,fault tail) := by
  induction pre generalizing width start acc with
  | nil =>
    cases width with
    | zero => omega
    | succ w =>
      cases tail with
      | nil => rfl
      | cons c cs =>
        have ge : base ≤ ThorFrontLex.hex c := bad c (by simp)
        simp [digits,hexDigit,ge,fault]
  | cons c cs ih =>
    cases width with
    | zero => omega
    | succ w =>
      have lt := valid c (by simp)
      have more : cs.length < w := Nat.lt_of_succ_lt_succ short
      rw [List.cons_append,digits,hexDigit,ite_eq_right (Nat.not_le.mpr lt)]
      rw [ih w _ _ more (fun d h => valid d (by simp [h])),List.length_cons]
      rw [show start+1+cs.length = start+(cs.length+1) by omega]

-- Apply the decoded escape loop throughout an already delimited body.
-- Keep a forward byte cursor and scalar count, including the first
-- failing escape. UTF-8 validation and delimiter choice belong to the caller.
def body (p : Code) : Nat → Nat → Nat → Bytes → Outcome
  | _, _, count, [] => .ok count
  | 0, pos, _, _::_ => .error (pos,.short)
  | fuel+1, pos, count, c::cs =>
    if c = 92 then
      match execute p (pos+1) cs with
      | .ok n => body p fuel (pos+1+n) (count+1) (cs.drop n)
      | .error e => .error e
    else body p fuel (pos+1) (if 128 ≤ c ∧ c ≤ 191 then count else count+1) cs

open ThorFrontLex in
theorem bodyExact (fuel pos count xs) :
    (body installed fuel pos count xs).toOption = (scalars fuel xs).map (count + ·) := by
  induction fuel generalizing pos count xs with
  | zero => cases xs <;> simp [scalars,body,Except.toOption]
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      by_cases slash : c = 92
      · subst c
        rw [body,ite_eq_left rfl,scalars,← exactWidth (pos+1)]
        cases execute installed (pos+1) cs with
        | error => rfl
        | ok n =>
          rw [ih]
          simp only [Except.toOption,bind,Option.bind_some]
          cases scalars f (cs.drop n) <;> simp <;> omega
      · rw [body,ite_eq_right slash,ih]
        simp [scalars]
        cases scalars f cs <;> simp
        split <;> omega

open ThorFrontLex in
theorem unitsExact (xs : Bytes) (n pos : Nat) :
    (body installed xs.length pos 0 xs).toOption = some n ↔ Units xs n := by
  rw [bodyExact]
  simp only [Nat.zero_add,Option.map_id_fun',id_eq]
  refine ⟨?_,fun h => countUnits h (Nat.le_refl _)⟩
  generalize xs.length = fuel
  induction fuel generalizing xs n with
  | zero =>
    cases xs with
    | nil => simp [scalars]; rintro rfl; exact .empty
    | cons => simp [scalars]
  | succ f ih =>
    cases xs with
    | nil => simp [scalars]; rintro rfl; exact .empty
    | cons c cs =>
      by_cases slash : c = 92
      · subst c
        simp only [scalars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
        rintro ⟨w,code,m,tail,rfl⟩
        exact .escape code (ih _ _ tail)
      · simp only [scalars,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
        rintro ⟨m,tail,rfl⟩
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        by_cases cont : 128 ≤ c ∧ c ≤ 191
        · rw [ite_eq_left cont]
          exact .continuation cont.1 cont.2 (ih _ _ tail)
        · rw [ite_eq_right cont]
          exact .lead slash (by omega) (ih _ _ tail)

theorem correspondence (pos xs) :
    ∃ p, read source = some p ∧
      (execute p pos xs).toOption = ThorFrontLex.escapeWidth xs ∧
      (∀ n, (body p xs.length pos 0 xs).toOption = some n ↔ ThorFrontLex.Units xs n) ∧
      (∀ tail width base acc, xs.length < width → (∀ c ∈ xs, ThorFrontLex.hex c < base) →
        (∀ c ∈ List.head? tail, base ≤ ThorFrontLex.hex c) →
        digits p.1 base width pos acc (xs ++ tail) = .error (pos + xs.length,fault tail)) ∧
      ∀ op ∈ [p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2], ∀ ds, Fits p.1 op.2.1 op.1 0 ds := by
  refine ⟨installed,decoded,exactWidth ..,fun n => unitsExact xs n pos,
    fun tail width base acc => firstError xs tail width base pos acc,?_⟩
  intro op member ds
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> exact fits _ _ _ 0 0 _ (by decide) (by decide) (by decide)

end ThorC15Digits
