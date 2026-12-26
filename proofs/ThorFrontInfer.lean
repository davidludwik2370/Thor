import ThorFrontScore
import ThorFrontFiles

namespace ThorFrontInfer
open ThorFrontFiles ThorFrontScore

theorem installed : (include_str "../rust/src/dispatch_policy.rs") = rust := by decide +kernel

-- A dollar occurrence introduces a binding. A bare dependent name reads
-- that binding. These score differently in the production planner.
inductive Ty where
  | atom (name : String) (literal : Bool := false)
  | wrap (form : String) (elem : Ty)
  | nominal (site : String) (base : Ty)
  | record (site : String) (args : Ty)
  | arg (name : String) (value rest : Ty)
  | endArgs
  | mapOf (key value : Ty)
  | bind (name : String)
  | use (name : String)
  | prior (name : String) -- value from an earlier local initializer
  deriving DecidableEq, Repr

def render : Ty → String
  | .atom n lit => (if lit then "?" else "") ++ n
  | .wrap k t => k ++ render t
  | .nominal site base => "distinct" ++ site ++ "(" ++ render base ++ ")"
  | .record site args => site ++ "(" ++ render args ++ ")"
  | .arg n t ts => n ++ "=" ++ render t ++ (if ts == .endArgs then "" else "," ++ render ts)
  | .endArgs => ""
  | .mapOf k v => "map[" ++ render k ++ "]" ++ render v
  | .bind n => "$" ++ n
  | .use n => n
  | .prior n => n

abbrev Bindings := List (String × Ty)
abbrev Params := List (String × Ty)

structure Actual where
  site : Location
  ty : Ty
  label : Option String
  spread : Bool
  deriving Repr, DecidableEq

def insert (bs : Bindings) (k : String) (ty : Ty) :=
  if (bs.lookup k).isSome then bs else (k,ty)::bs

theorem preserved {bs k t} (h : List.lookup k bs = some t) (key actual) :
    (insert bs key actual).lookup k = some t := by
  by_cases eq : k = key
  · subst key; simp [insert,h]
  · unfold insert
    split
    · exact h
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq,h]

def collect (bs : Bindings) : Ty → Ty → Bindings
  | .bind k,v => insert bs k v
  | .wrap k t,.wrap j v => if k == j then collect bs t v else bs
  | .record k t,.record j v => if k == j then collect bs t v else bs
  | .arg k t tail,.arg j v more =>
    if k == j then collect (collect bs t v) tail more else bs
  | .mapOf k v,.mapOf l w => collect (collect bs k l) v w
  | _,_ => bs

theorem retained {bs k t} (h : List.lookup k bs = some t) (pat value : Ty) :
    (collect bs pat value).lookup k = some t := by
  induction pat generalizing bs value with
  | atom | use | prior | endArgs | nominal => exact h
  | bind key => exact preserved h key value
  | mapOf _ _ left right =>
    cases value <;> simp only [collect] <;> try exact h
    exact right (left h _) _
  | arg _ _ _ left right =>
    cases value <;> simp only [collect] <;> try exact h
    split
    · exact right (left h _) _
    · exact h
  | wrap s ty ih | record s ty ih =>
    cases value <;> simp only [collect] <;> try exact h
    split
    · exact ih h _
    · exact h

def bindings (bs : Bindings) : List (Ty × Ty) → Bindings
  | [] => bs
  | (t,v)::xs => bindings (collect bs t v) xs

theorem first {bs k t} (h : List.lookup k bs = some t) (xs) :
    (bindings bs xs).lookup k = some t := by
  induction xs generalizing bs with
  | nil => exact h
  | cons x xs ih => exact ih (retained h x.1 x.2)

def nest (ks : List String) (t : Ty) := ks.foldr Ty.wrap t
theorem extract (ks k t rest) :
    (bindings [] ((nest ks (.bind k),nest ks t)::rest)).lookup k = some t := by
  have wrapped : collect [] (nest ks (.bind k)) (nest ks t) = [(k,t)] := by
    induction ks with
    | nil => rfl
    | cons a l ih => simpa [nest,collect] using ih
  rw [bindings,wrapped]
  exact first (by simp) _

def substitute (bs : Bindings) : Ty → Option Ty
  | .atom n lit => some (.atom n lit)
  | .bind k | .use k => bs.lookup k
  | .prior _ => none
  | .wrap k t => (substitute bs t).map (.wrap k)
  | .nominal k t => (substitute bs t).map (.nominal k)
  | .record k t => (substitute bs t).map (.record k)
  | .arg k t ts => do return .arg k (← substitute bs t) (← substitute bs ts)
  | .endArgs => some .endArgs
  | .mapOf k v => do return .mapOf (← substitute bs k) (← substitute bs v)

theorem result {bs k t} (h : List.lookup k bs = some t) (ks) :
    substitute bs (nest ks (.use k)) = some (nest ks t) := by
  induction ks with
  | nil => exact h
  | cons a l ih =>
    simp only [nest,List.foldr_cons,substitute] at *
    rw [ih]; rfl

def canonical (n : String) := if n == "byte" then "u8" else n
def floating (n : String) := ["f16","f32","f64"].contains n
def numeric (n : String) := floating n ||
  ["int","i8","i16","i32","i64","i128","uint","u8","u16","u32","u64","u128","byte","uintptr"].contains n

def underlying : Ty → Ty
  | .nominal _ t => underlying t
  | t => t

def concrete : Ty → Ty → Option Nat
  | .atom a _,.atom b lit => score (canonical a == canonical b) lit (numeric a && numeric b)
  | .wrap k t,.wrap j v =>
    if k == j then (concrete t v).map (· + shapeBonus) else none
  | .nominal a _,.nominal b _ => if a == b then some exactScore else none
  | .nominal _ t,.atom b true => concrete t (.atom b true)
  | .record a ts,.record b vs =>
    if a == b then (concrete ts vs).map (· + exactScore) else none
  | .arg a t ts,.arg b v vs => do
    guard (a == b)
    return (← concrete t v) + (← concrete ts vs)
  | .endArgs,.endArgs => some 0
  | .mapOf k v,.mapOf j w => do return (← concrete k j) + (← concrete v w) + shapeBonus
  | _,_ => none

theorem nominalMatch {a b t v n} (ok : concrete (.nominal a t) (.nominal b v) = some n) :
    a = b ∧ n = exactScore := by
  simp [concrete] at ok
  exact ⟨ok.1,ok.2.symm⟩

theorem sameRecord {a b ts vs n} (ok : concrete (.record a ts) (.record b vs) = some n) :
    a = b ∧ ∃ m, concrete ts vs = some m ∧ n = m + exactScore := by
  simp [concrete] at ok
  obtain ⟨eq,m,h,rfl⟩ := ok
  exact ⟨eq,m,h,rfl⟩

theorem sameArgument {a b t v ts vs n}
    (ok : concrete (.arg a t ts) (.arg b v vs) = some n) :
    a = b ∧ ∃ l r, concrete t v = some l ∧ concrete ts vs = some r ∧ n = l+r := by
  simp [concrete,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨eq,l,h,r,g,rfl⟩ := ok
  exact ⟨eq,l,r,h,g,rfl⟩

def weight (bs : Bindings) : Ty → Ty → Option Nat
  | .bind k,actual => do
    let bound ← bs.lookup k
    let _ ← concrete bound actual
    return genericScore
  | .wrap k t,.wrap j v =>
    if k == j then (weight bs t v).map (· + shapeBonus) else none
  | .record a ts,.record b vs =>
    if a == b then (weight bs ts vs).map (· + exactScore) else none
  | .arg a t ts,.arg b v vs => do
    guard (a == b)
    return (← weight bs t v) + (← weight bs ts vs)
  | .mapOf k v,.mapOf j w => do
    return (← weight bs k j) + (← weight bs v w) + shapeBonus
  | t,v => (substitute bs t).bind (fun expected => concrete expected v)

-- Matching a binder is less specific than spelling the scalar type.
-- The remaining fields can have any score, provided they match identically.
theorem specific {bs k n tail actual m} (owner label : String)
    (h : List.lookup k bs = some (.atom n false)) (rest : weight bs tail actual = some m) :
    let v := Ty.record owner (.arg label (.atom n false) actual)
    weight bs (.record owner (.arg label (.atom n false) tail)) v = some (5+m+5) ∧
    weight bs (.record owner (.arg label (.bind k) tail)) v = some (1+m+5) ∧
    1+m+5 < 5+m+5 := by
  simp [weight,h,rest,guard,substitute,concrete,score,genericScore,exactScore]

theorem conflict {bs k t actual} (bound : List.lookup k bs = some t)
    (incompatible : concrete t actual = none) :
    weight bs (.bind k) actual = none ∧ weight bs (.use k) actual = none := by
  simp [weight,substitute,bound,incompatible]

def total (bs : Bindings) : List (Ty × Ty) → Option Nat
  | [] => some 0
  | (t,v)::xs => do
    let n ← weight bs t v
    let m ← total bs xs
    return n + m

theorem allViable {bs xs n} (h : total bs xs = some n) :
    ∀ p ∈ xs, ∃ m, weight bs p.1 p.2 = some m := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [total,bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,u,hu,_⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with eq | later
    · subst p; exact ⟨v,hv⟩
    exact ih hu p later

-- All remaining arguments after the first label must be named. Match
-- each parameter exactly once, without evaluating actual expressions.
def arrange : Params → List Actual → Option (List Actual)
  | [],[] => some []
  | (key,_)::ps,a::rest => do
    if a.label.isNone then return a :: (← arrange ps rest)
    let args := a::rest
    guard (args.all fun v => v.label.isSome)
    let [one] := args.filter fun v => v.label == some key | none
    return one :: (← arrange ps (args.filter fun v => v.label != some key))
  | _,_ => none

theorem arity {ps args ordered} (ok : arrange ps args = some ordered) :
    ordered.length = ps.length := by
  induction ps generalizing args ordered with
  | nil => cases args <;> simp [arrange] at ok; subst ordered; rfl
  | cons p ps ih =>
    cases args with
    | nil => simp [arrange] at ok
    | cons a rest =>
      simp only [arrange] at ok
      split at ok
      · simp [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨ys,e,rfl⟩ := ok
        simp [ih e]
      · simp only [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        split at ok <;> simp [Option.bind_eq_some_iff] at ok
        obtain ⟨ys,e,rfl⟩ := ok
        simp [ih e]

-- The rearrangement conserves occurrences, including every original
-- source position. Equal types or repeated values cannot hide a lost
-- argument or duplicate evaluation site.
theorem conserved {ps args ordered} (ok : arrange ps args = some ordered) :
    ordered.Perm args := by
  induction ps generalizing args ordered with
  | nil => cases args <;> simp [arrange] at ok; subst ordered; exact .nil
  | cons p ps ih =>
    cases args with
    | nil => simp [arrange] at ok
    | cons a rest =>
      simp only [arrange] at ok
      split at ok
      · simp [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨ys,e,rfl⟩ := ok
        exact .cons a (ih e)
      · simp only [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        split at ok <;> simp [Option.bind_eq_some_iff] at ok
        rename_i item only
        obtain ⟨ys,e,rfl⟩ := ok
        have perm := List.filter_append_perm (fun v => v.label == some p.1) (a::rest)
        rw [only] at perm
        exact (List.Perm.cons item (ih e)).trans perm


end ThorFrontInfer
