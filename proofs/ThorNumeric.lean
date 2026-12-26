import ThorLibrary

/- Typed arithmetic expressions. A machine is chosen at elaboration. Its
   width applies at each operation, not just on the final store. In
   particular a signed value used as an exponent must be interpreted
   *after* any inner wraparound. -/
namespace ThorNumeric
open ThorSemantics ThorCore
abbrev Words := List String

def power (m : Machine) (dst : Bool) (x n : Int) : Action Int :=
  if n < 0 then stop .trap else
    let w := m.high + 1
    let r := if dst then ThorExpr.binary (ThorExpr.times w) (ThorExpr.bits w 1)
      (ThorExpr.bits w x) n.toNat else x ^ n.toNat
    done (reprInt m r)

theorem bits_repr (m : Machine) (x : Int) :
    reprInt m (ThorExpr.bits (m.high+1) x) = reprInt m x := by
  simp [reprInt,ThorExpr.bits]

theorem integer_power (m : Machine) (x n : Int) :
    power m true x n = power m false x n := by
  simp [power,ThorExpr.power,bits_repr]

theorem negative (m : Machine) (dst : Bool) (x n : Int) (h : n < 0) :
    power m dst x n = stop .trap := by simp [power,h]

-- The reader only proposes small closed literal trees here. Exact untyped
-- arithmetic is distinct from typed, wrapping arithmetic. Recompute the
-- value rather than accepting the folded number from Odin.
inductive Closed where
  | lit (n : Nat)
  | pow (base exponent : Closed)

def Closed.number : Closed → Nat
  | .lit n => n
  | .pow a b => a.number ^ b.number

def Closed.code : Closed → Nat
  | .lit n => n
  | .pow a b => Nat.pow a.code b.code

theorem folded (x : Closed) : x.code = x.number := by
  induction x with
  | lit => rfl
  | pow a b i j => rw [Closed.code,i,j]; rfl

def Closed.tokens (dst : Bool) : Closed → Words
  | .lit n => [toString n]
  | .pow x y =>
    let a := x.tokens dst
    let b := y.tokens dst
    let val := toString (Closed.code (.pow x y))
    let test := ["(","("] ++ a ++ [")","+","("] ++ b ++ [")",")"]
    if dst then ["(","(",val,")","when","(","type_of","(","__default_value","("] ++
      test ++ ["=="] ++ test ++ [")",")","==","bool",")","else","(",val,")",")"]
    else a ++ ["**"] ++ b

inductive Expr where
  | literal (tree : Closed)
  | atom (words : Words)
  | neg (x : Expr)
  | group (x : Expr)
  | pow (a b : Expr)

def invoke (a b : Words) : Words :=
  ["__numeric",".","power","("] ++ a ++ [","] ++ b ++ [")"]

-- Both occurrences in the type witness are unevaluated. The two casts
-- in the value positions must use exactly the same witness.
def castPair (a b : Words) : Words :=
  let t := ["(","type_of","(","__default_value","(","true","?","("] ++
      a ++ [")",":","("] ++ b ++ [")",")",")",")","("]
  invoke (t ++ a ++ [")"]) (t ++ b ++ [")"])

def Expr.tokens (dst : Bool) : Expr → Words
  | .literal n => n.tokens dst
  | .atom xs => xs
  | .neg x => "-" :: x.tokens dst
  | .group x => ["("] ++ x.tokens dst ++ [")"]
  | .pow x y =>
    let a := x.tokens dst
    let b := y.tokens dst
    if dst then castPair a b else a ++ ["**"] ++ b

def Expr.eval (m : Machine) (leaf : Words → Action Int) (dst : Bool) : Expr → Action Int
  | .literal n => done (Int.ofNat (if dst then n.code else n.number))
  | .atom xs => leaf xs
  | .group a => a.eval m leaf dst
  | .neg a => ThorSemantics.bind (a.eval m leaf dst) fun x => done (reprInt m (-x))
  | .pow a b =>
    let l := a.eval m leaf dst
    let r := b.eval m leaf dst
    if dst then fun s => match l s with
      | (.error err,t) => (.error err,t)
      | (.ok x,t) => match r t with
        | (.error err,u) => (.error err,u)
        | (.ok n,u) => power m true x n u
    else ThorSemantics.bind l (fun x => ThorSemantics.bind r (power m false x))

theorem ordered (m : Machine) (leaf : Words → Action Int) (e : Expr) :
    e.eval m leaf true = e.eval m leaf false := by
  induction e with
  | literal n => simp [Expr.eval,folded]
  | atom => rfl
  | group _ ih => exact ih
  | neg _ ih => simp only [Expr.eval,ih]
  | pow a b i j =>
    funext s
    simp [Expr.eval,ThorSemantics.bind,i,j,integer_power]
    rcases a.eval m leaf false s with ⟨v,t⟩
    cases v with
    | error => rfl
    | ok => simp only; rcases b.eval m leaf false t with ⟨v,u⟩; cases v <;> rfl

structure Site where
  machine : Machine
  lhs : Words
  value : Expr
  updateAt : Option Nat

def Site.tokens (dst : Bool) (p : Site) : Words :=
  let rhs := p.value.tokens dst
  match p.updateAt with
  | none => p.lhs ++ rhs ++ [";"]
  | some off =>
    if !dst then p.lhs ++ ["**="] ++ rhs ++ [";"] else
    let place := "__big_target_" ++ toString off ++ "_0"
    let arg := "__power_rhs_" ++ toString off
    ["{",place,":=","&","("] ++ p.lhs ++ [")",";",arg,":","type_of","(",place,"^",")","="] ++
      rhs ++ [";",place,"^","="] ++ invoke [place,"^"] [arg] ++ [";","}",";"]

-- An update currently admits only a local identifier as a place. Its
-- address is stable, and the RHS runs before the load through that place.
def Site.run (leaf : Words → Action Int) (store : Words → List Int → Cmd)
    (dst : Bool) (p : Site) : Cmd :=
  let rhs := p.value.eval p.machine leaf dst
  match p.updateAt with
  | none => if p.lhs == ["return"] then ret rhs else ThorSemantics.bind rhs (fun x => store p.lhs [x])
  | some _ => ThorSemantics.bind rhs fun n =>
    ThorSemantics.bind (leaf p.lhs) fun old =>
    ThorSemantics.bind (power p.machine dst old n) fun x => store p.lhs [x]

theorem preserve (leaf : Words → Action Int) (store : Words → List Int → Cmd) (p : Site) :
    p.run leaf store true = p.run leaf store false := by
  simp [Site.run,ordered,integer_power]

end ThorNumeric
