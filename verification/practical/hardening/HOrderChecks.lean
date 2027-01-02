import HOrder

namespace Practical.Hardening.OrderChecks
open Practical.Hardening.Order
set_option autoImplicit false

def rule (n : Nat) : Rule :=
  match n with
  | 0 => .range false false
  | 1 => .range true false
  | 2 => .range false true
  | 3 => .range true true
  | 4 => .member false
  | 5 => .member true
  | 6 => .power
  | 7 => .reduce false false
  | 8 => .reduce false true
  | 9 => .reduce true false
  | 10 => .reduce true true
  | _ => .digits

def input (i : Nat) : Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (1,2,2,8)
  | 1 => (2,2,1,0)
  | 2 => (3,1,3,0)
  | _ => (2,3,2,9)

def arg (i cut : Nat) (e : Expr) : Expr := if i = cut then .leave i else e

def trial (r : Rule) (i cut : Nat) (active : Bool) :=
  let (x,y,z,new) := input i
  let a := Expr.visit 1 (arg 1 cut .read)
  let b := Expr.visit 2 (.write new (arg 2 cut (.lit y)))
  let c := Expr.visit 3 (arg 3 cut (.lit z))
  let selected := Expr.helper (.strict r a b c)
  let guard := Expr.visit 5 (.query (.visit 9 (.leave 9)) active.toNat)
  let e := Expr.helper (.choose guard selected (.visit 6 (.lit 6)))
  finish 77 7 8 (run (lower e .done) [] ⟨x,[]⟩)

def row (n : Nat) : String :=
  match trial (rule (n%12)) (n/12%4) (n/48%4) (n ≥ 192) with
  | .normal [value,site] s =>
    let log := s.events.foldl (fun v i => 10*v+i) 0
    s!"{value} {site} {s.cell} {log}"
  | _ => "missing"

theorem lazyArm : row 150 = "6 0 1 5678" := by decide +kernel
theorem lowMiss : row 192 = "0 0 8 512378" := by decide +kernel
theorem lowMissStillStops : row 336 = "77 3 8 51238" := by decide +kernel
theorem openEnd : row 216 = "0 0 0 512378" := by decide +kernel
theorem closedEnd : row 217 = "1 0 0 512378" := by decide +kernel
theorem negate : row 219 = "0 0 0 512378" := by decide +kernel
theorem firstHitStillStops : row 352 = "77 3 0 51238" := by decide +kernel
theorem rightPower : row 234 = "512 0 9 512378" := by decide +kernel
theorem minSnapshot : row 199 = "1 0 8 512378" := by decide +kernel
theorem minBorrow : row 200 = "2 0 8 512378" := by decide +kernel
theorem maxSnapshot : row 201 = "2 0 8 512378" := by decide +kernel
theorem maxBorrow : row 202 = "8 0 8 512378" := by decide +kernel
theorem beforeWrite : row 251 = "77 1 1 518" := by decide +kernel
theorem afterWrite : row 299 = "77 2 8 5128" := by decide +kernel
theorem lateExit : row 347 = "77 3 8 51238" := by decide +kernel
theorem normal : row 203 = "122 0 8 512378" := by decide +kernel

def sample := Expr.visit 4 (.lit 1)
def check (a b c : Expr) :=
  run (lower (.strict .digits a b c) .done) [] ⟨1,[]⟩

theorem repeatedSite : check sample sample sample = .normal [111] ⟨1,[4,4,4]⟩ := by decide +kernel
theorem lostEffect : check sample sample sample ≠ check sample (.lit 1) sample := by decide +kernel
theorem reordered : check sample (.visit 3 (.lit 1)) sample ≠
    check (.visit 3 (.lit 1)) sample sample := by decide +kernel
theorem duplicated : check sample sample sample ≠
    check sample (.visit 4 sample) sample := by decide +kernel
theorem swallowed : check sample (.helper (.leave 3)) sample ≠
    check sample (.helper (.lit 0)) sample := by decide +kernel
theorem wrongSite : check sample (.leave 3) sample ≠ check sample (.leave 4) sample := by decide +kernel
theorem afterStop : check sample (.leave 3) (.visit 9 sample) =
    check sample (.leave 3) sample := by decide +kernel
theorem witnessOnly : check sample (.query (.leave 3) 1) sample =
    check sample (.lit 1) sample := by decide +kernel

end Practical.Hardening.OrderChecks
