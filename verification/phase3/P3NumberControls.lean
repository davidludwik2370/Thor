import P3NumberCases
import P3NumberLifetime

namespace Production.Standard.Numbers.Tests
open PartC
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

inductive Action where
  | acquire (id : Nat) (value : String)
  | read (id : Nat)
  | release (id : Nat)
  | output (line : String)
  deriving DecidableEq

def action : Op → Action
  | .acquire _ b => .acquire b.slot b.number.display
  | .read _ b => .read b.slot
  | .release _ b => .release b.slot
  | .output _ line => .output line

-- Same printed result would not imply the original was live at the
-- last use, nor would it detect releasing the wrong generation at exit.
theorem order : (program .whole).map action =
    [.acquire 1 "10",.acquire 2 "20",.read 1,.acquire 3 "10",
     .read 2,.acquire 4 "20",.read 1,.acquire 5 "11",.release 1,.release 2,
     .read 4,.acquire 6 "40",.release 4,.read 6,.read 5,.read 3,
     .output "40 11 10\n",.release 3,.release 6,.release 5] := by decide +kernel

theorem scopedOrder : ((program .scopedValues).drop 12).map action =
    [.output "5 2/3 5/1 0\n", .release 2,.release 4] := by decide +kernel

def moved : List Op :=
  let xs := program .whole
  xs.take 6 ++ (xs.drop 8).take 1 ++ (xs.drop 6).take 2 ++ xs.drop 9

def stale : List Op :=
  let xs := program .whole
  xs.dropLast ++ (xs.drop 9).take 1

def aliased : List Op :=
  let xs := program .whole
  xs.take 3 ++ xs.take 1 ++ xs.drop 4

def erroneous : List (List Op) :=
  [moved,stale,aliased,(program .whole).dropLast,
   program .whole ++ (program .whole).drop 19,
   program .whole ++ ((program .whole).drop 2).take 1]

theorem controls : erroneous.length = 6 ∧ erroneous.all (fun xs => !complete xs) := by
  decide +kernel

def outcome (ops : List Op) (choice : Nat) : Option Stop :=
  (Flow.play (m := machine ops) (fun _ => choice) 80 (begin ops)).map (·.result)

def fault (why : String) : Option Stop → Bool
  | some (.trapped _ message) => message == why
  | _ => false

example : fault "allocation" (outcome (program .whole) 1) := by decide +kernel
example : fault "missing owner" (outcome moved 0) := by decide +kernel
example : fault "missing owner" (outcome stale 0) := by decide +kernel
example : outcome [.acquire ("",0,1) ⟨.whole 0,1,false⟩,
    .release ("",2,3) ⟨.whole 0,1,false⟩] 1 = some (.returned []) := by decide +kernel
example : fault "numeric storage mismatch" (outcome
    [.acquire ("",0,1) ⟨.whole 1,1,false⟩,.read ("",2,3) ⟨.whole 2,1,false⟩] 0) :=
  by decide +kernel

example : literal .rational "0.002500" = some (.fraction (1/400)) := by decide +kernel
example : literal .integer "1.0" = none := by decide +kernel
example : literal .rational "1..0" = none := by decide +kernel
example : literal .integer "٣" = none := by decide +kernel
example : integer "<<" 1 (-1) = none := by decide +kernel
example : integer "/" (-7) (-3) = some 2 := by decide +kernel
example : rational "**" 2 (1/2) = none := by decide +kernel
example : rational "**" 0 (-1) = none := by decide +kernel
example : rational "**" 0 0 = some 1 := by decide +kernel
example : rational "%%" (7/2) (-2) = some (-1/2) := by decide +kernel
example : rational "%" (-7/2) (-2) = some (-3/2) := by decide +kernel

end Production.Standard.Numbers.Tests
