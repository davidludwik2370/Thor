import HLimits
import HChecks

namespace Practical.Hardening.LimitsChecks
open Practical.Hardening.Control Practical.Hardening.Limits VetVerdict
open Practical.Hardening.Controls (initial)
set_option autoImplicit false

def finish := Code.jump (.ret [])
def stop := Code.jump .stop
def split := beginAt (.choose .dynamic finish stop)

def inspect (l r : Finding) : Outcome → Finding
  | .normal .. => l
  | .stopped .. => r
  | .invalid => .unknown

def attemptAt (n : Nat) (l r : Finding) (depth := 2) : Attempt :=
  ⟨depth,n,inspect l r⟩

def allClear := attemptAt 3 .clear .clear
def blocked := attemptAt 3 .unknown .unknown
def left := attemptAt 3 .clear .unknown
def right := attemptAt 3 .unknown .clear
def suspect := attemptAt 3 .clear (.candidate false)
def lastHit := attemptAt 3 .unknown (.candidate true)
def fastHit := attemptAt 2 (.candidate true) .unknown

theorem exactBudget : decide true split allClear blocked = .proved := by decide +kernel
theorem noWork : decide true split {allClear with budget := 0} blocked = .openGoal := by decide +kernel
theorem pending : decide true split {allClear with budget := 2} blocked = .openGoal := by decide +kernel
theorem remainingDepth : decide true split {allClear with depth := 1} blocked = .openGoal := by decide +kernel
theorem partials : decide true split left right = .openGoal := by decide +kernel
theorem freshStart : decide true split left allClear = .proved := by decide +kernel
theorem hypothetical : decide true split suspect blocked = .openGoal := by decide +kernel
theorem lateProof : decide true split suspect allClear = .proved := by decide +kernel
theorem firstHit : decide true split fastHit allClear = .violation := by decide +kernel
theorem laterHit : decide true split lastHit blocked = .violation := by decide +kernel
theorem hidden : decide true split {lastHit with budget := 2} blocked = .openGoal := by decide +kernel
theorem openEntry : decide false split allClear allClear = .openGoal := by decide +kernel
theorem unconfirmed : decide false split fastHit blocked = .openGoal := by decide +kernel

def repeated := beginAt (.choose (.input 3 true) (.choose (.input 3 true) finish stop) finish)
theorem correlated : decide true repeated {left with depth := 3} blocked = .proved := by decide +kernel
theorem unbounded : decide true (beginAt (.loop 5 (.jump .next) (.jump .next)))
    allClear blocked = .openGoal := by decide +kernel

def owner (free : Bool) : Route.Routine :=
  ⟨.seq (.act (.create 2)) (if free then .seq (.later (.drop 2)) finish else finish),[],[]⟩
def trial (free : Bool) (n : Nat) :=
  let r := owner free
  let a := attempt initial r [] ⟨n,1,fun _ => true⟩
  decide true (beginAt r.body) a blocked
theorem closedOwner : trial true 8 = .proved := by decide +kernel
theorem missingOwner : trial false 8 = .openGoal := by decide +kernel
theorem beforeCleanup : trial true 2 = .openGoal := by decide +kernel
theorem absent : bypass true true true [] = false := by decide +kernel
theorem partialProof : bypass false true true [true] = false := by decide +kernel
theorem differentContext : bypass true false true [true] = false := by decide +kernel
theorem everyVisit : bypass true true true [true,true] = true := by decide +kernel
theorem earlierVisit : bypass true true true [false,true] = false := by decide +kernel
theorem laterVisit : bypass true true true [true,false] = false := by decide +kernel

def mode (n : Nat) : Finding := match n%4 with
  | 0 => .clear
  | 1 => .unknown
  | 2 => .candidate false
  | _ => .candidate true

def row (n : Nat) :=
  let a := attemptAt (n/16%4) (mode n) (mode (n/4))
  let b := attemptAt 3 (if n.testBit 6 then .clear else .unknown)
                       (if n.testBit 7 then .clear else .unknown)
  match decide (n.testBit 8) split a b with
  | .openGoal => 0
  | .proved => 1
  | .violation => 2

def jumped (n : Nat) :=
  let word := n/8+1
  let visits := (List.range word.log2).map fun i => word.testBit i
  bypass (n.testBit 0) (n.testBit 1) (n.testBit 2) visits

end Practical.Hardening.LimitsChecks
