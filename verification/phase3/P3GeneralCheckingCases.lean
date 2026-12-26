import P3GeneralChecking
import P3GeneralCommandCases
import P3GeneralPolicyCases

namespace Production.Standard.General.Source.Checks.Tests
open PartC Control.Cases
open Policy.Cases (policies remake)
open Sequence.Tests (jobs profile)
set_option autoImplicit false

theorem independent (x y deriv : Cause) :
    peers (requires (.invalid x []) (fun _ => .invalid deriv [])) (.invalid y []) =
      .invalid x [y] ∧
    peers (.invalid x []) .incomplete = .incomplete ∧
    requires .ready (fun _ => .incomplete) = .incomplete ∧
    retained false (fun _ => .invalid x []) = .ready ∧
    retained true (fun _ => .invalid x []) = .invalid x [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem beforeJobs (w) :
    assess w (request profile (requires (declarations policies
         [⟨site 1,site 2,.typeQuery⟩,⟨site 1,site 3,.read⟩])
        (fun _ => .incomplete)) (fun _ => some jobs)) =
      .decided (.invalid ⟨"check","attr-unused",site 2,[site 1]⟩ []) := by
  apply refused

theorem pending (w) :
    assess w (request profile .incomplete (fun _ => some jobs)) = .missing ∧
    assess w (request profile .ready (fun _ => (none : Option (Sequence.Steps Nat)))) = .missing :=
  ⟨rfl,rfl⟩

theorem active (w) :
    assess w (request profile (retained false (fun _ => .incomplete)) (fun _ => some jobs)) =
      .decided (.valid (Sequence.semantics (Sequence.Tests.rt paths) (trace [1,2]))) := by
  apply completed.mpr
  exact .inl ⟨rfl,jobs,rfl,by rw [Sequence.Tests.inOrder]; rfl⟩

def source (p : String) : Notice where
  phase := "comptime"
  rule := "host-failure"
  primary := (p,1,2)
  related := [("other.odin",3,4)]
  message := "no value"

def files : String → Option (Nat × List Diagnostic.Segment) :=
  fun f => if f = "generated.odin" then remake (site 6) f
           else if f = "other.odin" then remake ("inner.odin",2,3) f else none

theorem nestedNotes :
    (project [files,fun f => if f = "inner.odin" then remake (site 3) f else none]
      (source "generated.odin")).map cause =
        some (Host.jobCause (site 6) (.trapped (site 3) "no value")) := by
  rfl

theorem invalidNote :
    project [files] {source "generated.odin" with related := [("other.odin",3,11)]} = none ∧
    project [files] {source "generated.odin" with primary := ("generated.odin",8,7)} = none ∧
    project [files] {source "generated.odin" with related := [("other.odin",9,3)]} = none :=
  ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Source.Checks.Tests
