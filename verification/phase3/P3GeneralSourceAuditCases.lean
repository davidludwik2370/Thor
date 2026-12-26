import P3GeneralSourceAudit
import P3GeneralSourceJobCases
import P3SameProjectTests

namespace Production.Standard.General.Source.Raw.Tests.AuditCases
open PartC
open RequestTests (host)
open Resolved.Core
open Reviewed.Tests (installed ask prepared)
open Reference.Tests (store byteValues)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

def two := "package main
twice :: fn(x:int) -> int { 2*x }
plus :: proc(x:int, y:int=1) -> int {return x+y}
main :: proc() {
  z := twice(#run plus(20))
  if z != 42 { main() }
}
"

theorem settles {x : Input} {i : Origins.Prepared} {d n}
    (start : Scope.Entry installed host x i)
    (hit : (Compile.trial host x d n).isSome) : Audit.Independent installed host x := by
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp hit
  exact fun a b => (Compile.fromBytes start found a).trans (Compile.fromBytes start found b).symm

-- Even a zero-step miss and a shallow discovery miss say nothing about
-- whether the same source needs a missing rule.
#guard (Compile.trial host (ask two .build) 4 0).isNone
#guard (Compile.trial host (ask two .build) 0 800).isNone
#guard Jobs.out (ask two .build) == Jobs.expected [21,42]

#guard Jobs.out (ask two .run) == Jobs.expected [21,42]
#guard Jobs.out (ask two .vet) == Jobs.expected [21,42]

-- Same jobs, one additional command option. Admission succeeds.
-- The finite deadline now observes both reached jobs on this platform.
def timed : Input := {ask two .build with argv := ["build","--run-timeout=0.5"]}
def selected := ThorShipReads.run (Physical.effective timed)
  (Origins.prepare host (Origins.request timed))
def input := selected.getD (prepared two .build)

theorem entered : Scope.Entry installed host timed input := by
  refine ⟨?_,store (byteValues (two.toUTF8.data.toList)) "build",?_,trivial⟩
  · decide +kernel
  · have ne : input.entries.isEmpty = false := by decide +kernel
    intro eq
    rw [eq] at ne
    contradiction

#guard Process.supported host (Reviewed.canonical input)
#guard ((Requests.key (Reviewed.canonical input)).command.last "--run-timeout") == some "0.5"
#guard Jobs.out timed == Jobs.expected [21,42]

#guard Compile.native host (Reviewed.canonical input)
#guard Deadline.limit (Requests.key (Reviewed.canonical input)).command == some 500000000

-- Object output needs its own entry and interface selection. The
-- executable interpretation cannot claim complete command coverage.
def object : Input := {ask two .build with argv := ["build","-build-mode:obj"]}
def objInput := (ThorShipReads.run (Physical.effective object)
  (Origins.prepare host (Origins.request object))).getD (prepared two .build)

theorem objEntry : Scope.Entry installed host object objInput := by
  refine ⟨?_,store (byteValues (two.toUTF8.data.toList)) "build",?_,trivial⟩
  · decide +kernel
  · have ne : objInput.entries.isEmpty = false := by decide +kernel
    intro eq
    rw [eq] at ne
    contradiction

theorem stillOpen : ¬Audit.Covers installed := by
  intro covered
  exact Audit.nativeMissing objEntry (by decide +kernel)
    ((Audit.independentExactly objEntry).mpr (covered _ _ _ objEntry))

def site : Site := ("/p/main.thor",0,1)
def one (vs : List Value) : Host.Process :=
  ⟨Unit,(),fun _ _ => .halt (.returned vs) Literal.initial⟩
def hole (vs : List Value) := Compile.Script.request site (one vs) fun _ _ => .gap

theorem reached : Audit.Needs (hole [Pilot.encode 42]) :=
  .after (z := ⟨[],.returned [Pilot.encode 42],Literal.initial⟩) (vs := [Pilot.encode 42])
    (Host.Process.finished.mpr ⟨1,rfl⟩) rfl .gap

-- An invalid reply never enters the continuation.
#guard ((hole []).sample 1 [] []).isSome
#guard ((hole [Pilot.encode 1,Pilot.encode 2]).sample 1 [] []).isSome
#guard ((hole [Pilot.encode 42]).sample 1 [] []).isNone

theorem failedReply : ¬Audit.Needs (hole []) := by
  refine Audit.finished (n := 1) (es := []) (seen := []) (out :=
    ⟨.invalid (Flow.jobCause site (.returned [])) [],[],[(site,[])]⟩) ?_
  simp [hole,Compile.Script.sample,one,Host.Process.eval,Host.answer]

def looping : Host.Process := ⟨Unit,(),fun _ _ => .advance none ()⟩
def blocked := Compile.Script.request site looping fun _ _ => .gap

theorem silent (w : ThorShipReads.World) (tail : Flow.Plan) :
    Flow.resolve w [] (blocked.plan tail) = none := by
  have endless : Host.Process.Continues looping := ⟨fun _ => (),rfl,fun _ => ⟨none,rfl⟩⟩
  exact Compile.diverges endless tail w []

theorem neverReached : ¬Audit.Needs blocked :=
  Audit.blocked (w := fun _ => none) (es := []) fun a b => (silent _ a).trans (silent _ b).symm

end Production.Standard.General.Source.Raw.Tests.AuditCases
