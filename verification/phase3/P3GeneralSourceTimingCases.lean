import P3GeneralSourceTiming
import P3GeneralSourceAuditCases

namespace Production.Standard.General.Source.Raw.Tests.Timing
open PartC
open RequestTests (host)
open Deadline
open AuditCases (timed)
open Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

-- Conversion through binary64, including signed zero and ties.
#guard nanos "0" == some 0
#guard nanos "-0.0" == some 0
#guard nanos "+.5" == some 500000000
#guard nanos "2.E-1" == some 200000000
#guard nanos "1e-99" == some 1
#guard nanos "5e-324" == some 1
#guard nanos "2e-324" == some 0
#guard nanos "9e-999999999999" == some 0
#guard nanos "9e999999999999" == none
#guard nanos "18446744073709549568" == some 18446744073709549568000000000
#guard nanos "18446744073709551615" == none
#guard nanos "0.0009765625" == some 976562
#guard nanos "0.0029296875" == some 2929688
#guard nanos "1." == some 1000000000
#guard ["-0.1","","1_0","1.(1)","0/1","inf","NaN"," 1","1e",".e1"].all
  fun s => (nanos s).isNone

def args (xs : List String) := (Argv.parse ("run" :: xs)).bind limit
#guard args [] == some 0
#guard args ["--run-timeout","0.5","--run-timeout=0"] == some 0
#guard args ["--run-timeout=0","--run-timeout","1e-9"] == some 1
#guard args ["--run-timeout=bad","--run-timeout=0"] == none
#guard args ["--cache-dir","--run-timeout=3"] == some 0
#guard args ["--","--run-timeout=3"] == some 0

def slow : Platform := {host with budget := fun _ => 0}
def fast : Platform := {host with budget := fun _ => 600}
def second : Platform := {host with budget := fun k => if k = Deadline.slot 0 500000000 then 600 else 0}
def read (p : Platform) (x : Input) (steps := 700) := Compile.trial p x 4 steps

def calls (p : Platform) (x : Input) : Option (List (Site × List Value)) := do
  let z ← read p x
  let .executable _ := z.leaf | none
  return z.calls

def failure (p : Platform) (x : Input) : Option (Cause × List (Site × List Value)) := do
  let z ← read p x
  let .invalid c [] := z.leaf | none
  return (c,z.calls)

def secondFails (x : Input) :=
  match calls fast x with
  | some [a,b] =>
    a.1 != b.1 && failure slow x == some (expired a.1,[]) &&
    failure second x == some (expired b.1,[a]) &&
    [a.2,b.2] == [[Jobs.value 21],[Jobs.value 42]]
  | _ => false

#guard secondFails timed
#guard secondFails {timed with argv := ["run","--run-timeout","0.5","--","--run-timeout=0"]}
#guard secondFails {timed with argv := ["vet","--run-timeout=.5","--unverified"]}
#guard (read fast timed 0).isNone
#guard (read slow timed 0).isSome
#guard calls slow {timed with argv := ["build","--run-timeout=-0.00"]} == calls fast timed
#guard (read slow {timed with argv := ["build","--run-timeout=bad"]}).isNone

def timedBody (text : String) := Jobs.body text ["--run-timeout=0.5"]
#guard calls slow (timedBody "n := 42") == some []
#guard calls slow (timedBody "if false { #run plus(1) }") == some []
#guard calls slow (timedBody "n := #runtime twice(21)") == some []
#guard (failure slow (timedBody "n:=1; #run plus(n)")).any (·.1.rule == "phase-run")

def infinite := Request.files "spin :: fn() -> int { spin() }
main :: proc() { z := #run spin() }" "build" "" "" ["--run-timeout=0.5"]
def timedSpin (defn body : String) :=
  Request.files (defn ++ "\nmain :: proc() { z := #run " ++ body ++ " }") "build" "" "" ["--run-timeout=0.5"]
#guard (failure fast infinite).any (·.1.rule == "host-timeout")
#guard (failure fast (timedSpin "go::proc()->int {return go()}" "go()")).any
  (·.1.rule == "host-timeout")
#guard (failure fast (timedSpin "go::fn(x:int)->int {go(x)}" "go(0)")).any
  (·.1.rule == "host-timeout")
#guard (read fast {infinite with argv := ["build"]} 30).isNone

-- The job, the first pending poll and witness length are distinct.
theorem atPoll : Deadline.Observed (AuditCases.one []) 5 1 [⟨2,0⟩] ⟨5,1⟩ := by
  simp [Deadline.Observed,AuditCases.one,Host.Process.eval]
theorem pending : Deadline.Observed (AuditCases.one []) 5 0 [⟨2,0⟩] ⟨5,0⟩ := by
  simp [Deadline.Observed,AuditCases.one,Host.Process.eval]

theorem expiredHere : Miss slow.budget 5 0 (AuditCases.hole []) AuditCases.site := .here rfl
theorem incomplete : Audit.Needs (monitor fast.budget 5 0 (AuditCases.hole [Pilot.encode 1])) :=
  .after (z := ⟨[],.returned [Pilot.encode 1],Literal.initial⟩) (vs := [Pilot.encode 1])
    (Host.Process.finished.mpr ⟨1,rfl⟩) rfl .gap
theorem endlessTimeout (service ns n) : Miss service ns n AuditCases.blocked AuditCases.site := by
  apply Miss.here
  have endless : Host.Process.Continues AuditCases.looping :=
    ⟨fun _ => (),rfl,fun _ => ⟨none,rfl⟩⟩
  cases h : AuditCases.looping.eval (service (Deadline.slot n ns)) 0 AuditCases.looping.initial with
  | none => rfl
  | some z =>
    have eq := Host.Process.finished.mpr ⟨_,h⟩
    rw [(Host.Process.diverges _).mpr endless] at eq
    contradiction

-- A recursive body can contain a closed automatic call. The inner
-- application must be allowed to use the original body, with no
-- pending receipt substituted for itself. Explicit cycles stay open.
def direct := "go::fn(x:int)->int {if x==0{return 42};go(0)}"
def mutualPair := "go::fn(x:int)->int {if x==0{return 41};back(0)+1}
back::fn(x:int)->int {if x==0{return 41};go(0)}"
def check (src : String) (flags : List String := []) :=
  Request.files (src ++ "\nmain::proc(){ y:=#run go(1); if y!=42 { main() } }")
    "build" "" "" flags

#guard Jobs.out (check direct) == Jobs.expected [42,42]
#guard Jobs.out (check mutualPair) == Jobs.expected [41,41,42]
#guard Jobs.out (check direct ["--comptime=required"]) == Jobs.expected [42]
#guard Jobs.out (check direct ["-debug"]) == Jobs.expected [42]
#guard (read slow (check (direct.replace "go(0)" "#run go(0)") ["--run-timeout=.5"])).isNone
#guard (read slow (check (mutualPair.replace "go(0)" "#run go(0)") ["--run-timeout=.5"])).isNone
#guard (failure second (check direct ["--run-timeout=.5"])).any fun (c,items) =>
  c.rule == "host-timeout" && items.map Prod.snd == [[Jobs.value 42]]

end Production.Standard.General.Source.Raw.Tests.Timing
