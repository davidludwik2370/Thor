import VtInputChecks
import VtPathChecks
import VtMethodChecks

namespace Practical.Verdicts.DeliveryChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases InputChecks Decision Native
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

-- Input resolution and the machine model are separate fixtures. The
-- review can provide hints and fuel, never substitute another machine.
def interpretation (s : Scenario) : Meaning := fun _ => machine s
def inspect (p : Startup.Project) (a : Startup.Audit) (s : Scenario)
    (fuel := 6) (fallback := false) : Review (interpretation s) :=
  ⟨p,a,⟨search s fuel,if fallback then .table (table s .relative) else .absent⟩⟩
def trial (p : Startup.Project) (s : Scenario) (fuel := 6) (fallback := false) :=
  inspect p (recognized p) s fuel fallback

def counts : List Finding := [.cleanupStop,.definite,.possible,.definite]
def render (p : Startup.Project) (s : Scenario) (fuel := 6) (fallback := false) :=
  Report.render (trial p s fuel fallback) counts

-- delivery
#guard ok.any fun p =>
  let out := render p {}
  out.verdict == .safe && out.gaps == 0 && out.leaks == 2 && out.possibleLeaks == 1 &&
    out.cleanupStops == 1 && out.trace.isEmpty && Report.status (trial p {}) == 0 &&
    Replay.consistent basic out && Replay.run out.analysis == some .exhausted
-- filled
#guard ok.any fun p =>
  let openRun := render p {} 1
  let proved := render p {} 1 true
  openRun.verdict == .undetermined && openRun.gaps == 1 && openRun.shown.isEmpty &&
    proved.verdict == .safe && proved.gaps == 0 && proved.analysis.visits == [.invariant] &&
    Replay.consistent basic proved && Replay.consistent basic openRun
-- witnessed
#guard ok.any fun p =>
  let run := trial p PathChecks.bad 6 true
  let out := Report.render run counts
  out.verdict == .unsafeCode && out.trace == PathChecks.trace &&
    Report.status run == 3 && out.gaps == 1 && Replay.consistent basic out &&
    Guarantee.confirms run ⟨Cases.main,[0,0],0⟩ &&
    !Guarantee.confirms run ⟨Cases.main,[0,1],0⟩
-- wrongAudit
#guard beta.any fun p =>
  let run := inspect p ⟨key alpha,none⟩ PathChecks.bad
  let out := Report.render run counts
  out.verdict == .undetermined && out.gaps > 0 && out.trace.isEmpty &&
    out.analysis.visits == [.blocked] && Report.status run == 0 &&
    Replay.consistent basic out && !Guarantee.confirms run ⟨Cases.main,[0,0],0⟩
-- late
#guard ok.any fun p =>
  let run := inspect (sdk p) ⟨key ok,none⟩ PathChecks.bad
  let out := Report.render run counts
  out.verdict == .undetermined && out.gaps > 0 && out.trace.isEmpty &&
    out.analysis.preflight && !out.analysis.startup &&
    Replay.run out.analysis == some (.witnessed PathChecks.trace) &&
    !Guarantee.confirms run ⟨Cases.main,[0,0],0⟩ && Report.status run == 0 &&
    Replay.consistent basic out
-- lateAlternative
#guard ok.any fun p =>
  let run := inspect (sdk p) ⟨key ok,none⟩ {} 1 true
  let out := Report.render run counts
  out.verdict == .undetermined && out.analysis.visits == [.invariant] &&
    Replay.consistent basic out
-- noEntry
#guard (src conditional).any fun p =>
  let out := render p {}
  out.analysis.visits.isEmpty && out.verdict == .undetermined && out.gaps > 0 &&
    Replay.consistent basic out
-- configuration
#guard ok.any fun p =>
  let c := cmd ["-no-bounds-check","-no-bounds-check","-no-entry-point"]
  let other := {p with input := {p.input with request := {p.input.request with command := c}}}
  let out := render other {}
  out.verdict == .undetermined && out.gaps == 2 && out.shown.isEmpty && Replay.consistent c out

def detailed := {basic with options :=
  [⟨"--unverified=summary",none⟩,⟨"--unverified",none⟩]}
-- visible
#guard (src simple none detailed).any fun p =>
  let out := render p {extra := .gap}
  out.gaps == 1 && out.shown == out.analysis.reasons && Replay.consistent detailed out &&
    !Replay.consistent basic out && !Replay.consistent detailed {out with gaps := 0} &&
    !Replay.consistent detailed {out with leaks := out.possibleLeaks}
-- changedTrace
#guard ok.any fun p =>
  let out := render p PathChecks.bad
  !Replay.consistent basic {out with trace := [site 2]} &&
    !Replay.consistent basic {out with verdict := .safe} &&
    !Replay.consistent basic {out with cleanupStops := 0}

end Practical.Verdicts.DeliveryChecks
