import CleanupHandoff
import CleanupRetained
import StorageContainerChecks
import P3GeneralLifetimeCases

namespace Practical.Cleanup.HandoffChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Agreement Lifetime Spec.Custody
open Agreement.Cases
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def given : Contracts.Component := ⟨"value",("call",1,1),.flat⟩
def out : Contracts.Component := ⟨"result",("call",2,2),.flat⟩
def src : Argument := ⟨given,x,[],[],[]⟩
def prior := claim pair.2 8 7 (Pilot.encode 22)
def target := claim prior.2 9 3 (Pilot.encode 11)
def dst (ys : List Window) : Argument :=
  ⟨out,stamp target.2 answerFlag.result [] target.1,[],[prior.1],ys⟩
def demand : Contracts.Demand :=
  ⟨given,⟨.take,["value"],some test,("call",1,2)⟩,some out⟩
def promise : Contracts.Promise := ⟨out,⟨.returnOwned,[],none,("call",3,1)⟩,.owned⟩
def summary : Contracts.Summary := ⟨[{demand with destination := none}],[promise]⟩
def finalHeap := Flow.reissue target.2 pair.1.base 5
def transfer : Row := ⟨none,target.2,some (.transfer pair.1),finalHeap,[x]⟩
def frame : Frame := ⟨target.2,finalHeap,[transfer],[],some answerFlag,[src],[(out,moved)]⟩
def pushed (ys : List Window) : Frame := {frame with inputs := [src,dst ys],outputs := []}
def added := pushed [prior.1,moved.allocation]
def unchanged : Frame :=
  {pushed [prior.1] with after := target.2, body := [], flag := some {answerFlag with value := false}}

-- origin
#guard Handoff.selected answerFlag answerFlag test &&
  !Handoff.selected answerFlag {answerFlag with revision := 1} test &&
  !Handoff.selected answerFlag {answerFlag with activation := 6} test &&
  !Handoff.selected answerFlag {answerFlag with result := x.localSlot} test &&
  !Handoff.selected answerFlag answerFlag {test with positive := false}

-- addition
#guard Handoff.add added src (dst [prior.1,moved.allocation]) demand &&
  !Handoff.add added src (dst [moved.allocation]) demand &&
  !Handoff.add added src (dst [prior.1,pair.1]) demand &&
  !Handoff.add added src (dst [prior.1,moved.allocation]) {demand with destination := some given} &&
  !Handoff.add {unchanged with flag := none} src (dst [prior.1]) demand &&
  !Handoff.add frame src (dst [prior.1,moved.allocation]) demand &&
  !Handoff.add (pushed [moved.allocation]) src (dst [moved.allocation]) demand &&
  !Handoff.add (pushed [prior.1,prior.1]) src (dst [prior.1,prior.1]) demand &&
  Handoff.add unchanged src (dst [prior.1]) demand &&
  !Handoff.add unchanged src (dst [prior.1,moved.allocation]) demand

-- taken
#guard Handoff.eligible summary frame promise moved [] &&
  Handoff.eligible summary frame promise moved [prior.1,target.1] &&
  !Handoff.eligible summary frame promise moved [prior.1,prior.1] &&
  !Handoff.eligible summary {frame with outputs := [(out,moved),(out,moved)]} promise moved [] &&
  !Handoff.eligible summary frame promise moved [moved.allocation] &&
  !Handoff.eligible summary {frame with body := []} promise moved [] &&
  !Handoff.eligible summary {frame with outputs := [(given,moved)]} promise moved [] &&
  !Handoff.eligible summary {frame with flag := unchanged.flag} promise moved [] &&
  !Handoff.eligible {summary with demands := []} frame promise moved [] &&
  !Handoff.eligible {summary with returns := []} frame promise moved [] &&
  Handoff.eligible {summary with demands := []} {frame with before := start} promise moved []

open Practical.Storage

theorem arena :
    Contracts.Containers.Releases Checks.outer.2 (Arena.owned ContainerChecks.regions)
      (Arena.after Checks.outer.2 [Checks.outer.1,Checks.payload.1]) ∧
    (Rows.ids [Checks.outer.1,Checks.payload.1]).Nodup :=
  Rows.regions ContainerChecks.build_arena

theorem keyLifetime :
    Keys.backed (retire Checks.outer.2 Checks.outer.1.base) (ContainerChecks.key Checks.row) ∧
    ¬ Keys.backed (retire Checks.outer.2 Checks.payload.1.base) (ContainerChecks.key Checks.row) := by
  have ok : Keys.backed Checks.outer.2 (ContainerChecks.key Checks.row) := by
    intro i r mem
    change (i,r) ∈ [(0,Checks.payload.1.base)] at mem
    simp at mem
    obtain ⟨rfl,rfl⟩ := mem
    exact ⟨⟨(Checks.payload.1.base,Pilot.encode 42),by decide +kernel,rfl,rfl⟩,rfl⟩
  have steps (w : Window) (good : Flow.endable Checks.outer.2 w) :
      Contracts.Containers.Releases Checks.outer.2 [w] (retire Checks.outer.2 w.base) :=
    .next (Flow.endableIff.mp good) (.nil _)
  rw [Retained.afterRelease (steps Checks.outer.1 (by decide +kernel)) ok,
    Retained.afterRelease (steps Checks.payload.1 (by decide +kernel)) ok]
  simp [ContainerChecks.key,Checks.row,Checks.payload,Checks.outer,Graph.pointer,
        sameAllocation,title,claim,Checks.start]

end Practical.Cleanup.HandoffChecks
