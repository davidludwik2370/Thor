import CallBatch
import CallPool
import CallPolicy
import CallExampleChecks

namespace Practical.Calls.Jobs
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Example Workers
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000

def initial : Heap × Batch.Slots := (args.heap,[])
def completeSlot (j which : Nat) :=
  Batch.collect both use args.args j (key which) (fun _ => 0)

def partialBatch := completeSlot 3 2 initial
def built := partialBatch.bind (completeSlot 1 1)

-- slots
#guard partialBatch.isSome && built.isSome &&
  built.any (fun s => (s.2.map Prod.fst == [1,3]) &&
    ((Batch.owned s.2).map (·.base.object) == [1,2])) &&
  (partialBatch.bind (completeSlot 3 1)).isNone &&
  (partialBatch.bind (completeSlot 4 9)).isNone &&
  (Batch.collect both use args.args 0 root (fun _ => 0) initial).isNone &&
  (Batch.collect both {use with active := false} args.args 0 (key 1) (fun _ => 0) initial).isNone

theorem prefixDrain {s} (hit : partialBatch = some s) :
    Batch.valid s.1 s.2 ∧ ∀ w ∈ Batch.owned s.2,
      ¬live (Rows.close s.1 (Batch.owned s.2)).shared w.base := by
  have fresh : Fresh args.heap := by
    intro item mem
    simp [args,allocated,claim,Cases.empty] at mem
    subst item
    decide
  have ready := Batch.accumulated fresh (Batch.observed (cat := both) (u := use)
    (args := args.args) (j := 3) (k := key 2) (pick := fun _ => 0)
    (Batch.Steps.start (initial := args.heap)) hit)
  exact ⟨ready,fun w mem => ((Batch.drain ready (.refl _)).2 w mem).2⟩

def interval (j lo hi : Nat) (how : Launch := .remote) : Work.Event :=
  .send ⟨j,4,.part ⟨lo,hi⟩⟩ 8 how
def first := interval 1 0 4
def second := interval 2 4 8 .inlineHere
def done (events : List Work.Event) := Work.run [] events == some []

-- waits
#guard done [first,second,.wait 2 false,.wait 1 false] &&
  done [first,interval 2 2 2,.wait 1 false,.wait 2 false] &&
  !done [first,second,.wait 1 false] &&
  !done [first,second,.wait 1 false,.wait 1 false] &&
  !done [first,second,.wait 2 true,.wait 1 false] &&
  !done [first,interval 1 4 8,.wait 1 false,.wait 1 false] &&
  !done [first,interval 2 3 8,.wait 1 false,.wait 2 false] &&
  !done [interval 1 8 7,.wait 1 false] && !done [interval 1 2 9,.wait 1 false] &&
  !done [interval 1 0 8 .unavailable,.wait 1 false]

open Source.Raw.Work

def encoded := registerJob {} .write [⟨5,true,true⟩] .inlineHere
-- registry
#guard encoded.any (fun q => !Source.Raw.Work.parent q 5 true && !(Source.Raw.Work.done q) &&
  (finish q 0 false).any (fun t => Source.Raw.Work.done t && Source.Raw.Work.parent t 5 true) &&
  (finish q 0 true).isNone &&
  (registerJob q (.part ⟨0,3⟩) [⟨5,true,true⟩] .remote).isNone) &&
  (registerJob {} (.part ⟨0,3⟩) [⟨5,true,true⟩] .remote).any (fun q =>
    (registerJob q .read [⟨5,true,true⟩] .inlineHere).isNone &&
    (registerJob q (.part ⟨3,5⟩) [⟨5,true,true⟩] .inlineHere).isSome &&
    (registerJob q (.part ⟨2,5⟩) [⟨5,true,true⟩] .inlineHere).isNone)

def callEdges : Rules.Effects :=
  [(root,[⟨root.1,.target (key 1)⟩,⟨root.1,.target (key 2)⟩]),(key 1,[])]
def allowed (e : Policy.Action) :=
  Resolved.Core.Allocation.check ((key 2,[⟨(key 2).1,e⟩])::callEdges) [root]

-- helper
#guard Rules.listed callEdges root use && !Resolved.Core.Allocation.check callEdges [root] &&
  allowed (.target root) && allowed .nonAllocating && !allowed .mayAllocate &&
  !allowed .allocate && !allowed .unresolved &&
  !Rules.listed [(root,[⟨root.1,.target (key 1)⟩])] root use

def tasks : Pool.Registry := fun j =>
  if j = 1 ∨ j = 3 then some ⟨use,key (if j = 1 then 1 else 2),issued allocated.1 42⟩ else none

def oneJob := Pool.Event.send 1 .remote
def otherJob := Pool.Event.send 3 .inlineHere
def waitFor (j : Nat) := Pool.Event.finish j (fun _ => 0)
def completed := Pool.finishAll both tasks args.heap

-- correlation
#guard (completed [oneJob,otherJob,waitFor 3,waitFor 1]).any (fun s =>
    s.2.map Prod.fst == [1,3] && (Batch.owned s.2).map (·.base.object) == [1,2]) &&
  (completed [otherJob,oneJob,waitFor 1,waitFor 3]).any (fun s =>
    s.2.map Prod.fst == [3,1] && (Batch.owned s.2).map (·.base.object) == [2,1]) &&
  (completed [oneJob,waitFor 3]).isNone &&
  (completed [oneJob,otherJob,waitFor 3]).isNone &&
  (completed [oneJob,oneJob,waitFor 1]).isNone &&
  (completed [oneJob,waitFor 1,oneJob,waitFor 1]).isNone &&
  (completed [oneJob,waitFor 1,waitFor 1]).isNone &&
  (completed [.send 7 .remote,waitFor 7]).isNone &&
  (completed [.send 1 .unavailable,waitFor 1]).isNone &&
  (Pool.finishAll both tasks expired.heap [oneJob,waitFor 1]).isNone

end Practical.Calls.Jobs
