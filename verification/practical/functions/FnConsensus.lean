import FnSegment
import CallPool

namespace Practical.CheckedFn.Consensus
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Practical.Calls Flow History Safety
set_option autoImplicit false

def input (s : Pool.State) (job : Pool.Request) : Activation.Input := ⟨s.heap,[job.input]⟩

-- One scheduling successor per job suffices only when every possible
-- normal return agrees on both the complete heap and its owner slots.
-- A trapping arm has no scheduling successor.
def outputs (x : Activation.Input) (f : Activation.Code) (s out : Pool.State) (id : Nat) :
    Scan.Test machine :=
  {Activation.scan x f with result := fun q vs =>
    ((Activation.review x f).output q vs).any fun c =>
      c.caller == out.heap && ((id,Batch.produced c)::s.slots) == out.slots}

def check (cat : Graph.Catalog Activation.Code) (jobs : Pool.Registry)
    (s out : Pool.State) (e : Pool.Event) : Bool :=
  match e with
  | .send id _ => (jobs id).any fun job =>
    SourcePlace.Calls.Replay.Loans.available s.heap (path (.local 0) job.input)
  | .finish id _ => (jobs id).any fun job =>
    (Graph.find cat job.target).any fun node =>
      let x := input s job
      Activation.accepts x false node.code &&
        Scan.all (outputs x node.code s out id) node.code.fuel (Activation.start x node.code)

variable {cat : Graph.Catalog Activation.Code} {jobs : Pool.Registry} {s out : Pool.State}
    {id : Nat} {pick : machine.Control → Nat} {r : Graph.Node Activation.Code} {job : Pool.Request}

theorem worker (agree : check cat jobs s out (.finish id pick))
    (found : jobs id = some job) (selected : Graph.find cat job.target = some r) :
    Activation.accepts (input s job) false r.code ∧
    Scan.all (outputs (input s job) r.code s out id) r.code.fuel
      (Activation.start (input s job) r.code) := by
  simpa [check,found,selected] using agree

theorem sameOutput (agree : check cat jobs s out (.finish id pick))
    (found : jobs id = some job) (selected : Graph.find cat job.target = some r)
    {log q} (ran : Segment.Raw (Activation.review (input s job) r.code)
      (Activation.start (input s job) r.code) log q)
    {i vs} (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ c, (Activation.review (input s job) r.code).output q vs = some c ∧
      c.caller = out.heap ∧ ((id,Batch.produced c)::s.slots) = out.slots := by
  obtain ⟨ok,pass⟩ := worker agree found selected
  have yes := Activation.checked ok
  rw [← Segment.same] at yes
  have result := Scan.result pass (Segment.reached yes ran).1 done
  simp only [outputs] at result
  cases hit : (Activation.review (input s job) r.code).output q vs with
  | none => rw [hit] at result; contradiction
  | some c =>
    rw [hit] at result
    exact ⟨c,rfl,by simpa using result⟩

end Practical.CheckedFn.Consensus
