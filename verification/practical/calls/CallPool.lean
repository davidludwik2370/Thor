import CallWorkers
import CallBatch

namespace Practical.Calls.Pool
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Workers
set_option autoImplicit false

-- One read-only input per independent job. The immutable registration
-- supplies the captured target and argument at both send and wait.
structure Request where
  atSite : Graph.Use
  target : Callee
  input : Handle

abbrev Registry := Nat → Option Request
structure State where
  active : Active
  heap : Heap
  slots : Batch.Slots

inductive Event where
  | send (job : Nat) (how : Launch)
  | finish (job : Nat) (pick : machine.Control → Nat)

variable (cat : Graph.Catalog Activation.Code) (jobs : Registry)

def task (id : Nat) (r : Request) : Task := ⟨id,r.input.window.base.generation,.read⟩

def step (s : State) : Event → Option State
  | .send j how => do
    let req ← jobs j
    guard (j ∉ s.slots.map Prod.fst)
    guard (Batch.approve cat req.atSite ⟨s.heap,[req.input]⟩ && req.atSite.active &&
      !Targets.walk req.atSite.env req.atSite.expr (fun v => v != some req.target))
    let next ← Work.step s.active (.send (task j req) req.input.window.size how)
    return {s with active := next}
  | .finish j pick => do
    let req ← jobs j
    guard (task j req ∈ s.active)
    let next ← Work.step s.active (.wait j false)
    let endOf ← Batch.collect cat req.atSite [req.input] j req.target pick (s.heap,s.slots)
    return ⟨next,endOf.1,endOf.2⟩

def run (s : State) : List Event → Option State
  | [] => some s
  | e::es => (step cat jobs s e).bind fun t => run t es

variable {cat jobs}
def Good (cat : Graph.Catalog Activation.Code) (initial : Heap) (s : State) :=
  Work.independent s.active ∧ Batch.Steps cat initial s.heap s.slots

theorem next {initial s t e} (ok : Good cat initial s)
    (yes : step cat jobs s e = some t) : Good cat initial t := by
  cases e with
  | send j how =>
    simp only [step,bind,Option.bind_eq_some_iff] at yes
    obtain ⟨_,_,_,_,_,_,_,hit,done⟩ := yes
    cases done
    exact ⟨Work.preserved ok.1 hit,ok.2⟩
  | finish j pick =>
    simp only [step,bind,Option.bind_eq_some_iff] at yes
    obtain ⟨_,_,_,_,_,hit,_,ran,done⟩ := yes
    cases done
    exact ⟨Work.preserved ok.1 hit,Batch.observed ok.2 ran⟩

theorem reachable {initial s t es} (ok : Good cat initial s)
    (ran : run cat jobs s es = some t) : Good cat initial t := by
  induction es generalizing s with
  | nil => cases ran; exact ok
  | cons e es ih =>
    obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (next ok hit) rest

theorem completion {s t j pick}
    (hit : step cat jobs s (.finish j pick) = some t) :
    ∃ r, jobs j = some r ∧ task j r ∈ s.active ∧
      (∀ a, a ∈ t.active ↔ a ∈ s.active ∧ a.job ≠ j) ∧
      Batch.collect cat r.atSite [r.input] j r.target pick (s.heap,s.slots) =
        some (t.heap,t.slots) := by
  simp only [step,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨r,found,_,present,_,wait,_,ran,done⟩ := hit
  cases done
  exact ⟨r,found,by simpa [guard] using present,(completeExactly wait).2,ran⟩

theorem results {h out es} (fresh : Fresh h)
    (ran : run cat jobs ⟨[],h,[]⟩ es = some out) :
    Work.independent out.active ∧ Batch.valid out.heap out.slots := by
  have ok := reachable (initial := h) ⟨by simp [Work.independent],.start⟩ ran
  exact ⟨ok.1,Batch.accumulated fresh ok.2⟩

def finishAll (c : Graph.Catalog Activation.Code) (registry : Registry) (h : Heap) (es : List Event) :=
  (run c registry ⟨[],h,[]⟩ es).bind fun s =>
    if s.active.isEmpty then some (s.heap,s.slots) else none

theorem settled {h es k xs} (fresh : Fresh h)
    (done : finishAll cat jobs h es = some (k,xs)) :
    run cat jobs ⟨[],h,[]⟩ es = some ⟨[],k,xs⟩ ∧ Batch.valid k xs := by
  obtain ⟨⟨pending,heap,slots⟩,ran,success⟩ := Option.bind_eq_some_iff.mp done
  cases pending with
  | nil =>
    change some (heap,slots) = some (k,xs) at success
    cases success
    exact ⟨ran,(results fresh ran).2⟩
  | cons => contradiction

end Practical.Calls.Pool
