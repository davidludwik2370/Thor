import MsHelpers
import MsStaged
import MsDispatch
import MsMethods

namespace Practical.Memory.Target
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Practical.Verdicts

-- Normalize one helper group to its observable event. No permission
-- check filters attempted operations. An illegal access still has a site
-- and a full operand even though its successor is irrelevant.
def renew (h : Heap) (old : Window) (key t : Nat) (v : Value) :=
  let p := Buffers.acquire h key t
  Buffers.populate {p with world := retire p.world old.base} v

theorem replaced (h old key t v) :
    renew h old key t v = replaceBlock h old.base key t v := rfl

theorem sameOnSuccess {h w} (fresh : Fresh h) (yes : permitted h (.relocate w)) (key t v) :
    renew h w key t v = Relocation.replace h (some w) key t v :=
  (Relocation.commute (Relocation.generation fresh (endableIff.mp yes).1) key t v).symm

variable (m : Machine)

def execute (h : Heap) : Flow.Instruction m.Control → Stop ⊕ Move m
  | .stop status => .inl status
  | .advance atSite out pc => .inr ⟨atSite,none,out,h,pc⟩
  | .allocate p key t v k =>
    let (w,heap) := Buffers.issue h key t v
    .inr ⟨some p,none,none,heap,k w⟩
  | .load p w i n ty k =>
    let saved := Buffers.copy m.pointerBytes h w i n ty
    .inr ⟨some p,some (.read w i n),none,h,k (saved.getD ⟨ty,[],[]⟩)⟩
  | .store p w i v pc =>
    let stored := writeWindow m.pointerBytes h w i v
    .inr ⟨some p,some (.write w i v.bits.length),none,stored.getD h,pc⟩
  | .release p w pc => .inr ⟨some p,some (.release w),none,retire h w.base,pc⟩
  | .transfer p w k =>
    let (owner,heap) := Buffers.handoff h w
    .inr ⟨some p,some (.transfer w),none,heap,k owner⟩
  | .relocate p w key t v k =>
    let (dest,heap) := renew h w key t v
    .inr ⟨some p,some (.relocate w),none,heap,k dest⟩
  | .indirect p target pc => .inr ⟨some p,some (.indirect target),none,h,pc⟩
  | .opaque p out pc => .inr ⟨some p,some .unsupported,out,h,pc⟩

theorem observed (h op) : execute m h op = perform m h op := by
  cases op with
  | load p w i n ty k =>
    simp only [execute,perform,Buffers.copy,Buffers.bounds]
    cases readable h w i n <;> rfl
  | _ => rfl

def effect (q : Config m) (i : Nat) := execute m q.1 (m.next q.2 i)

-- This transfer is per instruction, independent of the number of
-- iterations or how an entry region was justified.
theorem covered (p : Cut.Proof m) {q} (yes : Cut.covered p q) (choice : Nat) :
    Reach.step m q.1 (Cut.covered p) (effect m q choice) := by
  rw [effect,observed]
  exact Cut.advance p q yes choice

-- Compare all reachable steps, including illegal final attempts. This
-- statement applies to all verdict routes, not just structural cuts.
def delivered : Vetting.Source where
  State := Config m
  initial := Flow.Entry m
  heap := Prod.fst
  step q site op r := ∃ e, (∃ i, effect m q i = .inr e) ∧
    e.site = site ∧ e.access = op ∧ e.after = r

theorem transfer : delivered m = memory m := by
  simp only [delivered,effect,observed,memory,fromStarts,Tried]

theorem safeReport {meaning} {r : Decision.Review meaning} {findings}
    (accepted : (Report.render r findings).verdict = .safe) :
    Vetting.Safe (delivered (Decision.model r)) := by
  obtain ⟨k,route⟩ := Option.isSome_iff_exists.mp ((Methods.allRoutes r findings).mp accepted).2
  rw [transfer]
  exact (Methods.independent route).1

def step (q : Stack.Point) (i : Nat) :=
  let op := (Helpers.inst q.2 (i != 0)).getD (.stop (.failed "unsupported edge"))
  execute machine q.1 op

theorem one (q i) : step q i = perform machine q.1 (machine.next q.2 i) := by
  obtain ⟨h,c⟩ := q
  change execute machine h ((Helpers.inst (show Program.State from c) (i != 0)).getD _) = _
  have eq := Helpers.steps (show Program.State from c) (i != 0)
  apply (observed machine h _).trans
  exact congrArg (fun op => perform machine h (Option.getD op (.stop (.failed "unsupported edge")))) eq

end Practical.Memory.Target
