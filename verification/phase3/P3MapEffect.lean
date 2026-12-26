import P3MapProofs

/- Lifting a callback action onto the shared scheduler retains the heap
   transition, the exact site and the attempted access used by vet. -/
namespace Production.Standard.Calls.Mapping
open PartC
set_option autoImplicit false

variable {fs : Package} {h : Heap}

def lift (k : State → Mode) (e : Flow.Move (Calls.machine fs)) : Flow.Move (machine fs) :=
  ⟨e.site,e.access,e.out,e.after.1,k e.after.2⟩

theorem embedding (op : Flow.Instruction State) (k : State → Mode) :
    Flow.perform (machine fs) h (embed k op) =
      (Flow.perform (Calls.machine fs) h op).map id (lift k) := by
  cases op <;> rfl

-- No instruction can be lost between choosing a live worker and
-- performing its next effect. Work retirement requires a stop.
theorem continues {s : State} {refuse : Bool} {e : Flow.Move (Calls.machine fs)}
    (stepped : Flow.perform (Calls.machine fs) h (single fs s refuse) = .inr e)
    (after : State) (done : Team) (save : State → Team) :
    Flow.perform (machine fs) h (advanceLane fs s after refuse done save) =
      .inr (lift (fun t => .busy after (save t)) e) := by
  have same := embedding (fs := fs) (h := h) (single fs s refuse)
    (fun t => Mode.busy after (save t))
  rw [stepped] at same
  unfold advanceLane
  cases op : single fs s refuse with
  | stop result => rw [op] at stepped; contradiction
  | _ => rw [op] at same; exact same

-- Even a failed access keeps its site and obligation from the worker.
-- This does not identify tasks by OS thread ID. No legality hypothesis is needed for this result.
theorem attempted {s after : State} {refuse : Bool} {e : Flow.Move (Calls.machine fs)}
    (stepped : Flow.perform (Calls.machine fs) h (single fs s refuse) = .inr e)
    (done : Team) (save : State → Team) :
    ∃ m, Flow.perform (machine fs) h (advanceLane fs s after refuse done save) = .inr m ∧
      m.site = e.site ∧ m.access = e.access ∧ m.out = e.out ∧
      m.after.1 = e.after.1 ∧ (Flow.Allowed (d := machine fs) (h,.busy after done) m ↔
        Flow.Allowed (d := Calls.machine fs) (h,s) e) := by
  exact ⟨_,continues stepped after done save,rfl,rfl,rfl,rfl,Iff.rfl⟩

end Production.Standard.Calls.Mapping
