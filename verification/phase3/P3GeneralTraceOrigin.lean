import P3GeneralHistory

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime
set_option autoImplicit false

variable {α : Type} (p : Project α)

-- A source path resides at a use, even when an equal instruction
-- at that site could execute through another alias on a later visit.
def paths : Resolve p.machine :=
  fun state e => if (accessed e.access).isNone then [] else match (show State α from state.2).current with
    | .located via _ => [via]
    | _ => []

theorem erasure (via : AccessPath) (op : Flow.Instruction (Term α)) fs n choice :
    p.machine.next ⟨.located via op,fs,n⟩ choice =
      p.machine.next ⟨.action op,fs,n⟩ choice := by
  cases op with
  | stop why => cases why <;> rfl
  | _ => rfl

theorem attempted (via : AccessPath) (op : Flow.Instruction (Term α)) h fs n e :
    Flow.Tried p.machine (config p h (.located via op) fs n) e ↔
      Flow.Tried p.machine (config p h (.action op) fs n) e := by
  unfold Flow.Tried config
  simp only [erasure]

theorem witness (via : AccessPath) (op : Flow.Instruction (Term α)) h fs n e :
    row (paths p) (config p h (.located via op) fs n) e =
      ⟨e.site,h,e.access,e.after.1,if (accessed e.access).isNone then [] else [via]⟩ := rfl

theorem required (op : Flow.Instruction (Term α)) (h fs n)
    (e : Flow.Move p.machine) {w} (touch : accessed e.access = some w) :
    ¬current (row (paths p) (config p h (.action op) fs n) e) :=
  noOmission touch (by simp [paths,row,config])

-- No non-memory step can silently supply an origin. Every actual
-- location selected by a marked transition is visible to the caller.
theorem sourceOf {q : Flow.Config p.machine} {e : Flow.Move p.machine}
    {a} (used : a ∈ (row (paths p) q e).routes) :
    ∃ op, (show State α from q.2).current = .located a op := by
  change a ∈ paths p q e at used
  unfold paths at used
  split at used
  · contradiction
  split at used
  · rename_i via op eq
    cases List.mem_singleton.mp used
    exact ⟨_,eq⟩
  · contradiction

end Production.Standard.General.History.SourcePlace.Calls
