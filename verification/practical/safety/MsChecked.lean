import MsDebt

namespace Practical.Memory.Checked
open PartC Production Production.Standard Production.Standard.General
open Flow History Safety Lifetime Practical.Cleanup Publication Practical.Calls Practical.CheckedFn
open Practical.Memory.Image Practical.Memory.Stack
set_option autoImplicit false

-- The set of inputs is fixed by the type, independently of analysis.
-- All the entry points must be in the checked region. This holds even
-- for a body that never examines some of its parameters.
structure Family (s : Stack.Source) (cert : Certificate) (k : Callee)
    (shape : Entry.Domain) : Prop where
  closed : Closed s cert
  admitted : ∀ i, Fresh i.heap → shape i.data → validate i.heap i.data →
    cert.region (entry k (Entry.input i))

variable {s : Stack.Source} {cert : Certificate} {k : Callee}
    {shape : Entry.Domain} {i : Entry.Instance}

theorem safety (ok : Family s cert k shape) (fresh : Fresh i.heap)
    (typed : shape i.data) (valid : validate i.heap i.data) :
    (∀ q, Visit s (entry k (Entry.input i)) q →
      Whole.safe i.heap q ∧ ∀ v, Member i.data v → usable q.1 v) ∧
    ∀ xs out, Returns s (entry k (Entry.input i)) xs out →
      Functions.ReturnFrame i.heap (deliver out) ∧ Debt.Settled [] xs out ∧
      (∀ v, Member i.data v → usable out.caller v) ∧
      ∀ r : Ref, i.heap.next ≤ r.generation →
        (r ∈ out.caller.shared.objects.map Prod.fst ∨ r ∈ out.caller.shared.owners.map Prod.fst) →
        ∃ p, At out.caller out.results p r := by
  have startOK := ok.admitted i fresh typed valid
  constructor
  · intro q visit
    have legal := Stack.safe ok.closed visit startOK
    exact ⟨legal,fun _ path => keep fresh legal.1 (Image.live valid path)⟩
  · intro xs out ran
    obtain ⟨frame,free,survivors⟩ := Debt.exit ok.closed ran startOK
    exact ⟨frame,free,fun _ path => keep fresh frame.old (Image.live valid path),survivors⟩

end Practical.Memory.Checked
