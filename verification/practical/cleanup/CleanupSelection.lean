import CleanupMachine

namespace Practical.Cleanup.Program
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Lifetime Order Publication

-- Reconstruct the positional result from the chosen snapshot. Neither
-- an earlier occurrence nor a matching status in another slot suffices.
theorem component {s : Store} {ops : List Operand} {vs : List Result}
    (matched : ops.mapM (operand s.slots s.flags) = some vs)
    {i : Nat} {op : Operand} (atSlot : ops[i]? = some op) :
    ∃ v, vs[i]? = some v ∧ operand s.slots s.flags op = some v := by
  induction ops generalizing vs i with
  | nil => simp at atSlot
  | cons a rest ih =>
    rw [List.mapM_cons] at matched
    obtain ⟨x,found,more⟩ := Option.bind_eq_some_iff.mp matched
    obtain ⟨ys,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    change some (x::ys) = some vs at eq
    cases eq
    cases i with
    | zero => cases Option.some.inj atSlot; exact ⟨x,rfl,found⟩
    | succ i => exact ih tail (by simpa using atSlot)

theorem status {s : Store} {ops : List Operand} {vs : List Result}
    (matched : ops.mapM (operand s.slots s.flags) = some vs)
    {i key : Nat} (atSlot : ops[i]? = some (.status key)) :
    ∃ b : Bool, s.flags.lookup key = some b ∧ vs[i]? = some (.scalar b.toNat) := by
  obtain ⟨v,whereV,source⟩ := component (s := s) matched atSlot
  obtain ⟨b,flag,rfl⟩ := Option.map_eq_some_iff.mp source
  exact ⟨b,flag,whereV⟩

theorem dispatch {s : Store} {i b} (hit : s.flags.lookup i = some b)
    (want yes no rest pending outer names pick) :
    edge ⟨.run (.flag i want yes no::rest) pending outer,s,names⟩ pick =
    .advance (.run ((if b = want then yes else no)::rest) pending outer) := by
  simp [edge,Order.next,hit]

theorem noRedirect (s : Store) (ops mode rest pending outer names pick) :
    edge ⟨.run (.register (.output ops mode)::rest) pending outer,s,names⟩ pick =
      .invalid := rfl

end Practical.Cleanup.Program
