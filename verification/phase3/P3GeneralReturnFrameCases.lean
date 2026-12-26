import P3GeneralFunctions

namespace Production.Standard.General.Functions.ReturnTests
open PartC Safety
set_option autoImplicit false

def empty : Heap := ⟨⟨[],[],[],[],[],[]⟩,1⟩
def value := Pilot.encode 42
def saved := claim empty 7 3 value
def extra : Return := ⟨saved.2,[],[value]⟩

private theorem noRef {h p a} : ¬At h [value] p a := by
  intro reaches
  induction reaches with
  | @root i v j off r get edge =>
    cases i with
    | zero => cases Option.some.inj get; simp [value,Pilot.encode] at edge
    | succ i => simp at get
  | child _ _ _ ih => exact ih

-- A matching scalar and unchanged caller lookups alone were insufficient.
theorem unrelated :
    preserves empty extra.caller ∧ published empty extra.caller [] [value] [value] ∧
    Inventory empty [value] extra ∧ ¬ReturnFrame empty extra := by
  refine ⟨⟨by decide,rfl,?_⟩,⟨fun _ _ => False,fun _ _ h => h.elim,by simp,
    .cons ⟨rfl,rfl,.nil⟩ .nil⟩,?_,?_⟩
  · intro r old
    have diff : (⟨7,1,0⟩ : Ref) ≠ r := by
      intro eq
      subst r
      exact Nat.lt_irrefl 1 old
    have ne : (r == (⟨7,1,0⟩ : Ref)) = false := by simpa using Ne.symm diff
    simp [extra,saved,empty,claim,List.lookup,ne]
  · exact ⟨fun _ _ a => (noRef a).elim,fun _ _ a => (noRef a).elim,
      (fun _ x => by cases x),fun _ _ _ _ a => (noRef a).elim⟩
  · intro frame
    exact (by decide : (added empty.next extra.caller.shared.objects).length ≠ 0)
      frame.objects.length_eq

theorem scratch :
    let final := retire saved.2 saved.1.base
    ReturnFrame empty ⟨final,[],[value]⟩ ∧ empty.next < final.next := by
  exact ⟨⟨⟨by decide,rfl,fun _ _ => ⟨rfl,rfl⟩⟩,by simp [Fresh,retire,release,saved,empty,claim,sameAllocation],
    rfl,rfl,rfl,List.Perm.refl [],List.Perm.refl []⟩,by decide⟩

def sent : Return := ⟨saved.2,[⟨saved.1,saved.1⟩],[⟨"row",[],[(0,saved.1.base)]⟩]⟩

theorem transfer : ReturnFrame empty sent :=
  ⟨unrelated.1,(claimFresh (h := empty) (by simp [Fresh,empty]) 7 3 value).1,rfl,rfl,rfl,
   List.Perm.refl [saved.1.base],List.Perm.refl [saved.1.base]⟩

theorem damaged :
    let h := sent.caller
    ¬ReturnFrame empty {sent with caller := {h with shared := {h.shared with owners := []}}} ∧
    ¬ReturnFrame empty {sent with caller := {h with shared := {h.shared with pins := [(saved.1.base,1)]}}} ∧
    ¬ReturnFrame empty {sent with caller := {h with shared := {h.shared with loans := [(saved.1.base,1,true)]}}} ∧
    ¬ReturnFrame empty {sent with caller := {h with shared := {h.shared with callbacks := [(saved.1.base,"f",[])]}}} :=
  ⟨fun ok => Nat.zero_ne_one ok.tickets.length_eq,fun ok => List.cons_ne_nil _ _ ok.pins,
   fun ok => List.cons_ne_nil _ _ ok.loans,fun ok => List.cons_ne_nil _ _ ok.callbacks⟩

end Production.Standard.General.Functions.ReturnTests
