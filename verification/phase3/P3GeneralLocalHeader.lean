import P3GeneralPlaceTraffic
import P3GeneralRowBinding

namespace Production.Standard.General.History.SourcePlace
open PartC Calls
set_option autoImplicit false

abbrev SliceHeader := Resolved.Core.Transfer.Binding.header

-- A header and the elements it describes have different permissions
-- and separate lifetimes. Only the typed header itself is located here.
def acquireLocal (c : Check) (name : String) (vars : List (String × Value))
    (n : Nat) (cells : List (Slot × Cell SliceHeader)) (h : Heap) : Option (Held SliceHeader) := do
  let b ← c.locals.lookup name
  guard (b.ty == .slice && b.member.isNone)
  let key := (b.atName,vars)
  let cell ← cells.lookup (slot key false n)
  acquire h key false n cell (Authority.localSlice c b)

theorem localHeader {before after : Block} {x : Node} {fixed steps vars n cells h y}
    (bound : before.bind x .slice fixed steps = some after)
    (found : acquireLocal after.check x.text vars n cells h = some y) :
    let home := slot (x.site,vars) false n
    (route y).localSlot = home ∧
    cells.lookup home = some y.place.cell ∧
    (route y).current h ∧
    ((route y).allocation.mutable ↔ fixed = false) ∧
    (∀ suffix, y.place.authority (.backing :: suffix) =
      Authority.originSite after.check x.site) := by
  have visible := (Locals.visible bound).1
  unfold acquireLocal at found
  rw [visible] at found
  obtain ⟨_,e,found⟩ := Option.bind_eq_some_iff.mp found
  cases e
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨cell,present,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨key,_,current,owner⟩ := acquired found
  unfold acquire at found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  exact ⟨key,present,current,by
    simp [route,Located.capture,Authority.restrict,Authority.localSlice,
      Authority.slice,owner.1.2.1],fun _ => rfl⟩

-- Resolving a name of any other kind or a promoted projection cannot
-- silently pick another slot with a convenient matching width.
theorem notDirect {c : Check} {name vars n cells h b}
    (binding : c.locals.lookup name = some b)
    (different : b.ty ≠ .slice ∨ b.member.isSome) :
    acquireLocal c name vars n cells h = none := by
  unfold acquireLocal
  cases eq : b.member with
  | none =>
    simp [eq] at different
    simp [binding,different,guard,failure]
  | some field => simp [binding,eq,guard,failure]

end Production.Standard.General.History.SourcePlace
