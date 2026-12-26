import P3GeneralRowResize

namespace Production.Standard.General.History.Origins.Storage.Growth
open PartC (Site)
open Contracts.Rows.Caller Resolved.Core.Transfer.Lists
set_option autoImplicit false

-- An initial list has no stored block or pointer to preserve. The row
-- machine labels the new bytes with the concrete table type. Check the
-- entire claim including this label instead of equating it to "buffer".
def create (r : Row) (dst : Site) (xs : List Window) : Option Window := do
  guard (xs.isEmpty && available r.before)
  let fresh := claim r.before dst.2.1 0 (emptyValue (capacity 0) true)
  guard (r.after = fresh.2)
  return fresh.1

theorem created {r dst xs fresh} (ok : create r dst xs = some fresh) :
    xs = [] ∧ r.after = (claim r.before dst.2.1 0 (emptyValue (capacity 0) true)).2 ∧
    fresh.base.generation = r.before.next ∧
    Loaded r.after (some fresh) (emptyValue (capacity 0) true) [] ∧
    Authority.CanEnd r.after fresh ∧ ¬PartC.live r.before.shared fresh.base := by
  obtain ⟨_,args,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,change,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have premises : xs = [] ∧ available r.before := by simpa [guard,failure] using args
  have eq : r.after = (claim r.before dst.2.1 0 (emptyValue (capacity 0) true)).2 := by
    simp [guard,failure] at change
    exact change
  refine ⟨premises.1,eq,rfl,?_⟩
  rw [eq]
  have given := grant premises.2 dst.2.1
  have acquired := Space.newOwner (old := none) (img := emptyValue (capacity 0) true) given
  refine ⟨⟨⟨acquired.1.1,acquired.2⟩,?_,by simp [Separate],by simp,by simp⟩,
    acquired.1,(claimFresh given.1 _ 0 _).2⟩
  unfold Shape
  decide +kernel

def instruction (p dst : Site) (old : Nat) (code : List Op) :=
  code.contains (.grow p dst old (capacity old))

def audit (code : List Op) (prior : Origins.Names) (r : Row) (names : Origins.Names) :
    Option Unit := do
  match r.op with
  | some (.relocate old) =>
    let p ← r.site
    let [a] := r.routes | none
    let dst := a.localSlot.declared.1
    let xs := prefixOf prior dst
    guard (a = direct dst old [] ∧ xs ≠ [])
    guard (instruction p dst xs.length code)
    let fresh ← changed r dst old xs
    guard (issued r = some fresh)
  | none =>
    let [(dst,w)] := names | return ()
    let p ← r.site
    if code.any (fun op => match op with
      | .grow q key .. => decide (q = p ∧ key = dst)
      | _ => false) then
      guard (instruction p dst 0 code)
      let fresh ← create r dst (prefixOf prior dst)
      guard (w = fresh)
  | _ => return ()

end Production.Standard.General.History.Origins.Storage.Growth
