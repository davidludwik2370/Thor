import P3GeneralRowStep

namespace Production.Standard.General.History.Origins.Storage
open PartC (Site)
open Contracts.Rows.Caller
set_option autoImplicit false

-- The helper body may occur at several call sites. Match on both
-- actual declarations in the chosen program, including the source.
def subscript (code : List Op) (p : Site) (key : Slot) (dst : Site) : Option (Option Nat) := do
  let [i] := (code.filterMap fun
    | .move q src receiver i =>
      if p = q ∧ key = localAt src ∧ dst = receiver then some i else none
    | _ => none).eraseDups | none
  return i

def prefixOf (prior : Names) (dst : Site) : List Window :=
  prior.filterMap fun (k,w) => if k = dst then some w else none

def installed (r u : Row) (p dst : Site) (w next : Window)
    (xs : List Window) (i : Nat) : Option Unit := do
  let t ← w.owner
  let some (.write block off width) := u.op | none
  guard (i = xs.length ∧ next = Flow.successor w t ∧ u.site = some p)
  guard (off = i*16 ∧ width = 16 ∧ u.routes = [direct dst block [.item i]])
  guard (r.after = Flow.reissue r.before w.base t ∧ u.before = r.after)
  placed r u block w xs next

theorem installedAt {r u p dst w next xs i}
    (hit : installed r u p dst w next xs i = some ()) :
    ∃ t block, w.owner = some t ∧ i = xs.length ∧ next = Flow.successor w t ∧
      u.site = some p ∧ u.op = some (.write block (i*16) 16) ∧
      u.routes = [direct dst block [.item i]] ∧
      r.after = Flow.reissue r.before w.base t ∧ u.before = r.after ∧
      placed r u block w xs next = some () := by
  unfold installed at hit
  obtain ⟨t,ticket,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i block off width write
  obtain ⟨_,info,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,whereAt,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,change,hit⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard,failure] at info whereAt change
  exact ⟨t,block,ticket,info.1,info.2.1,info.2.2,by rw [write,whereAt.1,whereAt.2.1],
    whereAt.2.2,change.1,change.2,hit⟩

-- Every transfer has a receiver. Only the indexed form has a following
-- store. Return the new entry in that case; preserve the running
-- list on direct scalar assignments and ordinary operations.
def inspect (code : List Op) (prior : Names) (r : Row) (names : Names) (tail : Log) :
    Option Names := do
  let some (.transfer w) := r.op | return prior
  let [(dst,new)] := names | none
  let [a] := r.routes | none
  let p ← r.site
  let some i ← subscript code p a.localSlot dst | return prior
  let (u,_) :: _ := tail | none
  installed r u p dst w new (prefixOf prior dst) i
  return prior ++ [(dst,new)]

end Production.Standard.General.History.Origins.Storage
