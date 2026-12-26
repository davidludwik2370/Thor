import P3GeneralRowReserveHistory

namespace Production.Standard.General.History.Origins.Storage.Growth
open Contracts.Rows.Caller
set_option autoImplicit false

def paired : Scripts → List Storage.Path → Option Unit
  | [],[] => some ()
  | code::plans,b::rest => do
    check code [] b.receipt.events
    paired plans rest
  | _,_ => none

def replayFiles (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (scan depth steps : Nat) : Option (Source.Program × List Storage.Path) := do
  let (program,branches) ← Source.fromSource w p i scan depth steps
  paired program.plans branches
  return (program,branches)

theorem checked {js rs code branch} {n : Nat} (ok : paired js rs = some ())
    (member : js[n]? = some code) (record : rs[n]? = some branch) :
    check code [] branch.receipt.events = some () := by
  induction n generalizing js rs with
  | zero =>
    cases js <;> cases rs <;> simp_all [paired,Option.bind_eq_some_iff]
    obtain ⟨⟨⟩,found⟩ := ok.1
    exact found
  | succ n ih =>
    cases js <;> cases rs <;> try contradiction
    rw [paired] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ih ok member record

variable {w : ThorShipReads.World} {p : PartC.Platform} {i : Production.Origins.Prepared}
  {scan depth steps j n : Nat} {program : Source.Program} {reports : List Storage.Path}
  {code : List Op} {branch : Storage.Path} {r : Row} {names : Origins.Names} {tail : Log}

theorem sourceHistory (ok : replayFiles w p i scan depth steps = some (program,reports)) :
    Source.fromSource w p i scan depth steps = some (program,reports) ∧
    paired program.plans reports = some () := by
  obtain ⟨⟨prog,branches⟩,reached,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟩,done,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨reached,done⟩

theorem fromFiles {old} (ok : replayFiles w p i scan depth steps = some (program,reports))
    (member : program.plans[j]? = some code) (record : reports[j]? = some branch)
    (event : branch.receipt.events.drop n = (r,names)::tail)
    (op : r.op = some (.relocate old)) :
    ∃ prev dst site fresh v out, earlier code n [] branch.receipt.events = some prev ∧
      r.routes = [direct dst old []] ∧ r.site = some site ∧
      instruction site dst (prefixOf prev dst).length code ∧ issued r = some fresh ∧
      Resize r old fresh (prefixOf prev dst) v out := by
  have audited := checked (sourceHistory ok).2 member record
  obtain ⟨prev,past,hit⟩ := checkedAt audited event
  obtain ⟨dst,site,fresh,v,out,properties⟩ := relocation hit op
  exact ⟨prev,dst,site,fresh,v,out,past,properties⟩

end Production.Standard.General.History.Origins.Storage.Growth
