import P3GeneralMixedJoined
import P3GeneralMixedCommands

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Select by dynamic position, then recover the declaration from the
-- same source as the caller. An empty contract is still linked to the
-- actual body. A missing or repeated name cannot supply another body.
def FromFile (host : Platform) (req : Production.Origins.Prepared) (v : Replay.Sample) :=
  ∃ hs ds env spec, ∃ i : Nat, ∃ pair : Core.Decl × Nat,
    headers host req = some hs ∧ Surface.files hs.slices = some ds ∧
    Surface.Ownership.link hs.slices ds = some env ∧
    (∀ f ∈ env, Contracts.verify env f.2 = .ok ()) ∧
    (ds.flatten.zipIdx)[i]? = some pair ∧
    env.lookup (toString pair.2) = some spec ∧
    v.site.declaration = pair.1.head.key ∧ v.unit.summary = spec.contract ∧
    Replay.liftTree pair.1.body = some v.unit.term

theorem sourceContract {host req n log} (hit : collect host req n = some log)
    {vs v} (inside : vs ∈ log.visits) (item : v ∈ vs) :
    FromFile host req v ∧ Replay.Accounting.Claim v := by
  obtain ⟨_,p,source,_,_,count,each⟩ := integrated hit
  obtain ⟨i,visits⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨j,atVisit⟩ := List.mem_iff_getElem?.mp item
  have chosen := List.getElem?_eq_getElem (l := p.plans)
    (count.symm ▸ (List.getElem?_eq_some_iff.mp visits).choose : i < p.plans.length)
  obtain ⟨r,vs',_,same,_,len,all⟩ := each i _ chosen
  rw [visits] at same
  cases same
  have bound := (List.getElem?_eq_some_iff.mp atVisit).choose
  rw [← len] at bound
  obtain ⟨⟨⟨⟨name,decl⟩,key,_⟩,_⟩,claim⟩ :=
    (all j).2 _ v (List.getElem?_eq_getElem bound) atVisit
  obtain ⟨hs,_,_,head,linked,_⟩ := derived source
  obtain ⟨ds,env,spec,k,pair,files,envOf,ok,position,lookup,_,target,contract,body⟩ :=
    sourceUnit linked decl
  exact ⟨⟨hs,ds,env,spec,k,pair,head,files,envOf,ok,position,lookup,key.symm.trans target,
    contract,body⟩,claim⟩

theorem combined {env host request input n log}
    (entry : Production.Scope.Entry env host request input)
    (hit : collect host (Reviewed.canonical input) n = some log)
    (api : Public) (required : Context → PartC.Observation → Prop) (rest : Flow.Source) :
    ∃ b, language env (Extension.applyTo (reader api required) rest) host request =
        some (input.settings host,.valid b) ∧
      Vetting.Safe b.memory ∧
      (∀ r ∈ log.observations, b.may (Flow.initial [] [])
        (.finite r.trace.answer.output r.trace.answer.result r.trace.answer.shared)) ∧
      ∀ vs ∈ log.visits, ∀ v ∈ vs,
        FromFile host (Reviewed.canonical input) v ∧ Replay.Accounting.Claim v := by
  obtain ⟨b,exactly,safe,all⟩ := duties entry (integrated hit).1 api required rest
  exact ⟨b,exactly,safe,all,fun _ seen _ chosen => sourceContract hit seen chosen⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
