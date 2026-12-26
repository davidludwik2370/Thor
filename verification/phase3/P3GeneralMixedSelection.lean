import P3GeneralMixedFacts
import P3GeneralTraceSource

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

variable {host req p lib table entry}

-- A program cannot install a hand-written schedule or splice in a
-- helper from a different package. Both sides are derived from the
-- headers of this request, with both branches parsed before selection.
theorem derived (hit : read host req = some p) :
    ∃ hs code branches,
      headers host req = some hs ∧ link hs.slices = some p.lib ∧
      parse p.lib hs.main.weight ⟨hs.lists,[],hs.fmt⟩ (Contracts.Rows.lines hs.main.body) = some code ∧
      (expand hs.main.weight code {}).toOption = some branches ∧
      ∃ pool, p.plans = assemble pool ∧ branches.length = pool.length ∧
        ∀ i : Nat, branches[i]?.bind plan = pool[i]? := by
  obtain ⟨hs,head,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨l,linked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨code,parsed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨branches,routed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨plans,results,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨hs,code,branches,head,linked,parsed,routed,plans,rfl,Origins.position results⟩

theorem sourceUnit (got : link table = some lib)
    (inside : entry ∈ lib.declarations) :
    ∃ ds env spec, ∃ i : Nat, ∃ pair : Core.Decl × Nat, Surface.files table = some ds ∧
      Surface.Ownership.link table ds = some env ∧
      (∀ f ∈ env, Contracts.verify env f.2 = .ok ()) ∧
      (ds.flatten.zipIdx)[i]? = some pair ∧
      env.lookup (toString pair.2) = some spec ∧
      entry.1 = spec.func.head.symbol ∧ entry.2.sig.head.key = pair.1.head.key ∧
      entry.2.summary = spec.contract ∧
      Replay.liftTree pair.1.body = some entry.2.term := by
  obtain ⟨ds,source,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨env,linked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨entries,mapped,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨pair,found,one⟩ := Option.bind_eq_some_iff.mp ((Origins.position mapped).2 i |>.trans pos)
  obtain ⟨u,received,one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨spec,name,one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨f,which,received⟩ := Option.bind_eq_some_iff.mp received
  rw [name] at which
  cases which
  obtain ⟨sig,shape,received⟩ := Option.bind_eq_some_iff.mp received
  obtain ⟨tree,lifted,received⟩ := Option.bind_eq_some_iff.mp received
  cases received
  cases one
  refine ⟨ds,env,spec,i,pair,source,linked,?_,found,name,rfl,(Replay.key shape).1,rfl,lifted⟩
  intro f mem
  have valid : env.all (Surface.Ownership.verifies env ·.2) := by simpa [guard,failure] using ok
  have yes := List.all_eq_true.mp valid f mem
  unfold Surface.Ownership.verifies at yes
  cases verdict : Contracts.verify env f.2 with
  | ok u => cases u; rfl
  | error _ => rw [verdict] at yes; contradiction

end Production.Standard.General.History.SourcePlace.Calls.Mixed
