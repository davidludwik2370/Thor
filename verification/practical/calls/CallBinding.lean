import CallGraph
import P3GeneralSourceSpecialize
import P3GeneralQueryProofs
import P3CallbackProofs

namespace Practical.Calls.Binding
open PartC Production.Standard Production.Standard.General Application Linking
open Source.Raw
set_option autoImplicit false

-- Recover the full key, including the specialized callback bindings.
-- Equality of the declaration occurrence alone is insufficient.
theorem substitution {s a u t g ps c} (ok : Types.execution s a u t g ps = some c) :
    ∃ slots x v, g.route u t ps = some slots ∧ g.instantiate slots = some x ∧
      c.selection = some v ∧ v.substitution = some c.head.key.2 ∧
      c.head.key.1 = x.declaration ∧ v.erased = x.erased ∧
      v.values = x.values.map Prod.snd ∧ v.types = x.choices.map fun p => (p.1.site,p.2) := by
  simp only [Types.execution,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,slots,placed,x,chosen,⟨d,passed⟩,done,lastCall⟩ := ok
  cases lastCall
  simp only [Types.applied,bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,⟨sig,_⟩,_,⟨args,fixed,reads,bundle,_⟩,_,⟨h,fs,ins,res⟩,_,done⟩ := done
  simp only [Option.bind_eq_some_iff] at done
  obtain ⟨sub,found,_,_,_,_,last⟩ := done
  cases last
  exact ⟨_,_,_,placed,chosen,rfl,found,rfl,rfl,rfl,rfl⟩

open Callable
theorem captured {facts : ParameterUse.Facts} {table ps a b c args t}
    (chosen : Conditions.select table ps = some a)
    (copy : Copies a b) (forward : Copies b c)
    (typeOf : Query c.declared args t) (prior tail) :
    ∃ p ∈ ps, Conditions.allowed p = some true ∧ c.target = some p.header.key ∧
      table p.header.key = some p.header ∧
      ParameterUse.Fits facts c.declared.signature p.header ∧
      (∀ other ∈ ps, Conditions.allowed other = some true → p.rank ≤ other.rank) ∧
      extend prior c.declared ((none,.resultOf prior.length args)::tail) =
        Application.complete (prior ++ [.procedure c.declared] ++ [.plain t]) tail := by
  obtain ⟨p,inPs,valid,hit,selected,best⟩ := Conditions.justified chosen
  have same : c.target = some p.header.key := by rw [forward.2,copy.2,selected]
  obtain ⟨h,known,_,fits⟩ := preserves (preserves (initial (facts := facts) chosen) copy) forward _ same
  cases known.symm.trans hit
  exact ⟨_,inPs,valid,same,hit,fits,best,dependent typeOf prior tail⟩

-- The query inside a composite default uses the same supplied procedure
-- as the single-level default. Earlier bindings cannot change its slot.
theorem nested {decl : Head Ground} {args t} (typed : Query decl args t)
    (prior : List Application.Binding) (n : Nat) :
    infer (prior ++ [.procedure decl]) (.sliceOf (.arrayOf n (.resultOf prior.length args))) =
      some (.slice (.fixed n t)) := by
  simp [infer,(probeIff _ _ _).mpr typed]

-- An omitted inline argument has a provider. An explicit nil cannot
-- be turned into omission and a later rebind cannot reroute the copy.
theorem omitted {direct h derive} {v : Cell}
    (made : callback none direct h derive = some v) {copy : Cell} (typed : Copies v copy) :
    direct ∧ h.allowed ∧ ∃ src, derive h.declaration = some src ∧
      Targets.Eval [] (.bind (.literal src.target) (.bind .unknown (.slot 1))) copy.target := by
  obtain ⟨d,a,s⟩ := omission made
  refine ⟨d,a,v,s,?_⟩
  rw [typed.2]
  exact .save .value (.save (v := none) .any (.read rfl))

theorem placed {α : Type} {p : Control.Project α} {head : Head Ground}
    {args : List (List Nat × Control.Term α)} {h n xs parts k j extra vs ys r t l locals}
    {resume : List α → Control.Term α}
    (first : Control.Arguments p (args.map Prod.snd) h n xs parts k j)
    (ordered : reorder (args.map Prod.fst) parts head.inputs.length extra = some vs)
    (entered : head.enter vs j = some locals)
    (call : Control.Runs p (resume vs) k j ys r t l) :
    Control.Runs p (applyTo args head.inputs.length extra resume) h n (xs ++ ys) r t l ∧
    locals.map Input.formal = head.inputs ∧ locals.map Input.value = vs ∧
    ∀ row ∈ locals, row.storage = slot (row.formal.binder,head.key.2) false j :=
  ⟨writtenOrder first ordered call,passed entered⟩

open Production.Standard.Calls
theorem nilGuard {u : Graph.Use} {B : Type} {c : Graph.Catalog B}
    (ok : Graph.checked c u) (used : u.active)
    (hit : Targets.Eval u.env u.expr none)
    (fs : Package) (s : State) (p a todo pending outer) (args rest : List Datum)
    (count : (Arrow.inputs a).length = args.length)
    (ready : s.frame.stack = args.reverse ++ .pointer none::rest) :
    advance s (.indirect p a u.guarded) todo pending outer fs =
      some (.stop (.trapped p "Cannot call a nil fn callback")) := by
  unfold Graph.checked at ok
  rw [used] at ok
  rw [Targets.nil ok hit]
  exact Callback.checkedNil fs s p a todo pending outer args rest count ready

end Practical.Calls.Binding
