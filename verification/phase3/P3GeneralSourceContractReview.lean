import P3GeneralSourceReview
import P3GeneralContractProofs

namespace Production.Standard.General.Source.Raw.Check.Ownership
open PartC (Callee Site)
open Sequence.Fold Reference.Surface.Ownership
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command} {a : Catalog.Answers}
variable {ms : Members s cmd} {m : Member s cmd} {r : Body.Routine s cmd}

-- Summary inference may not modify the effect code or any written
-- promise, even if a surrounding unannotated caller needs inference.
theorem preserved {env} (hit : table a ms = some env)
    (member : m ∈ ms) (row : r ∈ allRows [m]) :
    ∃ k f g, definition a (namesOf ms) m r = some (k,f) ∧ (k,g) ∈ env ∧
      g.func = f.func ∧ (f.contract.isSome → g = f) := by
  have mem : (m,r) ∈ instances ms :=
    List.mem_flatMap.mpr ⟨m,member,List.mem_map.mpr ⟨r,row,rfl⟩⟩
  unfold table at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨initial,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨known,_,linked⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨k,f⟩,inside,made⟩ := mapped read mem
  obtain ⟨⟨key,g⟩,final,done⟩ := mapped linked inside
  unfold finish at done
  split at done
  · cases done
    exact ⟨k,f,f,made,final,rfl,fun _ => rfl⟩
  · rename_i no
    obtain ⟨extra,_,eq⟩ := Option.bind_eq_some_iff.mp done
    cases contract : extra.contract with
    | none => simp [contract] at eq
    | some summary =>
      simp [contract] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,_,_,made,final,rfl,fun has => False.elim (no (by simp [anchored,has]))⟩

theorem explicit {names k f terms} (source : Written.declaredAt m = some (some terms))
    (row : r ∈ allRows [m]) (made : definition a names m r = some (k,f)) :
    names.lookup r.key = some k ∧
    Actions.project (context names r.proc.head) r.actions = some f.func.code ∧
    ∃ i raw actual, Written.Formed a m r i terms raw ∧
      effective f.func.head raw = some actual ∧ f.contract = some actual := by
  unfold definition at made
  obtain ⟨_,key,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,name,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨_,_⟩,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,steps,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨(_|raw),found,made⟩ := Option.bind_eq_some_iff.mp made
  · simp [Written.resolveAt,source,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨actual,narrowed,made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  obtain ⟨i,cs,formed⟩ := Written.formed a row (by simpa [guard] using key) found
  have eq := Option.some.inj (Option.some.inj (source.symm.trans formed.source))
  subst cs
  exact ⟨name,steps,i,raw,actual,formed,narrowed,rfl⟩

-- The same ready result covers the declared body and all its callers,
-- including callers absent from the graph reachable from main.
theorem enforced {i : Origins.Prepared} {ds} {ms : Members s (Requests.project i.command)}
    (pass : review s i = .ready) (answer : Question.solve s = some ds)
    (read : entries s (Question.answers ds) (Requests.project i.command) = some ms)
    (need : required ms) :
    ∃ env, table (Question.answers ds) ms = some env ∧
      ∀ m ∈ ms, ∀ r ∈ allRows [m], ∃ k f g,
        definition (Question.answers ds) (namesOf ms) m r = some (k,f) ∧
        (k,g) ∈ env ∧ g.func = f.func ∧ (f.contract.isSome → g = f) ∧
        Contracts.verify env g = .ok () := by
  obtain ⟨ds',ms',ans,got,_,_,_,_,_,ok,_⟩ := reviewed pass
  cases Option.some.inj (ans.symm.trans answer)
  cases Option.some.inj (got.symm.trans read)
  obtain ⟨env,hit,checked⟩ := verified need ok
  refine ⟨env,hit,?_⟩
  intro m mem r row
  obtain ⟨k,f,g,made,inside,exactBody,kept⟩ := preserved hit mem row
  exact ⟨k,f,g,made,inside,exactBody,kept,checked _ inside⟩

end Production.Standard.General.Source.Raw.Check.Ownership
