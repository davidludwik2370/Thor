import P3GeneralSurface
import P3GeneralPolicy

namespace Production.Standard.General.Reference.Surface
open PartC Attributes
set_option autoImplicit false

-- The actual source and file selection fix the advisory map. In
-- particular two same-spelled declarations never share the lookup
-- simply because the same spelling appears in a diagnostic.
theorem checkedTargets {host input result}
    (ok : declarations host input = some result) :
    ∃ ps, sourcePolicies host input = some ps ∧ (ps.map Prod.fst).Nodup := by
  unfold declarations at ok
  obtain ⟨pages,hit,_⟩ := Option.bind_eq_some_iff.mp ok
  clear ok
  refine ⟨pages.flatMap Page.tags,by simp [sourcePolicies,hit],?_⟩
  unfold checkedPages at hit
  obtain ⟨units,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨selected,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  by_cases unique : ((selected.flatMap Page.tags).map Prod.fst).Nodup
  · obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    exact unique
  · simp only [guard,ite_eq_right unique] at hit
    contradiction

-- This is the rule for a resolved reference. Incomplete source reading
-- does not manufacture a reference, an error or a permission to ignore.
theorem compulsory {host input ps binding decl} (policy : sourcePolicies host input = some ps)
    (found : ps.lookup binding = some decl) (marked : decl.unused.isSome)
    (refs : List General.Policy.Reference) (use : General.Policy.Reference)
    (member : use ∈ refs) (same : use.binder = binding) (qualifies : General.Policy.qualifying use.kind) :
    let issue : Cause := ⟨"check","attr-unused",use.atUse,[binding]⟩
    (sourcePolicies host input).map (fun tags => General.Policy.mandatory tags refs) =
      some (General.Policy.mandatory ps refs) ∧
    issue ∈ General.Policy.mandatory ps refs ∧ quiet ps (.mandatory issue) = false := by
  refine ⟨by simp [policy], General.Policy.enforced member ?_⟩
  simp [General.Policy.forbidden,same,found,marked,qualifies,guard]

theorem enteredScope (s : Scope) (x : Calls.Node) :
    available s.nested x =
      (binder x && (s.headers.lookup x.text).isNone &&
        !s.here.catalogue.occupied x.text && (s.consts.lookup x.text).isNone) := by
  unfold available Scope.nested
  cases h : s.names.lookup x.text with
  | none => simp
  | some d =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have key : d.key ∈ s.names.map (fun (_,entry) => entry.key) :=
      List.mem_map.mpr ⟨(x.text,d),by rw [eq]; simp,rfl⟩
    simp [key]

-- The initializer and each nested declaration preserve the old scope.
-- A second declaration in this block must introduce a fresh name.
theorem noRepeat (s : Scope) (x : Calls.Node) (d : Local)
    (fresh : d.key ∉ s.outerKeys) :
    available {s with names := (x.text,d)::s.names} x = false := by
  simp [available,fresh]

end Production.Standard.General.Reference.Surface
