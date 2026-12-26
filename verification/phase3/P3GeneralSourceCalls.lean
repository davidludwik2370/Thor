import P3GeneralSourceAssembly

/- Resolve and specialize before binding runtime arguments. A procedure
   has one typed form. Only its environment may change between calls. -/
namespace Production.Standard.General.Source.Equations
open PartC Control
set_option autoImplicit false

variable {α : Type} {files : List Frontend.Unit} {cmd : Argv.Command}

structure Procedure (α : Type) (files : List Frontend.Unit) (cmd : Argv.Command) where
  head : Linking.Head Ground
  form : Wiring.Form
  placed : Mixed.positioned form
  output : Wiring.output form = head.signature.results.map (fun t => (t,.value))
  rules : Site → List (Linking.Input α Ground) → Nat → Rule α
  covers : ∀ site args serial xs, head.enter args serial = some xs →
    Covered files cmd (rules site xs serial) form

namespace Procedure
variable (d : Procedure α files cmd)

-- Linking.Definition.eval has an unrestricted domain. Its only user,
-- activate, constructs exactly the locals produced by Head.enter.
def link : Linking.Definition α Ground :=
  ⟨d.head,fun site xs n =>
    (meaning cmd (d.rules site xs n) d.form).getD (Resolved.malformed "unbound activation")⟩

theorem called {args n xs} (site) (hit : d.head.enter args n = some xs) :
    meaning cmd (d.rules site xs n) d.form = some (d.link.activate site args n) := by
  obtain ⟨term,eq,_⟩ := determined d.placed (d.covers site args n xs hit)
  simp [link,Linking.Definition.activate,hit,eq]

theorem byLocalRules {args n xs} (site) (hit : d.head.enter args n = some xs) :
    ∃ tree, Specified files cmd (d.rules site xs n) (derive (d.rules site xs n) d.form)
      d.form tree ∧ evaluate tree = d.link.activate site args n := by
  obtain ⟨tree,ok⟩ := assemble d.placed (d.covers site args n xs hit)
  exact ⟨tree,ok,Option.some.inj ((prescribed ok).symm.trans (d.called site hit))⟩

theorem arity {args : List α} (site n) (bad : d.head.inputs.length ≠ args.length) :
    d.link.activate site args n = Resolved.malformed "unmatched argument count" := by
  simp [Linking.Definition.activate,link,Linking.Head.enter,bad,Resolved.malformed]

end Procedure

abbrev Bodies (α : Type) (files : List Frontend.Unit) (cmd : Argv.Command) :=
  List (List (Procedure α files cmd))

def linked (ds : Bodies α files cmd) : Linking.Modules α Ground :=
  ds.map (List.map Procedure.link)

-- Count occurrences before converting to executable code. Duplicate
-- specializations stay ambiguous even when their two operations agree.
def matching (ds : Bodies α files cmd) (k : Callee) :=
  ds.flatten.filter fun d => decide (d.head.key = k)

variable {ds : Bodies α files cmd} {k : Callee}

theorem candidates :
    Linking.candidates (linked ds) k = (matching ds k).map Procedure.link := by
  rw [Linking.candidates,linked,← List.map_flatten,matching,List.filter_map]
  rfl

theorem selected {d : Procedure α files cmd} (key : matching ds k = [d])
    {args n xs} (site) (hit : d.head.enter args n = some xs) :
    (Linking.table (linked ds) k).map (fun b => b site args n) =
      meaning cmd (d.rules site xs n) d.form := by
  have pick : Linking.resolve (linked ds) k = some d.link := by
    rw [Linking.unique,candidates,key]; rfl
  rw [d.called site hit,Linking.table,pick]
  rfl

theorem noChoice (gap : ¬ ∃ d, matching ds k = [d]) :
    Linking.table (linked ds) k = none := by
  unfold Linking.table
  cases h : Linking.resolve (linked ds) k with
  | none => rfl
  | some d =>
    have single := Linking.unique.mp h
    rw [candidates] at single
    obtain ⟨x,eq,_⟩ := List.map_eq_singleton_iff.mp single
    exact (gap ⟨x,eq⟩).elim

end Production.Standard.General.Source.Equations
