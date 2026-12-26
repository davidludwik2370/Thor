import P3GeneralSourceChecks
import P3GeneralFoldFootprint

/- Reconstruct the explicit clauses once from each active member.
   Interface formation is distinct from checking the body or a use.
   No call may assume an unproved summary. -/
namespace Production.Standard.General.Source.Raw.Check.Written
open PartC (Site Callee)
open Sequence.Fold
set_option autoImplicit false

def selected (k : Site) (tags : Tags) : Option (Option Contracts.Annotation) := do
  let groups ← match tags.contract with
    | [] => some []
    | [atSign,form] => do
      guard (atSign.text == "@")
      let f ← Contracts.annotation form
      pure [Attribute.mk "contract" f.site (some f.terms)]
    | _ => none
  writtenClauses (attached k groups)

-- A nominal component expands through the same selected declaration
-- used to type a field. The interface relation descends structurally.
def layouts (s : Universe) (a : Catalog.Answers) : Layouts := fun k => do
  let (_,row) ← Types.rowOf (Types.definitions s a) (.declared k)
  return .aggregate "struct" (row.columns.map fun f => (f.name,f.type))

variable {s : Universe} {cmd : Argv.Command} {a : Catalog.Answers}
variable {ms : Members s cmd} {m : Member s cmd}

def declaredAt (m : Member s cmd) := selected m.key m.tags

-- Every specialization of a declaration uses exactly the same clause
-- sites. The signature, qualified paths and guard use that instance.
structure Formed (a : Catalog.Answers) (m : Member s cmd) (r : Body.Routine s cmd)
    (api : Contracts.Interface) (cs : Contracts.Annotation) (summary : Contracts.Summary) : Prop where
  instanceAt : r ∈ allRows [m]
  binder : r.proc.head.key.1 = m.key
  source : declaredAt m = some (some cs)
  ports : Incoming.Ports.Matches (layouts s a) r.proc.head api
  resolved : Contracts.resolve api cs = some summary

theorem sameSource {r t i j xs ys p q}
    (first : Formed a m r i xs p) (second : Formed a m t j ys q) :
    r.proc.head.key.1 = t.proc.head.key.1 ∧ xs = ys :=
  ⟨first.binder.trans second.binder.symm,
    Option.some.inj (Option.some.inj (first.source.symm.trans second.source))⟩

theorem original (checked : entries s a cmd = some ms) (mem : m ∈ ms) {cs}
    (hit : declaredAt m = some cs) :
    ∃ d tags, declared s a m.key = some d ∧ annotations d = some tags ∧ selected m.key tags = some cs := by
  obtain ⟨_,_,d,found,tags,_⟩ := exactKey ((complete checked).2.2 m mem).1
  exact ⟨d,m.tags,found,tags,hit⟩

theorem guardAt {r i xs p name} (made : Formed a m r i xs p) (guarded : i.flag = some name) :
    ∃ binder, r.proc.head.outputs = [⟨.native "bool",some (name,binder)⟩] ∧ name ≠ "_" :=
  Incoming.Ports.guarded made.ports guarded

end Production.Standard.General.Source.Raw.Check.Written
