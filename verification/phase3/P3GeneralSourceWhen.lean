import P3GeneralSourceConstants
import P3GeneralSourceProgram

namespace Production.Standard.General.Source.Raw
open PartC (Callee Platform)
open Sequence.Fold
set_option autoImplicit false

-- Source order enumerates pending questions, never a default value for
-- a condition. Inner guards of a discarded static arm have no answer.
structure Question where
  unit : Frontend.Unit
  path : Catalog.Path
  condition : ThorFrontParse.Tree

def Question.key (q : Question) : Callee := (site q.unit q.condition,[])
def questions (s : Universe) : Option (List Question) := do
  let groups ← s.files.mapM fun (u,t) => do
    let xs ← items u [] t []
    (xs.filter fun x => (header x.item).kind == "When").mapM fun x => do
      return Question.mk u x.path (← child x.item "cond")
  return groups.flatten

namespace Question
abbrev Decisions := List (Callee × Bool)
def answers (ds : Decisions) : Catalog.Answers := fun k => ds.lookup k

def decideAt (s : Universe) (prior final : Catalog.Answers) (q : Question) : Option Bool := do
  guard (Catalog.active prior q.path == some true)
  (← closedScalar s prior final q.unit q.condition).flag?

def attempt (s : Universe) (ds : Decisions) (q : Question) : Decisions :=
  if (answers ds q.key).isSome then ds else
  match decideAt s (answers ds) (answers ds) q with
  | none => ds
  | some b => ds ++ [(q.key,b)]

-- One round per question suffices for any strict dependency chain.
-- Recheck each earlier lookup against the completed project scope.
def infer (s : Universe) (qs : List Question) : Decisions :=
  qs.foldl (fun ds _ => qs.foldl (attempt s) ds) []

def prior (ds : Decisions) (k : Callee) :=
  answers (ds.takeWhile (fun x => x.1 != k))

def settled (s : Universe) (ds : Decisions) (q : Question) : Bool :=
  match Catalog.active (answers ds) q.path with
  | none => false
  | some false => (answers ds q.key).isNone
  | some true => match answers ds q.key with
    | none => false
    | some b => decideAt s (prior ds q.key) (answers ds) q == some b

-- Static answers may be settled even if the final names conflict.
-- Share this boundary between successful resolution and rejection.
-- File selection precedes parsing. Within each selected page an import
-- must stand outside every static arm, even one we will discard. Use
-- the original syntax, before resolving the guard or expanding a star.
def conditionalImport (s : Universe) : Option PartC.Site :=
  s.files.findSome? fun (u,t) => do
    let entries ← items u [] t []
    let bad ← entries.find? fun x => !x.path.isEmpty && (header x.item).kind == "Import"
    let roles := (header bad.item).wire.roles
    return (Raw.path u,(roles.lookup "alias" <|> roles.lookup "path").getD bad.item.span)

def decisions (s : Universe) : Option Decisions := do
  guard (conditionalImport s).isNone
  let qs ← questions s
  guard (qs.map key).Nodup
  let ds := infer s qs
  guard ((ds.map Prod.fst).Nodup && qs.all (settled s ds))
  return ds

def solve (s : Universe) : Option Decisions := do
  let ds ← decisions s
  guard (ready s.project (answers ds))
  return ds

theorem verified {s ds qs q} (solved : solve s = some ds)
    (written : questions s = some qs) (mem : q ∈ qs) :
    ready s.project (answers ds) ∧
    ((Catalog.active (answers ds) q.path = some false ∧ answers ds q.key = none) ∨
      ∃ b, Catalog.active (answers ds) q.path = some true ∧ answers ds q.key = some b ∧
        decideAt s (prior ds q.key) (answers ds) q = some b) := by
  obtain ⟨ds',accepted,finish⟩ := Option.bind_eq_some_iff.mp solved
  simp [guard,Option.bind_eq_some_iff] at finish
  obtain ⟨ok,rfl⟩ := finish
  simp [decisions,written,guard,Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,⟨_,all⟩,rfl⟩ := accepted
  specialize all q mem
  refine ⟨ok,?_⟩
  unfold settled at all
  split at all
  · contradiction
  · rename_i off
    exact .inl ⟨off,Option.isNone_iff_eq_none.mp all⟩
  · rename_i on
    split at all
    · contradiction
    · rename_i b hit
      exact .inr ⟨b,on,hit,beq_iff_eq.mp all⟩
end Question

def chooseMain (i : Origins.Prepared) (s : Universe) := do
  let ds ← Question.solve s
  entry i s (Question.answers ds)

noncomputable def selectMain (w : ThorShipReads.World) (p : Platform) (i : Origins.Prepared) :=
  (collect w p i).bind (chooseMain i)

theorem sameMain (w : ThorShipReads.World) (p : Platform) {i j} (same : Requests.Same i j) :
    selectMain w p i = selectMain w p j := by
  rw [selectMain,selectMain,sameCollection w p same]
  apply congrArg
  funext s
  simp only [chooseMain,sameEntry same]

end Production.Standard.General.Source.Raw
