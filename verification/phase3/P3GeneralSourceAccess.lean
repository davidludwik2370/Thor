import P3GeneralSourceLookup
import P3GeneralSourceAssembly
import P3GeneralPlaceUse

namespace Production.Standard.General.Source.Raw
open PartC Control Sequence.Fold History.SourcePlace.Inline
set_option autoImplicit false

-- A location is an input from the surrounding activation, never the
-- answer to a lookup. Select the declaration before consulting that
-- activation. The declaration's substitution can differ from the use's.
structure Access where
  occurrence : Occurrence
  cell : NameRules.Cell

def access (s : Universe) (sel : Selection) (cells : List NameRules.Cell)
    (file : String) (indices : List Nat) (instances : List Callee) : Option Access := do
  let x ← use s.files sel file indices
  let d ← resolve s sel.global x
  let slot ← cells.find? fun c => c.key.1 == d.site
  let mode ← FileRules.atSite (s.files.map Prod.fst) x.atUse
  return ⟨⟨x.atUse,mode,.inheritOdin .lookup,instances,[]⟩,slot⟩

def Access.output (a : Access) : Wiring.Pack :=
  [(a.cell.type,.place a.cell.addressable a.cell.writable)]

def Access.form (a : Access) : Wiring.Form := .atUse a.occurrence [] a.output []

def Access.cells (a : Access) (o : Occurrence) : Option NameRules.Cell :=
  if o = a.occurrence then some a.cell else none

variable {α : Type} {s : Universe} {sel : Selection} {cells : List NameRules.Cell}
  {file : String} {indices : List Nat} {instances : List Callee} {a : Access}
  {slots : Resolved.Env (PlaceUse.Data α)} {loc : Location}

theorem declaration (ok : access s sel cells file indices instances = some a) :
    ∃ d, identify s sel file indices = some d ∧
      cells.find? (fun c => c.key.1 == d.site) = some a.cell ∧
      a.cell.key.1 = d.site ∧ a.occurrence.instances = instances := by
  simp only [access,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨x,pos,d,name,c,first,_,_,rfl⟩ := ok
  have chosen := List.find?_some first
  exact ⟨d,Option.bind_eq_some_iff.mpr ⟨x,pos,name⟩,first,
    beq_iff_eq.mp chosen,rfl⟩

-- Direct stored names only. Alias and callback classification is a
-- separate static judgment. The type and rights come from the binder
-- and must hold for the actual selected generation.
theorem location (cmd : Argv.Command)
    (ok : access s sel cells file indices instances = some a)
    (live : PlaceUse.current slots a.cell = some loc) :
    let rule := PlaceUse.binding a.cells slots
    Equations.meaning cmd rule a.form = some (values [.inl loc]) ∧
    ∃ tree, Equations.Specified (s.files.map Prod.fst) cmd rule
      (Equations.derive rule a.form) a.form tree ∧ evaluate tree = values [.inl loc] := by
  have info : FileRules.atSite (s.files.map Prod.fst) a.occurrence.atSource =
      some a.occurrence.source ∧ a.occurrence.rule = .inheritOdin .lookup ∧
      a.occurrence.position = [] := by
    simp only [access,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,_,_,_,mode,rfl⟩ := ok
    exact ⟨mode,rfl,rfl⟩
  let rule := PlaceUse.binding a.cells slots
  have same : rule (.inherited .lookup) a.occurrence [] a.output [] =
      some (values [.inl loc]) := by
    simp [rule,PlaceUse.binding,Equations.storage,PlaceUse.localCell,Access.cells,
      Access.output,Option.filter,live,(PlaceUse.selected live).1,guard]
  have fixed : Mixed.route cmd a.occurrence = some (.inherited .lookup) := by
    simp [Mixed.route,info.2.1]
  have placed : Mixed.positioned a.form := by
    simp [Mixed.positioned,Mixed.branches,Mixed.position,Access.form,info.2.2]
  have all : Equations.Covered (s.files.map Prod.fst) cmd rule a.form := by
    refine .node [] info.1 (by simp [admissible,info.2.1]) fixed ?_ (by simp)
    intro args len
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [List.map_nil,same]
    rfl
  have value : Equations.meaning cmd rule a.form = some (values [.inl loc]) := by
    rw [Equations.meaning,ite_eq_left placed,Access.form,Equations.component]
    simp [fixed,same]
  obtain ⟨tree,law⟩ := Equations.assemble placed all
  exact ⟨value,tree,law,Option.some.inj ((Equations.prescribed law).symm.trans value)⟩

end Production.Standard.General.Source.Raw
