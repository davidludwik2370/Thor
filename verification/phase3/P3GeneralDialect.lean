import P3GeneralTyped
import P3Migration

/- Dialect selection is local to an occurrence. The migration marker
   changes sequence policy only. It does not turn a Thor file back into
   native syntax or change the dialect of any caller. -/
namespace Production.Standard.General.Dialect
open PartC
set_option autoImplicit false

inductive Source where
  | odin
  | migrated
  | thor
  deriving DecidableEq

def source (filename : String) (raw : ThorInput.Bytes) (afterName : Nat) : Source :=
  if filename.endsWith ".odin" then .odin
  else if Packages.marked raw afterName then .migrated else .thor

def Source.nativeBounds (mode : Source) (compatible : Bool) :=
  mode != .thor || compatible

theorem policy (name raw off compatible) :
    (source name raw off).nativeBounds compatible =
    (name.endsWith ".odin" || (ThorGrammarProject.usesMarker (raw.drop off) || compatible)) := by
  rw [← Packages.Migration.marker]
  cases h : name.endsWith ".odin" <;> cases g : Packages.marked raw off <;>
    simp [source,h,g,Source.nativeBounds]

theorem selectedPage {c e a} (found : Packages.page c e = some a) :
    ∃ original, Packages.readPage c e = some original ∧
      a.odinBounds = (e.name.endsWith ".odin" || original.odinBounds) ∧
      a.source = original.source := by
  obtain ⟨orig,read,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨orig,read,rfl,rfl⟩

inductive Subject where
  | sequence
  | bytes
  | enumerated
  | mapKey
  | pointer
  deriving DecidableEq

inductive Rule where
  | relative
  | native
  | inherited
  deriving DecidableEq

def rule (mode : Source) (compatible : Bool) : Subject → Rule
  | .sequence | .bytes => if mode.nativeBounds compatible then .native else .relative
  | .enumerated | .mapKey | .pointer => .inherited

theorem exceptions (mode compatible) :
    rule mode compatible .enumerated = .inherited ∧
    rule mode compatible .mapKey = .inherited ∧
    rule mode compatible .pointer = .inherited ∧
    rule mode compatible .bytes = rule mode compatible .sequence := ⟨rfl,rfl,rfl,rfl⟩

-- This judgment starts *after* static validation, evaluation of the
-- header and endpoint expressions, and selection of an ordinary
-- sequence or byte string. Out-of-range unchecked access gives no
-- prescribed value or trap. A malformed argument list is not that case.
inductive Selection where
  | selected (view : Sequence)
  | trapped (site : Site)
  | undefined

def select (mode : Source) (compatible checked : Bool) (site : Site)
    (a : Sequence) (form : Calls.Subscript) (keys : List Int) : Option Selection :=
  if keys.length = form.arity then
    match a.checked (mode.nativeBounds compatible) form keys with
    | some view => some (.selected view)
    | none => some (if checked then .trapped site else .undefined)
  else none

theorem precise {mode compatible checked site a form keys b} :
    select mode compatible checked site a form keys = some (.selected b) ↔
      keys.length = form.arity ∧ a.checked (mode.nativeBounds compatible) form keys = some b := by
  unfold select
  cases a.checked (mode.nativeBounds compatible) form keys <;> cases checked <;> simp

theorem valid (mode compatible checked site) {a : Sequence} (fits : a.Fits) (i : Int) :
    (∃ b, select mode compatible checked site a .item [i] = some (.selected b)) ↔
      (if mode.nativeBounds compatible then 0 else -(a.count : Int)) ≤ i ∧
        i < (a.count : Int) := by
  simp only [precise,List.length_cons,List.length_nil,Calls.Subscript.arity,true_and,
    ← Option.isSome_iff_exists,Sequence.element fits]

theorem invalid (mode compatible site) {a : Sequence} (fits : a.Fits) (i : Int)
    (bad : i < (if mode.nativeBounds compatible then 0 else -(a.count : Int)) ∨
      (a.count : Int) ≤ i) :
    select mode compatible true site a .item [i] = some (.trapped site) ∧
    select mode compatible false site a .item [i] = some .undefined := by
  have none : a.checked (mode.nativeBounds compatible) .item [i] = Option.none := by
    cases hit : a.checked (mode.nativeBounds compatible) .item [i] with
    | none => rfl
    | some value =>
      have ok := (Sequence.element fits (mode.nativeBounds compatible) i).mp
        (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
      omega
  simp [select,Calls.Subscript.arity,none]

theorem relative (mode compatible checked p) (a : Sequence) (form : Calls.Subscript)
    (keys : List Int) (positive : ∀ x ∈ keys, 0 ≤ x) :
    select mode compatible checked p a form keys = select .thor false checked p a form keys := by
  have notNeg : keys.any (· < 0) = false := by
    simp only [List.any_eq_false,decide_eq_true_eq,Int.not_lt]
    exact positive
  simp [select,Sequence.checked,notNeg]

-- A single policy bit specializes the shared checked primitive. It
-- never depends on call-site spelling or on the host/runtime phase.
theorem primitive (mode : Source) (compatible : Bool) (p : Site) (a : Window) (i : BitVec 64) :
    Resolved.Core.operations.prim p (.subscript (mode.nativeBounds compatible) .item)
      [.data (.view a),.data (.number i)] =
    match (intElements a).atIndex (mode.nativeBounds compatible) i.toInt with
    | some c => Control.values [.cell .int c.region]
    | none => Control.trap p "bounds" := Resolved.Core.item _ _ _ _

end Production.Standard.General.Dialect
