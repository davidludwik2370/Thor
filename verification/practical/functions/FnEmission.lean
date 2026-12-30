import FnPolicy
import ThorChecks

namespace Practical.CheckedFn.Emission
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program
set_option autoImplicit false

-- An internal projection carries its origin, not the policy of a
-- generated helper file. A checking-only operand is never executable.
structure AtSite where
  atSource : Site
  file : ThorChecks.Override := {}
  proc : ThorChecks.Override := {}
  stmt : ThorChecks.Override := {}

def effective (mode : Profile.Mode) (types : Bool) (atUse : AtSite) :=
  ThorChecks.effective ⟨mode.assertions,mode.checked,types⟩ atUse.file atUse.proc atUse.stmt

def emit (m : Profile.Mode) (types : Bool) (a : AtSite)
    (kind : ThorChecks.Site) (code : Cmd) : Cmd :=
  if ThorChecks.runs (effective m types a) kind then code else .skip

theorem inherited (m types a) :
    effective m types a =
      ⟨m.assertions,m.checked && a.stmt.bounds.getD
        (a.proc.bounds.getD (a.file.bounds.getD m.checked)),
        types && a.stmt.types.getD (a.proc.types.getD (a.file.types.getD types))⟩ :=
  ThorChecks.inherited ..

theorem projection (m types a c) :
    emit m types a .typeOnly c = .skip ∧
    emit m types a .required c = c ∧
    emit m types a .assertion c = (if m.assertions then c else .skip) := ⟨rfl,rfl,rfl⟩

-- Locally suppressed bounds require an independent static justification
-- for *all* possible operands. A single successful observation is not
-- sufficient. A global opt-out never yields the checked guarantee.
abbrev Operand := Sequence × Int
def valid (m : Profile.Mode) (a : AtSite) (x : Operand) :=
  ∃ view, Profile.select m a.atSource x.1 x.2 = some (.selected view)
def covers (m : Profile.Mode) (a : AtSite) (possible : Operand → Prop) :=
  m.checked ∧ ((effective m true a).bounds ∨ ∀ x, possible x → valid m a x)

def staticCheck (m : Profile.Mode) (a : AtSite) (xs : List Operand) :=
  m.checked && ((effective m true a).bounds || xs.all (fun x =>
    match Profile.select m a.atSource x.1 x.2 with
    | some (.selected _) => true
    | _ => false))

variable {m : Profile.Mode} {a : AtSite} {possible : Operand → Prop} {xs : List Operand}
    {x : Operand} {d : Dialect.Source}

theorem finite (enough : ∀ i, possible i → i ∈ xs) (yes : staticCheck m a xs) :
    covers m a possible := by
  obtain ⟨checked,other⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨checked,?_⟩
  rcases Bool.or_eq_true_iff.mp other with on|proof
  · exact .inl on
  right
  intro i hit
  have good := List.all_eq_true.mp proof i (enough i hit)
  cases eq : Profile.select m a.atSource i.1 i.2 with
  | none => rw [eq] at good; contradiction
  | some choice =>
    rw [eq] at good
    cases choice <;> first | contradiction | exact ⟨_,eq⟩

theorem protectedAccess (ok : covers m a possible) (seen : possible x)
    (file : m.dialect a.atSource = some d) (fits : x.1.Fits)
    (bad : x.2 < (if d.nativeBounds m.compatible then 0 else -(x.1.count : Int)) ∨
      (x.1.count : Int) ≤ x.2) (tmp) :
    (effective m true a).bounds ∧
      Profile.select m a.atSource x.1 x.2 = some (.trapped a.atSource) ∧
      Guards.indexed m a.atSource tmp x.1 x.2 = some .trap := by
  have stop := Profile.protectedRead file fits ok.1 bad
  refine ⟨?_,stop,Guards.bounds file fits ok.1 bad tmp⟩
  rcases ok.2 with runtime|static
  · exact runtime
  obtain ⟨_,hit⟩ := static x seen
  rw [stop] at hit
  cases hit

theorem certified (ok : covers m a possible) (seen : possible x)
    (off : (effective m true a).bounds = false) (file : m.dialect a.atSource = some d) :
    ∃ view, Profile.select m a.atSource x.1 x.2 = some (.selected view) ∧
      x.1.backing.project ((Calls.position x.1.count x.2).toNat*x.1.stride)
        x.1.stride x.1.backing.mutable = some view.backing := by
  obtain ⟨view,chosen⟩ := (ok.2.resolve_left (by simp [off])) x seen
  exact ⟨view,chosen,(Profile.exactWindow file chosen).2.1⟩

end Practical.CheckedFn.Emission
