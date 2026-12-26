import P3GeneralPermissions

/- Contexts for resolved source operands. A type, a raw constant, an
   assignable place and a computed value are different even if they print
   alike. One result does not stand for an implicit tuple of results. -/
namespace Production.Standard.General
open PartC
set_option autoImplicit false

-- Pre-conversion values stay mathematical. The signedness and target
-- width in a conversion are the resolved type's, not the host's.
structure Numeric where
  identity : Ground
  format : Integer

inductive Demand where
  | infer
  | expect (target : Numeric)

def Demand.destination (defaultInt : Numeric) : Demand → Numeric
  | .infer => defaultInt
  | .expect t => t

-- A conversion retains the original value with its range proof.
structure Number (t : Numeric) where
  value : Int
  fits : t.format.Fits value

instance (k : Integer) (i : Int) : Decidable (k.Fits i) := by
  unfold Integer.Fits
  infer_instance

def convert (d : Demand) (defaultInt : Numeric) (i : Int) :
    Option (Number (d.destination defaultInt)) :=
  let t := d.destination defaultInt
  if h : t.format.Fits i then some ⟨i,h⟩ else none

theorem converted (d : Demand) (fallback : Numeric) (i : Int) :
    (convert d fallback i).map Number.value =
    (if (d.destination fallback).format.Fits i then some i else none) := by
  unfold convert
  dsimp
  split <;> simp_all

theorem explicit (t a b : Numeric) (i : Int) :
    convert (.expect t) a i = convert (.expect t) b i := rfl

def nativeInt : Numeric := ⟨.native "int",⟨true,63⟩⟩

theorem inferred (i : Int) :
    (convert .infer nativeInt i).isSome =
    (Calls.materialize (.integer i)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [integerLiteral]
  by_cases h : (Integer.mk true 63).Fits i <;> simp [convert,Demand.destination,nativeInt,h]

-- Permissions describe a *particular value*. They must not be baked
-- into nominal type equality. Every stored value carries an exact layout.
structure Stored (t : Representation Ground) where
  contents : Bits t
  authority : Authority

structure Located (t : Representation Ground) where
  home : Slot
  route : Route
  cell : Cell t
  authority : Authority

namespace Located
variable {t : Representation Ground}
def capture (x : Located t) := x.authority.restrict x.route x.cell

def accessible (x : Located t) := x.authority x.route = none

def fetch {S : Type} (x : Located t) (atUse : Site) (resume : Value → S) :=
  x.capture.read atUse resume

def put {S : Type} (x : Located t) (atUse : Site) (rhs : Stored t) (resume : S) :=
  x.capture.write atUse rhs.contents resume

-- The exact type is shared by the destination and the operand. A
-- projected copy keeps reference permissions but sheds the inline lock.
def copy (x : Located t) (v : Bits t) : Stored t :=
  ⟨v,(x.authority.below x.route).copy⟩

theorem noAliasToInline (x : Located t) (v : Bits t) {xs : Route}
    (plain : Projection.backing ∉ xs) :
    (x.copy v).authority xs = none := Authority.inline _ plain

theorem sharedBacking (x : Located t) (v : Bits t) (xs ys : Route) :
    (x.copy v).authority ((xs ++ [.backing]) ++ ys) =
    x.authority (x.route ++ ((xs ++ [.backing]) ++ ys)) :=
  Authority.shared _ xs ys

theorem legality (h : Heap) (x : Located t) :
    (Vetting.legal h (.read x.capture.region 0 t.width) ↔
      Vetting.legal h (.read x.cell.region 0 t.width)) ∧
    (Vetting.legal h (.write x.capture.region 0 t.width) ↔
      x.accessible ∧ Vetting.legal h (.write x.cell.region 0 t.width)) := by
  refine ⟨?_,Authority.usable _ _ _ _⟩
  rw [Cell.readableExactly,Cell.readableExactly]
  rfl

theorem traffic (m : Flow.Machine) (h : Heap) (x : Located t) (p : Site)
    (rhs : Stored t) (read : Value → m.Control) (written : m.Control) :
    (∃ e, Flow.perform m h (x.fetch p read) = .inr e ∧
      e.site = some p ∧ e.access = some (.read x.capture.region 0 t.width) ∧ e.after.1 = h) ∧
    (∃ e, Flow.perform m h (x.put p rhs written) = .inr e ∧
      e.site = some p ∧ e.access = some (.write x.capture.region 0 t.width)) :=
  x.capture.accesses m h p rhs.contents read written
end Located

inductive Operand where
  | type (ty : Ground)
  | constant (raw : Choice.Scalar)
  | value {t} (v : Stored t)
  | place {t} (x : Located t)

-- A permission check is static. A successful one does not assert
-- anything about the lifetime at the eventual write.
inductive Use where
  | asType
  | asValue
  | destination

def Operand.admits : Operand → Use → Prop
  | .type _, .asType => True
  | .constant _, .asValue | .value _, .asValue | .place _, .asValue => True
  | .place x, .destination => x.accessible
  | _,_ => False

theorem destination (op : Operand) :
    op.admits .destination ↔ ∃ t, ∃ x : Located t, op = .place x ∧ x.accessible := by
  constructor
  · intro ok
    cases op with
    | place x => exact ⟨_,x,rfl,ok⟩
    | _ => contradiction
  · rintro ⟨_,x,rfl,ok⟩
    exact ok

theorem readAfterCheck (op : Operand) (h : op.admits .destination) : op.admits .asValue := by
  obtain ⟨_,_,rfl,_⟩ := (destination op).mp h
  exact True.intro

end Production.Standard.General
