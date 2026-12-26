import P3GeneralAgreement
import P3GraphTopology
import P3Host

namespace Production.Standard.General.Staging
open PartC Control
set_option autoImplicit false

inductive Mode where
  | required | normal | aggressive | override
  deriving DecidableEq
inductive Need where
  | optional | constant | explicitValue | statement
  deriving DecidableEq
inductive Plan where
  | omit | retain | reject | execute (demand : Host.Demand)
  deriving DecidableEq

-- These are facts about the selected source specialization, not
-- outcomes observed on the one input for which folding is proposed.
inductive Effect where
  | io | random | global | escapingWrite | uncheckedForeign | unknownTarget
  | allocation | barrier
  deriving DecidableEq

structure Graph where
  direct : Callee → Effect → Prop
  calls : Callee → Callee → Prop

inductive Has (g : Graph) : Callee → Effect → Prop where
  | localEffect {k e} : g.direct k e → Has g k e
  | inherits {k j e} : g.calls k j → Has g j e → Has g k e

structure Call where
  pureFn : Bool
  inputsKnown : Bool
  resolved : Bool
  native : Bool
  results : Nat
  materializable : Bool
  selfContained : Bool
  effects : List Effect
  deriving DecidableEq

def complete (g : Graph) (k : Callee) (c : Call) :=
  ∀ e, e ∈ c.effects ↔ Has g k e

def allowed (mode : Mode) (scratch : Bool) : Effect → Bool
  | .barrier => mode == .override
  | .allocation => scratch
  | _ => false

def schedule (mode : Mode) (debug active : Bool) (need : Need) (c : Call) : Plan :=
  if !active then .omit else
  let explicit := need == .explicitValue || need == .statement
  let opt := need == .optional
  let procMode := mode == .aggressive || mode == .override
  let policy := explicit || procMode || (c.pureFn && (!opt || (mode == .normal && !debug)))
  let scratch := explicit || c.pureFn
  let result := need == .statement || (c.results == 1 && c.materializable && (scratch || c.selfContained))
  if policy && c.inputsKnown && c.resolved && c.native && result && c.effects.all (allowed mode scratch)
  then .execute (if need == .statement then .statement else .value)
  else if opt then .retain else .reject

theorem transitive {mode debug active need c demand} {g : Graph} {k}
    (exactEffects : complete g k c)
    (exec : schedule mode debug active need c = .execute demand)
    {e} (effect : Has g k e) :
    allowed mode (need == .explicitValue || need == .statement || c.pureFn) e := by
  unfold schedule at exec
  split at exec
  · contradiction
  · dsimp only at exec
    split at exec
    · rename_i ok
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e ((exactEffects _).mpr effect)
    · split at exec <;> contradiction

-- A static false guard removes a branch. A guard of unknown truth
-- makes both continuations potential demands. This judgment is only
-- for host work and cannot erase evaluation of a runtime condition.
inductive Truth where
  | yes | no | maybe
  deriving DecidableEq
def branches (parent : Bool) (truth : Truth) :=
  (parent && truth != .no, parent && truth != .yes)

def arms : Bool → List Truth → List Bool × Bool
  | active, [] => ([],active)
  | active, t::ts =>
    let (here,rest) := branches active t
    let (choices,fall) := arms rest ts
    (here::choices,fall)

-- Native 'when' and #switch use this before checking the selected
-- declarations. Reject a nonconstant reached guard. Never demand an
-- unselected body's successful elaboration.
def select {α : Type} (fallback : α) : List (Truth × α) → Option α
  | [] => some fallback
  | (.no,_)::ts => select fallback ts
  | (.yes,here)::_ => some here
  | (.maybe,_)::_ => none

inductive HostResult where
  | failed | timeout | malformed | stopped (outcome : Stop)

def deliver (d : Host.Demand) : HostResult → Option (List Value)
  | .stopped outcome => Host.answer d outcome
  | _ => none

theorem single {status vs} (ok : deliver .value status = some vs) :
    ∃ v, vs = [v] ∧ status = .stopped (.returned [v]) := by
  cases status with
  | stopped s =>
    obtain ⟨v,ev,er⟩ := Host.one.mp ok
    exact ⟨v,ev,congrArg _ er⟩
  | _ => contradiction

-- A serialized result consists solely of typed payload and logical
-- reference edges. Instantiate every owned cell in the caller, even
-- after a cache hit. The source generation is never a host address.
structure Image where
  value : Value
  cells : Standard.Graph.Cells

structure Rebuild (v : Image) (h k : Heap) (m : Standard.Graph.Moved) (out : Value) : Prop where
  closed : Standard.Graph.Closed v.cells m
  fresh : Standard.Graph.Separate m h.next k.next
  unique : (Standard.Graph.keys v.cells).Nodup ∧ (m.map Prod.fst).Nodup
  known : ∀ pair ∈ v.value.references, Production.origin pair.2 ∈ Standard.Graph.keys v.cells
  root : out = Standard.Graph.rewriteValue m v.value
  entries : ∀ pair ∈ Standard.Graph.rewriteCells m v.cells,
    k.shared.objects.lookup pair.1 = some pair.2
  owned : ∀ entry ∈ m, ∃ ticket, k.shared.owners.lookup entry.2 = some ticket
  retained : ∀ r, r.generation < h.next →
    k.shared.objects.lookup r = h.shared.objects.lookup r ∧ k.shared.owners.lookup r = h.shared.owners.lookup r

theorem path {v h k m out} (ok : Rebuild v h k m out)
    {p} (edge : p ∈ v.value.references) (offsets) :
    Standard.Graph.path (Standard.Graph.rewriteCells m v.cells) (Standard.Graph.moved m p.2) offsets =
      (Standard.Graph.path v.cells p.2 offsets).map (Standard.Graph.moved m) :=
  Standard.Graph.topology ok.closed ok.fresh (ok.known _ edge) _

theorem independent {v h k m x h' k' m' y}
    (a : Rebuild v h k m x) (b : Rebuild v h' k' m' y) (next : k.next ≤ h'.next)
    {l r} (left : l ∈ m) (right : r ∈ m') :
    ¬sameAllocation l.2 r.2 := by
  have lt := (a.fresh.range _ left).2.1
  have ge := (b.fresh.range _ right).1
  exact fun eq => Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans next ge)) eq.2

end Production.Standard.General.Staging
