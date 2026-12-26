import P3GeneralFoldLayout

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- Static evaluation supplies complete, typed values. An immutable
-- runtime local still supplies none. The store contains only values
-- established by the constant premises of the enclosing derivation.
-- Use the *same* store for every operand, including captures.
structure Operands where
  store : Shared
  args : List (Option Value)
  captures : List (Option Value)

def supplied (xs : List (Option Value)) := xs.mapM id

-- Follow all reachable reference positions. This permits repeated reads
-- and shared backing, with no demand for unrelated locals. A non-nil
-- empty window still needs its object. Nil has no outgoing edge.
def Complete (store : Shared) (vs : List Value) :=
  (∀ v ∈ vs, Scope.bytes v.bits) ∧
  ∀ p r, Safety.At (Authority.enter store vs) vs p r →
    ∃ v, store.objects.lookup (Production.origin r) = some v ∧
      Scope.bytes v.bits ∧ r.offset ≤ v.bits.length

def Known (a : Operands) :=
  ∃ vs cs, supplied a.args = some vs ∧ supplied a.captures = some cs ∧
    Complete a.store (vs ++ cs)

theorem missing {a : Operands}
    (absent : none ∈ a.args ∨ none ∈ a.captures) : ¬Known a := by
  rintro ⟨vs,cs,args,caps,_⟩
  have all {xs : List (Option Value)} {ys} (ok : supplied xs = some ys) : none ∉ xs := by
    induction xs generalizing ys with
    | nil => simp
    | cons x rest ih =>
      cases x with
      | none => contradiction
      | some x =>
        unfold supplied at ok
        rw [List.mapM_cons] at ok
        obtain ⟨_,_,restOk⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,step,_⟩ := Option.bind_eq_some_iff.mp restOk
        simp [ih step]
  exact absent.elim (all args) (all caps)

theorem storage {a : Operands} {vs cs p r} (ok : Known a)
    (args : supplied a.args = some vs) (env : supplied a.captures = some cs)
    (edge : Safety.At (Authority.enter a.store (vs ++ cs)) (vs ++ cs) p r) :
    ∃ v, a.store.objects.lookup (Production.origin r) = some v ∧
      Scope.bytes v.bits ∧ r.offset ≤ v.bits.length := by
  obtain ⟨_,_,left,right,closed⟩ := ok
  cases left.symm.trans args
  cases right.symm.trans env
  exact closed.2 _ _ edge

-- The command action does not select the evaluation mode. The same
-- flags apply to build, run and vet. Target identities are normalized
-- before comparison (as in the source selection rule).
def profile (c : Argv.Command) : Config :=
  let mode := match c.comptime with
    | "required" => Staging.Mode.required
    | "aggressive" => .aggressive
    | "override" => .override
    | _ => .normal
  ⟨mode,c.flags.contains "-debug"⟩

-- A constant is a requirement on the use of the value, independent of
-- whether its producer was explicitly forced. A discarded statement
-- never introduces a value into its parent.
inductive Demand where
  | automatic (constant : Bool)
  | forced (constant : Bool)
  -- Consumed within a required computation before any caller publication.
  | operand (forced : Bool)
  | statement
  deriving DecidableEq

structure Use where
  demand : Demand
  underRuntime : Bool
  target : String × String

def Use.need (u : Use) : Staging.Need :=
  match u.demand with
  | .automatic false => .optional
  | .automatic true | .operand false => .constant
  | .forced _ | .operand true => .explicitValue
  | .statement => .statement

def Use.constant (u : Use) : Bool :=
  match u.demand with
  | .automatic x | .forced x => x
  | .operand _ | .statement => false

def Use.intermediate (u : Use) : Bool :=
  match u.demand with
  | .operand _ => true
  | _ => false

def Use.runtime (u : Use) : Bool :=
  match u.demand with
  | .automatic false | .forced false => true
  | _ => false

def Use.inside (u : Use) (cfg : Config) :=
  !u.underRuntime || cfg.mode == .override || u.need == .statement || u.need == .explicitValue

-- A #runtime wrapper remains a runtime expression for its parent even
-- if an explicit child was required to run during compilation.
def exposed (cfg : Config) (underRuntime : Bool) (value : Option Value) :=
  if underRuntime && cfg.mode != .override then none else value

end Production.Standard.General.Source.Sequence.Fold

