import P3GeneralDispatch

/- Constant membership is an elaboration operation. It cannot enumerate
   a runtime container, call a procedure, or force an argument expression.
   Work after lexical resolution and before ranking applicable overloads. -/
namespace Production.Standard.General.Application.Conditions
open PartC Callable
set_option autoImplicit false

inductive Operand where
  | typeExpr (expr : Default)
  | name (spelling : String)
  | integer (n : Int)
  | parameter (name : String)

inductive Atom where
  | typeId (ty : Ground)
  | number (n : Int)

structure Env where
  types : Lexical Ground
  bindings : List Binding
  instanceKey : Callee

-- Integer substitution uses the existing signed 64-bit pilot ABI.
-- No default value for missing names, short cells or other encodings.
def fromKey (k : Callee) (n : String) : Option Int := do
  guard (k.2.map Prod.fst).Nodup
  let v ← k.2.lookup n
  let bits := Pilot.decode v
  guard (Pilot.encode bits == v)
  return bits.toInt

noncomputable def read (e : Env) : Operand → Option Atom
  | .typeExpr expr => (infer e.bindings expr).map .typeId
  | .name n => (nearest e.types n).map .typeId
  | .integer i => some (.number i)
  | .parameter n => (fromKey e.instanceKey n).map .number

def compatible : Atom → Atom → Bool
  | .typeId _,.typeId _ | .number _,.number _ => true
  | _,_ => false

noncomputable def contains (a : Atom) (xs : List Atom) : Option Bool := by
  classical
  exact if xs.all (compatible a) then some (decide (a ∈ xs)) else none

theorem exactType (ty : Ground) (types : List Ground) (answer : Bool) :
    contains (.typeId ty) (types.map Atom.typeId) = some answer ↔
      (answer = true ↔ ty ∈ types) := by
  classical
  have all : (types.map Atom.typeId).all (compatible (.typeId ty)) = true := by
    simp [List.all_eq_true,compatible]
  rw [contains,ite_eq_left all]
  cases answer <;> simp

theorem mixed {a xs b} (hit : b ∈ xs) (diff : compatible a b = false) :
    contains a xs = none := by
  have disagree : ¬xs.all (compatible a) = true := by
    intro yes
    exact Bool.false_ne_true (diff.symm.trans (List.all_eq_true.mp yes b hit))
  rw [contains,ite_eq_right disagree]

inductive Clause where
  | literal (b : Bool)
  | member (lhs : Operand) (items : List Operand)
  | negate (c : Clause)
  | both (l r : Clause)
  | either (l r : Clause)

-- Check the entire constant clause for formation. No native evaluation
-- is needed for this total, side-effect-free fragment. A missing meaning
-- must never be treated as a false constraint on one candidate.
noncomputable def test (e : Env) : Clause → Option Bool
  | .literal b => some b
  | .member lhs items => do contains (← read e lhs) (← items.mapM (read e))
  | .negate c => (test e c).map (!·)
  | .both l r => do return and (← test e l) (← test e r)
  | .either l r => do return or (← test e l) (← test e r)

theorem complement (e a items) :
    test e (.negate (.member a items)) =
      (test e (.member a items)).map (!·) := rfl

-- A proposal contains an already substituted header and the parameter
-- bindings for that declaration. Where-clause value reads use that
-- header's own specialization key. A callback binding retains its
-- declared result names when represented by Binding.procedure.
structure Proposal where
  rank : Nat
  header : Header
  types : Lexical Ground
  bindings : List Binding
  aligned : bindings.map Binding.type = header.signature.arguments.map Parameter.type
  requirement : Clause

def candidate (p : Proposal) : Candidate := ⟨p.header.key,p.header,p.rank⟩
noncomputable def allowed (p : Proposal) :=
  test ⟨p.types,p.bindings,p.header.key⟩ p.requirement

noncomputable def collect : List Proposal → Option (List Candidate)
  | [] => some []
  | p::ps => do
    let keep ← allowed p
    let cs ← collect ps
    return if keep then candidate p :: cs else cs

theorem eligible {ps cs} (ok : collect ps = some cs) (c) :
    c ∈ cs ↔ ∃ p ∈ ps, allowed p = some true ∧ candidate p = c := by
  induction ps generalizing cs with
  | nil =>
    cases ok
    simp
  | cons p ps ih =>
    rw [collect] at ok
    cases cond : allowed p with
    | none => simp [cond] at ok
    | some b =>
      cases tail : collect ps with
      | none => simp [cond,tail] at ok
      | some more =>
        cases b <;> simp [cond,tail] at ok <;> subst cs <;>
          simp [ih tail,cond,or_and_right,exists_or,eq_comm (a := c)]

theorem blocked {p ps} (occurs : p ∈ ps) (unknown : allowed p = none) :
    collect ps = none := by
  induction ps with
  | nil => contradiction
  | cons h ps ih =>
    rcases List.mem_cons.mp occurs with rfl | rest
    · simp [collect,unknown]
    · simp [collect,ih rest]

noncomputable def select (table : Callee → Option Header) (ps : List Proposal) :=
  (collect ps).bind (choose table)

theorem justified {table ps cell} (ok : select table ps = some cell) :
    ∃ p ∈ ps, allowed p = some true ∧ table p.header.key = some p.header ∧
      cell = ⟨p.header,some p.header.key⟩ ∧
      ∀ other ∈ ps, allowed other = some true → p.rank ≤ other.rank := by
  obtain ⟨cs,found,picked⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨head,got,known,same⟩ := exactly.mp picked
  obtain ⟨c,inside,_,header,best,_⟩ := winner got
  obtain ⟨p,mem,holds,rfl⟩ := (eligible found c).mp inside
  change p.header = head at header
  subst head
  exact ⟨p,mem,holds,known,same,fun other hit yes =>
    best _ ((eligible found _).mpr ⟨other,hit,yes,rfl⟩)⟩

end Production.Standard.General.Application.Conditions

