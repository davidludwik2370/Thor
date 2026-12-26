import P3GeneralCallable

namespace Production.Standard.General.Application.Callable
open PartC Linking Functions Staging
set_option autoImplicit false

-- Name resolution, constraint filtering and argument conversion supply
-- the eligible headers and ranks. Only the selected specialization enters
-- the graph. A later callback call may use another accepted target.
noncomputable def choose (table : Callee → Option Header) (xs : List Candidate) : Option Cell := by
  classical
  exact do
    let h ← pick xs
    if table h.key = some h then some ⟨h,some h.key⟩ else none

theorem exactly {table xs cell} :
    choose table xs = some cell ↔
      ∃ h, pick xs = some h ∧ table h.key = some h ∧ cell = ⟨h,some h.key⟩ := by
  classical
  unfold choose
  cases pick xs with
  | none => simp
  | some h =>
    by_cases yes : table h.key = some h <;> simp [yes,eq_comm (a := cell)]

def coherent (table : Callee → Option Header) (xs : List Candidate) :=
  ∀ c ∈ xs, table c.declaration = some c.data ∧ c.data.key = c.declaration

theorem fromGroup {table xs h} (ok : coherent table xs) (got : pick xs = some h) :
    choose table xs = some ⟨h,some h.key⟩ := by
  obtain ⟨c,mem,eq,head,_⟩ := winner got
  have atKey : table h.key = some h := by rw [← eq, (ok c mem).1,head]
  exact exactly.mpr ⟨_,got,atKey,rfl⟩

-- All evaluated targets of a site must be accounted for, including
-- those in mutually recursive procedures. A type-only use adds no
-- edge. A nil check is a separate operation with no callee body.
structure Use where
  caller : Callee
  slot : Option Nat
  cell : Cell

def edge (u : Use) (k : Callee) : Edge :=
  ⟨u.caller,u.slot,k,u.cell.declared.signature⟩

def covers (p : Functions.Program) (sites : Use → Prop) :=
  ∀ e, p.edges e ↔ ∃ u k, sites u ∧ u.cell.target = some k ∧ e = edge u k

theorem observes {p sites u k} (all : covers p sites) (here : sites u)
    (value : u.cell.target = some k) : p.edges (edge u k) :=
  (all _).mpr ⟨u,k,here,value,rfl⟩

theorem pureTarget {p sites u k root i} (all : covers p sites)
    (here : sites u) (value : u.cell.target = some k) (through : u.slot = some i)
    (checked : obligations p root) (reached : Reaches p root u.caller) :
    ∃ h b, p.head k = some h ∧ h.key = k ∧ h.pureFn ∧ p.body k = some b ∧
      PureBody b ∧ ParameterUse.Fits p.permissions u.cell.declared.signature h := by
  have call := observes all here value
  obtain ⟨h,b,m,key,fn,body,safe⟩ := callbacks checked reached call through
  obtain ⟨_,other,_,selected,_,_,_,same⟩ := (checked.2 _ reached).2.1 _ call rfl
  obtain rfl := Option.some.inj (selected.symm.trans m)
  exact ⟨_,b,m,key,fn,body,safe,same⟩

theorem inherited {p sites u k effect} (all : covers p sites)
    (here : sites u) (value : u.cell.target = some k)
    (down : Has (graph p) k effect) : Has (graph p) u.caller effect :=
  .inherits ⟨edge u k,observes all here value,rfl,rfl⟩ down

-- A mathematical set of transitive effects. No bounded graph walk,
-- successful sample run or caller-supplied list chooses this set.
def alphabet : List Staging.Effect :=
  [.io,.random,.global,.escapingWrite,.uncheckedForeign,.unknownTarget,.allocation,.barrier]

noncomputable def summary (g : Graph) (k : Callee) : List Staging.Effect := by
  classical
  exact alphabet.filter fun e => decide (Has g k e)

theorem exactSummary (g k e) : e ∈ summary g k ↔ Has g k e := by
  classical
  have listed : e ∈ alphabet := by cases e <;> decide
  simp [summary,listed]

-- These facts depend on the argument expressions and host ABI. Purity,
-- arity and transitive effects are taken from the selected declaration.
structure Inputs where
  known : Bool
  native : Bool
  materializable : Bool
  selfContained : Bool

noncomputable def work (g : Graph) (h : Header) (a : Inputs) : Call :=
  ⟨h.pureFn,a.known,true,a.native,h.outputs.length,a.materializable,a.selfContained,
    summary g h.key⟩

theorem allEffects (g h a) : Staging.complete g h.key (work g h a) :=
  exactSummary g h.key

theorem cannotStage {p sites u k} (all : covers p sites)
    (here : sites u) (value : u.cell.target = some k)
    {effect} (inner : Has (graph p) k effect)
    {h : Header} (key : h.key = u.caller)
    {mode debug active need a demand}
    (denied : Staging.allowed mode (need == .explicitValue || need == .statement || h.pureFn) effect = false) :
    schedule mode debug active need (work (graph p) h a) ≠ .execute demand := by
  intro run
  have danger := inherited all here value inner
  rw [← key] at danger
  have ok := Staging.transitive (allEffects _ _ _) run danger
  exact Bool.false_ne_true (denied.symm.trans ok)

end Production.Standard.General.Application.Callable

