import CallTargets
import P3GeneralFunctions
import P3GeneralCallbackBinding

namespace Practical.Calls.Graph
open PartC Production.Standard.General Linking
set_option autoImplicit false

-- The family index selects one concrete signature, never the instance
-- or the body. Two specializations may share it. Dispatch uses full keys.
structure Use where
  family : Nat
  slot : Option Nat
  env : Targets.Env Callee
  expr : Targets.Expr Callee
  active : Bool := true
  guarded : Bool := true

structure Node (B : Type) where
  key : Callee
  family : Nat
  code : B
  calls : List Use := []
  effects : List Staging.Effect := []

structure Catalog (B : Type) where
  types : Nat → Head Ground
  rows : List (Node B)
  facts : ParameterUse.Facts

variable {B : Type} (c : Catalog B)

def find (k : Callee) : Option (Node B) :=
  match c.rows.filter (fun r => decide (r.key = k)) with
  | [r] => some r
  | _ => none

def head (r : Node B) := {c.types r.family with key := r.key}
def edge (k : Callee) (u : Use) (j : Callee) : Functions.Edge :=
  ⟨k,u.slot,j,(c.types u.family).signature⟩

def model (body : B → Functions.Body) : Functions.Program where
  permissions := c.facts
  head k := (find c k).map (head c)
  body k := (find c k).map fun r => body r.code
  edges e := ∃ k r u j, find c k = some r ∧ u ∈ r.calls ∧ u.active ∧
    Targets.Eval u.env u.expr (some j) ∧ e = edge c k u j
  effects k effect := ∃ r, find c k = some r ∧ effect ∈ r.effects

def checked (u : Use) :=
  Targets.verify u.active u.guarded u.env u.expr fun k =>
    (find c k).any fun r => r.family == u.family

def allowed (ban : Bool) (e : Staging.Effect) :=
  e == .barrier || (!ban && e == .allocation)

def validate (test : Bool → B → Bool) (ban : Bool) (root : Callee) :=
  ((find c root).any fun r => (head c r).pureFn) &&
  c.rows.all fun r => test ban r.code && r.calls.all (checked c) && r.effects.all (allowed ban)

-- A signature is shared by construction. The source slot must also
-- have that signature, including the formal's access qualifiers.
def slots := ∀ r ∈ c.rows, ∀ u ∈ r.calls,
  Functions.matchesSlot (head c r) (c.types u.family).signature u.slot

variable {c} {k j root : Callee} {r : Node B} {u : Use} {ban : Bool}
    {test : Bool → B → Bool}

theorem unique (hit : find c k = some r) :
    r ∈ c.rows ∧ r.key = k ∧ c.rows.filter (fun n => decide (n.key = k)) = [r] := by
  unfold find at hit
  split at hit
  · rename_i x eq
    cases hit
    have mem : r ∈ c.rows.filter (fun n => decide (n.key = k)) := by rw [eq]; simp
    have both := List.mem_filter.mp mem
    exact ⟨both.1,of_decide_eq_true both.2,eq⟩
  · contradiction

theorem selection (ok : checked c u) (used : u.active)
    (actual : Targets.Eval u.env u.expr (some j)) :
    ∃ child, find c j = some child ∧ child.key = j ∧ child.family = u.family := by
  unfold checked at ok
  rw [used] at ok
  have found := Targets.invoke ok actual
  cases hit : find c j with
  | none => rw [hit] at found; contradiction
  | some node =>
    rw [hit] at found
    exact ⟨node,rfl,(unique hit).2.1,beq_iff_eq.mp found⟩

theorem localChecks (ok : validate c test ban root) (hit : find c k = some r) :
    test ban r.code ∧ (∀ site ∈ r.calls, checked c site) ∧
    ∀ e ∈ r.effects, allowed ban e := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r (unique hit).1
  simpa only [Bool.and_eq_true,List.all_eq_true,and_assoc] using yes

variable {body : B → Functions.Body}

theorem accords (ok : validate c test ban root) (types : slots c) {e}
    (member : (model c body).edges e) : Functions.supports (model c body) e := by
  obtain ⟨caller,row,site,target,got,inside,active,actual,rfl⟩ := member
  obtain ⟨child,hit,key,family⟩ := selection ((localChecks ok got).2.1 site inside) active actual
  refine ⟨head c row,head c child,?_,?_,(unique got).2.1,key,
    types row (unique got).1 site inside,?_⟩
  · simp [model,edge,got]
  · simp [model,edge,hit]
  · change ParameterUse.Fits c.facts (c.types site.family).signature (head c child)
    rw [← family]
    exact ParameterUse.direct c.facts (head c child)

theorem reach (ok : validate c test ban root)
    (seen : Functions.Reaches (model c body) root k) : ∃ row, find c k = some row := by
  cases seen with
  | start =>
    have yes := (Bool.and_eq_true_iff.mp ok).1
    cases hit : find c k with
    | none => rw [hit] at yes; contradiction
    | some row => exact ⟨row,rfl⟩
  | via _ use =>
    obtain ⟨caller,row,site,target,got,inside,active,actual,rfl⟩ := use
    obtain ⟨child,hit,_⟩ := selection ((localChecks ok got).2.1 site inside) active actual
    exact ⟨_,hit⟩

theorem effects (ok : validate c test ban root)
    {e} (has : Staging.Has (Functions.graph (model c body)) k e) :
    allowed ban e := by
  induction has with
  | localEffect h =>
    obtain ⟨node,got,mem⟩ := h
    exact (localChecks ok got).2.2 _ mem
  | inherits _ _ ih => exact ih

theorem noAlloc (ok : validate c test true root) (k : Callee) (body : B → Functions.Body) :
    ¬Staging.Has (Functions.graph (model c body)) k .allocation := by
  intro violation
  have bad := effects ok violation
  contradiction

theorem assembled (ok : validate c test ban root) (types : slots c)
    (derive : ∀ code, test ban code → Functions.PureBody (body code)) :
    Functions.obligations (model c body) root := by
  obtain ⟨n,start⟩ := reach (body := body) ok .start
  have pureRoot := (Bool.and_eq_true_iff.mp ok).1
  rw [start] at pureRoot
  refine ⟨⟨head c n,by simp [model,start],pureRoot⟩,?_⟩
  intro key path
  obtain ⟨node,hit⟩ := reach ok path
  have good := localChecks ok hit
  have result := derive _ good.1
  refine ⟨⟨head c node,body node.code,by simp [model,hit],(unique hit).2.1,
    by simp [model,hit],result.checked.1,fun _ => result⟩,fun _ h _ => accords ok types h,?_⟩
  rintro e ⟨other,link,mem⟩
  cases hit.symm.trans link
  have permit := good.2.2 _ mem
  simp [allowed] at permit
  exact permit.elim Or.inr (fun pair => Or.inl pair.2)

end Practical.Calls.Graph
