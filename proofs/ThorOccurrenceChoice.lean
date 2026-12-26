import ThorOccurrenceScope

/- B1. Keep edges as well as parent ordinals. The test and initializer
   of a static choice are evaluated before its arms. An expression that
   needs specialization or a host result is not a disabled declaration. -/
namespace ThorOccurrenceChoice
open ThorIndexFrontend ThorFrontFiles ThorFrontResolve
open ThorOccurrenceScope (childIds)
set_option maxRecDepth 8192

abbrev Edge := Nat × Nat
def path (w : Wire) : Nat → Nat → List Edge
  | 0,_ => []
  | n+1,i => match w[i]?.bind Row.parent with
    | none => []
    | some p => path w n p ++ [(p,i)]

theorem parents (w n i) :
    (path w n i).map Prod.fst = (ancestors w n i).reverse := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [path,ancestors]
    cases h : w[i]?.bind Row.parent <;> simp [ih]

theorem direct {w n i e} (h : e ∈ path w n i) : ThorFrontRoles.Parent w e.2 e.1 := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [path] at h
    split at h
    · contradiction
    · simp only [List.mem_append,List.mem_singleton] at h
      rcases h with m|rfl
      · exact ih m
      assumption

theorem exactly {w : Wire} (order : ThorFrontRoles.Ordered w) {i : Nat} (hi : i < w.length) :
    let es := path w w.length i
    (es.map Prod.fst).Nodup ∧
    ∀ j, (∃ e ∈ es, e.1 = j) ↔ ThorFrontRoles.Below w j i := by
  dsimp only
  refine ⟨by rw [parents]; exact List.pairwise_reverse.mpr ((ThorOccurrenceScope.unique order _ _).imp (fun h => Ne.symm h)),fun j => ?_⟩
  rw [← List.mem_map (f := Prod.fst),parents,List.mem_reverse,ThorOccurrenceScope.lineage order hi]

inductive Gate where
  | always
  | arm (c : Cond) (yes : Bool)
  | later
  | malformed
  deriving DecidableEq, Repr

inductive State where
  | enabled
  | disabled (site : Nat)
  | pending (site : Nat)
  | invalid (site : Nat)
  deriving DecidableEq, Repr

-- Reject aliases between distinct roles on one edge. Equal spans in
-- separate subtrees never compete with each other.
def roleAt (r child : Row) :=
  (r.wire.roles.filter (·.2 == child.span)).map Prod.fst

def edgeGate (src : ThorInput.Bytes) (w : Wire) (e : Edge) : Gate := Id.run do
  let some r := w[e.1]? | return .malformed
  let some s := w[e.2]? | return .malformed
  if s.parent != some e.1 then return .malformed
  if r.kind == "CompileSwitchExpr" then
    if r.wire.roles.lookup "selector" == some s.span || r.wire.roles.lookup "callee" == some s.span then
      return .always
    return .later
  if r.kind == "CompileSwitch" then
    if r.wire.roles.lookup "body" == some s.span then return .later
    return .always
  if r.kind != "When" && r.kind != "WhenExpr" then return .always
  let [name] := roleAt r s | return .malformed
  if name == "cond" || (r.kind == "When" && name == "init") then return .always
  let (pos,neg) := if r.kind == "When" then ("body","else") else ("x","y")
  if name != pos && name != neg then return .malformed
  let some test := r.wire.roles.lookup "cond" | return .malformed
  let [idx] := (childIds w e.1).filter (fun j => w[j]?.any (·.span == test)) | return .malformed
  if idx == e.2 || test.1 >= test.2 || test.2 > src.length then return .malformed
  let some c := ThorFrontProject.conditionAt src w e.1 | return .later
  return .arm c (name == pos)

abbrev Trace := List (Edge × Gate)
def trace (src : ThorInput.Bytes) (w : Wire) (i : Nat) : Trace :=
  (path w w.length i).map fun e => (e,edgeGate src w e)

def step (flags : Flags) (x : Edge × Gate) : State :=
  match x.2 with
  | .always => .enabled
  | .later => .pending x.1.1
  | .malformed => .invalid x.1.1
  | .arm c b => match value flags c with
    | none => .pending x.1.1
    | some v => if v == b then .enabled else .disabled x.1.1

def select (flags : Flags) : Trace → State
  | [] => .enabled
  | x::xs =>
             if step flags x == .enabled then select flags xs else step flags x

theorem enabled (flags xs) :
    select flags xs = .enabled ↔ ∀ x ∈ xs, step flags x = .enabled := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    by_cases h : step flags x = .enabled <;> simp only [beq_iff_eq,h,ite_true,ite_false,List.forall_mem_cons,ih,true_and,false_and]

theorem stopped {flags pre} (ok : ∀ x ∈ pre, step flags x = .enabled)
    {x} (h : step flags x ≠ .enabled) (post : Trace) :
    select flags (pre ++ x::post) = step flags x := by
  induction pre with
  | nil => simp [select,h]
  | cons a pre ih =>
    rw [List.cons_append,select,ite_eq_left (by simp [ok a (by simp)])]
    exact ih (fun b hb => ok b (by simp [hb]))

theorem first {flags xs} (h : select flags xs ≠ .enabled) :
    ∃ pre x post, xs = pre ++ x::post ∧ (∀ e ∈ pre, step flags e = .enabled) ∧
      step flags x = select flags xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases yes : step flags a = .enabled
    · simp [select,yes] at h
      obtain ⟨pre,x,post,rfl,ok,same⟩ := ih h
      exact ⟨a::pre,x,post,rfl,List.forall_mem_cons.mpr ⟨yes,ok⟩,by simp [select,yes,same]⟩
    · exact ⟨[],a,xs,rfl,by simp,by simp [select,yes]⟩

theorem staticArm {flags c b} (v : value flags c = some b) (edge rest) :
    select flags ((edge,.arm c b)::rest) = select flags rest ∧
    select flags ((edge,.arm c (!b))::rest) = .disabled edge.1 := by
  cases b <;> simp [select,step,v]

theorem disabledSuffix {flags pre} (h : select flags pre ≠ .enabled) (xs) :
    select flags (pre ++ xs) = select flags pre := by
  obtain ⟨a,x,b,rfl,ok,eq⟩ := first h
  rw [List.append_assoc,List.cons_append,stopped ok (by rw [eq]; exact h),eq]

end ThorOccurrenceChoice
