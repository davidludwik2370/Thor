import ThorElabGeneric

/- The source uses a maximality judgment on applicable alternatives.
   The target planner uses the family-retention policy generated for
   the native dispatcher, followed by conditional selection. -/
namespace ThorElabRank
open ThorFrontInfer (Actual Ty Bindings total bindings)
open ThorFrontArguments (Field Bucket pairs group)
open ThorElabGeneric (Param fill resolve)
open ThorFrontWhere (Pred)
open ThorTyped (Key)
set_option maxHeartbeats 2400000

structure Template where
  origin : Key
  family : Nat
  formals : List Field
  results : List (String × Ty)
  parameters : List Param := []
  condition : Option Pred := none
  enabled : Bool := true
  deriving Repr, DecidableEq

structure Choice where
  decl : Template
  env : Bindings
  groups : List Bucket
  score : Nat
  inputs : List Ty
  outputs : List Ty
  deriving Repr, DecidableEq

def satisfies (bs : Bindings) : Option Pred → Bool
  | none => true
  | some p => ThorFrontWhere.eval bs p == some true

def shape (f : Field) :=
  if f.mode == .variadic then Ty.wrap "[]" f.ty else f.ty

def permitted (ex : Bindings) (d : Template) :=
  decide (ex.map Prod.fst).Nodup &&
  ex.all (fun a => d.parameters.any fun p => p.name == a.1) &&
  decide (d.formals.map Field.name).Nodup &&
  decide (((d.results.map Prod.fst).filter fun n => n != "" && n != "_").Nodup)

-- A spread consumes the whole variadic slice. It cannot share the
-- same slot with scalar elements or bind an ordinary parameter.
def admissible (b : Bucket) : Bool :=
  if b.given.any (·.spread) then b.field.mode == .variadic && b.given.length == 1
  else true

def candidate (native : Bool) (ex : Bindings) (args : List Actual) (d : Template) :
    Option Choice := do
  guard (permitted ex d)
  let gs ← group d.formals args
  guard (gs.all admissible)
  let ps := pairs gs
  let bs ← fill native ex (bindings [] ps) [] d.parameters
  guard (satisfies bs d.condition)
  let n ← total bs ps
  let ins ← (d.formals.map shape).mapM (resolve native bs)
  let outs ← (d.results.map Prod.snd).mapM (resolve native bs)
  return ⟨d,bs,gs,n,ins,outs⟩

theorem candidateSame (ex args d) :
    candidate true ex args d = candidate false ex args d := by
  simp only [candidate,ThorElabGeneric.order,ThorElabGeneric.same]

structure Applicable (ex : Bindings) (args : List Actual) (d : Template) (c : Choice) : Prop where
  owner : c.decl = d
  names : permitted ex d
  grouping : group d.formals args = some c.groups
  spread : c.groups.all admissible
  parameters : fill false ex (bindings [] (pairs c.groups)) [] d.parameters = some c.env
  holds : satisfies c.env d.condition
  weight : total c.env (pairs c.groups) = some c.score
  inputs : (d.formals.map shape).mapM (resolve false c.env) = some c.inputs
  outputs : (d.results.map Prod.snd).mapM (resolve false c.env) = some c.outputs

theorem exactCandidate {ex args d c} :
    candidate false ex args d = some c ↔ Applicable ex args d c := by
  constructor
  · intro ok
    simp only [candidate,guard,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    simp [-List.mapM_map,-List.all_eq_true] at ok
    obtain ⟨p,g,a,v,e,b,cond,n,h,ins,i,outs,o,rfl⟩ := ok
    exact ⟨rfl,p,a,List.all_eq_true.mpr v,b,cond,h,i,o⟩
  · rintro ⟨owner,p,a,v,b,cond,h,i,o⟩
    cases c; simp_all only
    simp [candidate,p,a,v,b,cond,h,i,o,guard,-List.mapM_map,-List.all_eq_true]

theorem conserved {ex args d c} (h : Applicable ex args d c) :
    (c.groups.flatMap Bucket.given).Perm args ∧
    ∀ pair ∈ pairs c.groups, ∃ n, ThorFrontInfer.weight c.env pair.1 pair.2 = some n :=
  ⟨(ThorFrontArguments.grouped h.grouping).2.1,ThorFrontInfer.allViable h.weight⟩

theorem constrained {ex args d c p} (h : Applicable ex args d c)
    (condition : d.condition = some p) : ThorFrontWhere.eval c.env p = some true := by
  have yes := h.holds
  simpa [condition,satisfies] using yes

def summary (c : Choice) : ThorFrontRank.Plan :=
  ⟨c.decl.family,c.score,c.decl.origin.declaration,[],[]⟩

def Highest (xs : List Choice) (y : Choice) := ∀ x ∈ xs, x.score ≤ y.score

def retained (xs : List Choice) (x : Choice) :=
  xs.any fun y => y.decl.family == x.decl.family && xs.all fun z => decide (z.score ≤ y.score)

def planner (xs : List Choice) (x : Choice) :=
  ThorFrontRank.keep ThorFrontRank.policy (xs.map summary) (summary x)

theorem family {xs x} (mem : x ∈ xs) :
    planner xs x = true ↔ ∃ y ∈ xs, y.decl.family = x.decl.family ∧ Highest xs y := by
  rw [planner,ThorFrontRank.retained (List.mem_map.mpr ⟨_,mem,rfl⟩)]
  simp [List.mem_map,ThorFrontRank.Dominates,summary,Highest]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,eq,top⟩
    exact ⟨a,h,eq,top⟩
  · rintro ⟨a,h,eq,top⟩
    exact ⟨summary a,⟨a,h,rfl⟩,eq,top⟩

def winners (native : Bool) (xs : List Choice) :=
  xs.filter fun c => c.decl.enabled && (if native then planner xs c else retained xs c)

theorem ranked (xs) : winners true xs = winners false xs := by
  apply List.filter_congr
  intro x mem
  apply Bool.eq_iff_iff.mpr
  simp [family mem,retained,Highest]

theorem exactWinners {xs c} : c ∈ winners true xs ↔ c ∈ xs ∧ c.decl.enabled ∧
    ∃ y ∈ xs, y.decl.family = c.decl.family ∧ Highest xs y := by
  rw [ranked]
  simp [winners,retained,Highest]

def viable (native : Bool) (ex args) (ds : List Template) := ds.filterMap (candidate native ex args)
def pick (native : Bool) (ex args ds) := winners native (viable native ex args ds)
def unique : List Choice → Option Choice
  | [x] => some x
  | _ => none

theorem selection (ex args ds) : pick true ex args ds = pick false ex args ds := by
  simp only [pick,viable,ranked,funext (candidateSame ex args)]

theorem sound {ex args ds c} (ok : c ∈ pick true ex args ds) :
    c.decl ∈ ds ∧ Applicable ex args c.decl c ∧ c.decl.enabled := by
  obtain ⟨mem,active,_⟩ := exactWinners.mp ok
  obtain ⟨d,m,h⟩ := List.mem_filterMap.mp mem
  rw [candidateSame,exactCandidate] at h
  rw [h.owner] at active ⊢
  exact ⟨m,h,active⟩

theorem uniqueOnly {xs c} : unique xs = some c ↔ xs = [c] := by
  match xs with
  | [] => simp [unique]
  | [x] => simp [unique]
  | _::_::_ => simp [unique]

theorem tied {xs x y} (a : x ∈ xs) (b : y ∈ xs) (diff : x ≠ y) : unique xs = none := by
  cases e : unique xs with
  | none => rfl
  | some c =>
    have h := uniqueOnly.mp e
    simp [h] at a b
    exact (diff (a.trans b.symm)).elim

end ThorElabRank
