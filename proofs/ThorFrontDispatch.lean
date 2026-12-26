import ThorFrontArguments
import ThorFrontRank

namespace ThorFrontDispatch
open ThorFrontArguments ThorFrontFiles ThorFrontInfer ThorFrontRank

structure Signature where
  atProc : Location
  params : List Field
  result : Ty
  deriving Repr, DecidableEq

structure Call where
  pos : Location
  name : String
  qualifier : Option String
  args : List Actual
  save : Option String
  deriving Repr, DecidableEq

inductive Kind where
  | proc (s : Signature) (calls : List Call)
  | group (names : List String)
  | body (params : Params) (calls : List Call)
  deriving Repr, DecidableEq

abbrev Definition := Decl Kind

structure Choice where
  signature : Signature
  result : Ty
  groups : List Bucket
  subst : Bindings
  score : Nat
  deriving Repr, DecidableEq

def Choice.args (c : Choice) := c.groups.flatMap Bucket.given

-- A zero-length generic pack leaves its element type undetermined.
-- Preserve the native planner's open result for reporting only.
def pending := Ty.atom "Generic" false

def output (bs : Bindings) (s : Signature) : Option Ty := do
  if let .use name := s.result then
    if (bs.lookup name).isNone &&
        s.params.any (fun f => f.mode == .variadic && f.ty == .bind name) then
      return pending
  substitute bs s.result

theorem concreteOutput {bs s ty} (ok : output bs s = some ty) (known : ty ≠ pending) :
    substitute bs s.result = some ty := by
  unfold output at ok
  split at ok
  · split at ok
    · cases ok; contradiction
    · exact ok
  · exact ok

def plan (s : Signature) (args : List Actual) : Option Choice := do
  let grouped ← group s.params args
  let xs := pairs grouped
  let bs := bindings [] xs
  let n ← total bs xs
  let result ← output bs s
  return ⟨s,result,grouped,bs,n⟩

theorem checked {s args c} (ok : plan s args = some c) :
    c.signature = s ∧ group s.params args = some c.groups ∧
    c.groups.map Bucket.field = s.params ∧ c.args.Perm args ∧
    c.subst = bindings [] (pairs c.groups) ∧
    output c.subst s = some c.result ∧
    ∀ pair ∈ pairs c.groups, ∃ n, weight c.subst pair.1 pair.2 = some n := by
  simp only [plan,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ordered,arranged,n,scored,res,hres,eq⟩ := ok
  cases eq
  obtain ⟨fs,perm,_⟩ := grouped arranged
  exact ⟨rfl,arranged,fs,perm,rfl,hres,allViable scored⟩

-- Fully selected configurations have one body per active declaration.
-- Retain all exact score ties, using the same family filter as ThorFrontRank.
def summary (cs : List Choice) (c : Choice) : Plan :=
  let id := cs.idxOf c
  ⟨id,c.score,id,[],[]⟩

def winners (cs : List Choice) :=
  cs.filter fun c => keep policy (cs.map (summary cs)) (summary cs c)

theorem ranking (cs) :
    (winners cs).map (summary cs) = rank (cs.map (summary cs)) := by
  rw [stable, winners,List.filter_map]
  rfl

theorem topScore {cs c} (mem : c ∈ cs) (h : ∀ d ∈ cs, d.score ≤ c.score) :
    c ∈ winners cs := by
  apply List.mem_filter.mpr
  refine ⟨mem,(retained (List.mem_map.mpr ⟨c,mem,rfl⟩)).mpr ?_⟩
  refine ⟨summary cs c,List.mem_map.mpr ⟨c,mem,rfl⟩,rfl,?_⟩
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact h d hd

-- One body per selected declaration here. Give each derived occurrence
-- a stable family index and prove no lower-weight competitor can survive.
theorem bestOnly {cs c} (mem : c ∈ winners cs) :
    ∀ d ∈ cs, d.score ≤ c.score := by
  obtain ⟨hc,h⟩ := List.mem_filter.mp mem
  obtain ⟨p,hp,family,dom⟩ :=
    (retained (List.mem_map.mpr ⟨c,hc,rfl⟩)).mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  change cs.idxOf x = cs.idxOf c at family
  have same : x = c := by
    have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
    have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)
    have eq := congrArg (fun i => cs[i]?) family
    simpa only [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx), List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hc), a, b, Option.some.injEq] using eq
  subst x
  intro d hd
  exact dom (summary cs d) (List.mem_map.mpr ⟨d,hd,rfl⟩)

theorem exactWinners {cs c} : c ∈ winners cs ↔
    c ∈ cs ∧ ∀ d ∈ cs, d.score ≤ c.score :=
  ⟨fun h => ⟨(List.mem_filter.mp h).1,bestOnly h⟩,fun h => topScore h.1 h.2⟩


def select (sigs : List Signature) (args : List Actual) :=
  winners (sigs.filterMap fun s => plan s args)

theorem viable {sigs args c} (h : c ∈ select sigs args) :
    c.signature ∈ sigs ∧ c.groups.map Bucket.field = c.signature.params ∧
    output c.subst c.signature = some c.result := by
  obtain ⟨s,mem,ok⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  obtain ⟨rfl,_,len,_,_,res,_⟩ := checked ok
  exact ⟨mem,len,res⟩

def earlier (a b : Signature) :=
  a.atProc.1 < b.atProc.1 || (a.atProc.1 == b.atProc.1 && a.atProc.2 ≤ b.atProc.2)

def addSig (s : Signature) : List Signature → List Signature
  | [] => [s]
  | p::ps =>
    if s.atProc == p.atProc then p::ps
    else if earlier s p then s::p::ps else p::addSig s ps

-- A grouped member is resolved where the group is declared, even if
-- the caller belongs to another package and cannot name it directly.
def members (f : Flags) (ds : List Definition) (d : Definition) : List Signature :=
  match d.payload with
  | .proc s _ => [s]
  | .group names =>
    let found := names.filterMap fun name => do
      let child ← lookup f ⟨d.site.1,d.pkg,name,false⟩ ds
      let .proc s _ := child.payload | none
      return s
    found.foldr addSig []
  | .body .. => []

def resultOf : List Choice → String
  | [] => "?"
  | x::xs => if xs.all (·.result == x.result) then render x.result else "?"

theorem disagree {x y xs} (h : x.result ≠ y.result) :
    resultOf (x::y::xs) = "?" := by simp [resultOf,Ne.symm h]

structure Selected where
  procedure : Location
  substitutions : List (String × String)
  arguments : List (List Location)
  deriving DecidableEq, Repr

structure Observation where
  callSite : Location
  symbol : Option Location
  plans : List Selected
  inferred : String
  deriving DecidableEq, Repr

def addBinding (x : String × String) : List (String × String) → List (String × String)
  | [] => [x]
  | y::ys => if x.1 ≤ y.1 then x::y::ys else y::addBinding x ys

def project (c : Choice) : Selected :=
  let bs := c.subst.map fun (name,t) => (name,render t)
  ⟨c.signature.atProc,bs.foldr addBinding [],c.groups.map sites⟩

def observe (f : Flags) (ds : List Definition) (pkg : String) (c : Call) : Observation :=
  let q : Request := ⟨c.pos.1,c.qualifier.getD pkg,c.name,c.qualifier.isSome⟩
  let target := lookup f q ds
  let plans := select (target.toList.flatMap (members f ds)) c.args
  ⟨c.pos,target.map Decl.site,plans.map project,resultOf plans⟩

-- A local initialized by a call can supply the type of a subsequent
-- argument only when all selected signatures agree on the result.
def inferLocal (f : Flags) (ds : List Definition) (pkg : String) (c : Call) : Option Ty := do
  let d ← lookup f ⟨c.pos.1,c.qualifier.getD pkg,c.name,c.qualifier.isSome⟩ ds
  let x::xs := select (members f ds d) c.args | none
  if x.result != pending && xs.all (·.result == x.result) then some x.result else none

theorem concreteLocal {f ds pkg c ty} (ok : inferLocal f ds pkg c = some ty) :
    ty ≠ pending := by
  simp only [inferLocal,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,_,h⟩ := ok
  cases plans : select (members f ds d) c.args with
  | nil => simp [plans] at h
  | cons x xs =>
    simp only [plans] at h
    split at h
    · rename_i agree
      cases h
      simp at agree
      exact agree.1
    · contradiction

theorem consensus {f ds pkg c ty} (ok : inferLocal f ds pkg c = some ty) :
    ∃ d, lookup f ⟨c.pos.1,c.qualifier.getD pkg,c.name,c.qualifier.isSome⟩ ds = some d ∧
      select (members f ds d) c.args ≠ [] ∧
      ∀ candidate ∈ select (members f ds d) c.args, candidate.result = ty := by
  simp only [inferLocal,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,hd,h⟩ := ok
  refine ⟨d,hd,?_⟩
  cases plans : select (members f ds d) c.args with
  | nil => simp [plans] at h
  | cons x xs =>
    simp only [plans] at h
    split at h
    · rename_i agree
      simp [List.all_eq_true] at agree
      cases h
      exact ⟨by simp,fun v hv => (List.mem_cons.mp hv).elim (fun eq => by rw [eq]) (agree.2 v)⟩
    · contradiction

def fill (env : Params) (a : Actual) : Option Actual := do
  match a.ty with
  | .prior k => return { a with ty := ← env.lookup k }
  | _ => return a

theorem forwarded {env : Params} {k ty} (h : env.lookup k = some ty) (site label spread) :
    fill env ⟨site,.prior k,label,spread⟩ = some ⟨site,ty,label,spread⟩ := by simp [fill,h]

def flow (f : Flags) (ds : List Definition) (pkg : String) :
    Params → List Call → Option (List Call)
  | _,[] => some []
  | env,raw::rest => do
    let typed := { raw with args := ← raw.args.mapM (fill env) }
    let next : Params ← match raw.save with
      | none => some env
      | some k => do
        guard (env.lookup k).isNone
        pure ((k,← inferLocal f ds pkg typed)::env)
    return typed :: (← flow f ds pkg next rest)

theorem initialized {f ds pkg env raw rest key typed}
    (save : raw.save = some key)
    (ok : flow f ds pkg env (raw::rest) = some typed) :
    ∃ args ty tail, raw.args.mapM (fill env) = some args ∧
      let c := { raw with args := args }
      typed = c::tail ∧ inferLocal f ds pkg c = some ty ∧
      flow f ds pkg ((key,ty)::env) rest = some tail ∧
      ∀ site label spread, fill ((key,ty)::env) ⟨site,.prior key,label,spread⟩ = some ⟨site,ty,label,spread⟩ := by
  simp only [flow,save,bind,Option.bind_eq_some_iff] at ok
  simp only [save]
  obtain ⟨args,ha,_,_,ty,ht,next,hn,tail,hs,hout⟩ := ok
  cases hn
  cases hout
  exact ⟨args,ty,tail,ha,rfl,ht,hs,forwarded (by simp)⟩

def bodyCalls : Kind → List Call
  | .proc _ cs | .body _ cs => cs
  | .group _ => []

def resolved (f : Flags) (ds : List Definition) (d : Definition) : Option (List Call) :=
  if active f d.path then flow f ds d.pkg [] (bodyCalls d.payload) else some []

def complete (f : Flags) (ds : List Definition) := ds.all fun d => (resolved f ds d).isSome

def run (f : Flags) (ds : List Definition) : List Observation :=
  ds.flatMap fun d => (resolved f ds d).toList.flatMap fun calls => calls.map (observe f ds d.pkg)

end ThorFrontDispatch
