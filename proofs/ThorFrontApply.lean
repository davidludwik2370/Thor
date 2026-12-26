import ThorFrontCatalog

namespace ThorFrontApply
open ThorFrontCatalog ThorFrontInfer ThorFrontDispatch ThorFrontFiles ThorFrontArguments

-- Context includes enclosing substitutions retained by the native resolver.
-- A callee parameter shadows the same spelling in the caller.
structure Key where
  proc : Location
  env : Bindings
  deriving Repr, DecidableEq

def sorted (xs : Bindings) :=
  ThorFrontDiscovery.ordered xs (fun a b => decide (a.1 ≤ b.1))

def merge (inner outer : Bindings) :=
  inner ++ outer.filter (fun pair => (inner.lookup pair.1).isNone)

theorem shadow {inner outer : Bindings} {name ty} (bound : inner.lookup name = some ty) :
    (merge inner outer).lookup name = some ty := by
  simp [merge,List.lookup_append,bound]

theorem inheritOther {inner outer : Bindings} {name ty} (absent : inner.lookup name = none)
    (bound : outer.lookup name = some ty) : (merge inner outer).lookup name = some ty := by
  simp only [merge,List.lookup_append,absent]
  induction outer with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    by_cases eq : name = k
    · subst k; simpa [absent,List.lookup] using bound
    · simp [List.lookup,beq_eq_false_iff_ne.mpr eq] at bound
      specialize ih bound
      simp only [List.filter_cons]
      split <;> simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using ih

def renderEnv (xs : Bindings) := (sorted xs).map fun (k,t) => (k,render t)

structure Use where
  call : Call
  target : Location
  winner : Choice
  defaults : Bindings
  deriving Repr, DecidableEq

def next (caller : Key) (u : Use) : Key :=
  ⟨u.winner.signature.atProc, sorted (merge (u.defaults ++ u.winner.subst) caller.env)⟩

def projectUse (caller : Key) (u : Use) : Observation :=
  let plan := project u.winner
  let selected := {plan with substitutions := renderEnv (next caller u).env}
  let ty := u.winner.result
  ⟨u.call.pos,some u.target,[selected],if ty == .atom "void" false then "?" else render ty⟩

def admitted (body : Body) (env : Bindings) : Bool :=
  body.names.all (fun n => (env.lookup n).isSome) &&
  body.condition.all (fun p => ThorFrontWhere.eval env p == some true)

theorem restricted {b k p} (h : admitted b k = true) (guarded : b.condition = some p) :
    ThorFrontWhere.eval k p = some true := by
  simp [admitted,guarded] at h
  exact h.2

-- Substitutions also include inherited names. Expose only the current
-- procedure's value parameters. The expression reader additionally checks
-- every resolved use against its binder site, including after shadowing.
def constantEnv (w : World) (key : Key) : Bindings :=
  let names := (w.bodies.find? (·.start == key.proc)).map Body.valueNames
  key.env.filter fun b => names.any (·.contains b.1)

theorem declared {w key name ty} (hit : (name,ty) ∈ constantEnv w key) :
    (name,ty) ∈ key.env ∧ ∃ b ∈ w.bodies, b.start = key.proc ∧ name ∈ b.valueNames := by
  unfold constantEnv at hit
  cases e : w.bodies.find? (·.start == key.proc) with
  | none => simp [e] at hit
  | some b =>
    simp [e] at hit
    exact ⟨hit.1,b,List.mem_of_find?_eq_some e,by simpa using List.find?_some e,hit.2⟩

def valueArg (env : Bindings) (d : Raw) (bucket : Bucket) : Option ThorFrontConstant.Scalar := do
  let [a] := bucket.given | none
  guard (a.site.1 == d.site.1 && !a.spread)
  let ts := d.payload.dropWhile (·.pos < a.site.2)
  guard (ts.head?.any (·.pos == a.site.2))
  let (term,sep::_) ← ThorFrontConstant.parse (env.map Prod.fst) (ts.length+1) 0 ts | none
  guard (ThorFrontRead.tok sep "," || ThorFrontRead.tok sep ")")
  let v ← ThorFrontConstant.eval env term
  guard (ThorFrontConstant.fits bucket.field.ty v)
  return v

def bindValue (env : Bindings) (d : Raw) (win : Choice) (n : String) : Option (String × Ty) := do
  let bucket ← win.groups.find? (·.field.name == n)
  let v ← valueArg env d bucket
  return (n,ThorFrontConstant.encode v)

theorem supplied {env d win n pair} (ok : bindValue env d win n = some pair) :
    ∃ bucket ∈ win.groups, bucket.field.name = n ∧
      ∃ v, valueArg env d bucket = some v ∧ pair = (n,ThorFrontConstant.encode v) := by
  simp [bindValue,Option.bind_eq_some_iff] at ok
  obtain ⟨b,h,v,w,rfl⟩ := ok
  exact ⟨b,List.mem_of_find?_eq_some h,by simpa using List.find?_some h,v,w,rfl⟩

def defaultsFor (env : Bindings) (d : Raw) (b : Body) (win : Choice) : Option Bindings := do
  let vs ← b.valueNames.mapM (bindValue env d win)
  let types ← match b.query with
    | some q => ThorFrontCallable.derived q win.subst
    | none => some []
  return vs ++ types

def dispatch (w : World) (d : Raw) (key : Key) (call : Call) : Option Use := do
  let f := w.catalog.flags
  let q := request w.catalog d call.qualifier call.name
  let target ← lookup f q w.defs
  let [win] := select (members f w.defs target) call.args | none
  guard (win.result != ThorFrontDispatch.pending)
  let body ← w.bodies.find? (·.start == win.signature.atProc)
  let extra ← defaultsFor (constantEnv w key) d body win
  let u := Use.mk call target.site win extra
  guard (admitted body (next key u).env)
  return u

theorem winner {w d key call u} (ok : dispatch w d key call = some u) :
    let f := w.catalog.flags
    let q := request w.catalog d call.qualifier call.name
    u.call = call ∧ ∃ target body,
      lookup f q w.defs = some target ∧ target.site = u.target ∧
      active f target.path = true ∧
      (target.localOnly = true → q.qualified = false ∧ target.site.1 = q.file) ∧
      body ∈ w.bodies ∧ body.start = (next key u).proc ∧ admitted body (next key u).env ∧
      defaultsFor (constantEnv w key) d body u.winner = some u.defaults ∧
      u.winner.signature ∈ members f w.defs target ∧
      u.winner.args.Perm call.args ∧
      substitute u.winner.subst u.winner.signature.result = some u.winner.result ∧
      ∀ sig ∈ members f w.defs target, ∀ alt, plan sig call.args = some alt →
        alt.score ≤ u.winner.score := by
  simp only [dispatch,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨target,got,h⟩ := ok
  split at h
  · rename_i win wins
    simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨known,body,chosen,extra,derived,accepted,rfl⟩ := h
    have mem : win ∈ select (members w.catalog.flags w.defs target) call.args := by simp [wins]
    obtain ⟨real,best⟩ := exactWinners.mp mem
    obtain ⟨sig,found,planned⟩ := List.mem_filterMap.mp real
    obtain ⟨same,_,_,perm,_,res,_⟩ := checked planned
    obtain ⟨_,_,onBranch,priv⟩ := visible got
    refine ⟨rfl,target,body,got,rfl,onBranch,priv,List.mem_of_find?_eq_some chosen,
      by simpa [next] using List.find?_some chosen,accepted,derived,?_,perm,?_,?_⟩
    · exact same.symm ▸ found
    · rw [← same] at res
      exact concreteOutput res known
    · intro alt hm other ho
      exact best _ (List.mem_filterMap.mpr ⟨alt,hm,ho⟩)
  · contradiction

end ThorFrontApply
