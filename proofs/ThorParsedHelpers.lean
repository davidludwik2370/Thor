import ThorParsedCompute
namespace ThorParsedHelpers
open ThorSemanticSites
open ThorFrontResolve (edge ids)
open ThorParsedCompute
open ThorParsedLibrary
open ThorParsedConstant (int result)
open ThorParsedAllocation (valid material)
open ThorStageSnapshot (Frozen)
open ThorHelperEffects (Step)
open ThorInput (word Bytes)
set_option maxRecDepth 12000
set_option maxHeartbeats 3100000

-- The packaged thor:basic interface is external. Require the import
-- path as well as the active alias. A local receiver is never an import.
def basic (u : File) (obj : Nat) : Bool :=
  let alias := name u obj
  let imports := u.w.filter fun r => r.kind == "Import" &&
    (r.name == alias || (r.name == "" && alias == "basic"))
  builtin u obj alias && alias != "_" && alias != "" &&
    match imports with
    | [r] => (r.wire.roles.lookup "path").any fun p =>
      (u.bytes.drop p.1).take (p.2-p.1) == word "\"thor:basic\""
    | _ => false

def mapped (u : File) (i : Nat) : Option Job := do
  let selector ← edge u.l i "callee"
  guard (kind u selector == "Selector" && op u selector == "." &&
    name u (← edge u.l selector "field") == "pmap" && basic u (← edge u.l selector "expr"))
  let (xs,cb,workers) ← match ← group u i "args" with
    | [a,b,c] => do
      guard (kind u c == "FieldValue" && name u (← edge u.l c "field") == "workers")
      pure (a,b,← number u (← edge u.l c "value"))
    | [a,b] => some (a,b,(0:Int))
    | _ => none
  let .lit v ← ThorParsedTerms.slice u xs | none
  guard (kind u cb == "Ident")
  let (decl,k) ← target u cb
  guard (ids u.l decl == [k] && kind u decl == "Declaration" &&
    !(u.arena.1.1.input.mutableRows.contains decl))
  let [p] ← group u decl "values" | none
  guard (kind u p == "Procedure")
  let ([(x,t)],expr,out) ← ThorParsedTerms.singleResult u p | none
  guard (t == int && out == int)
  let fn ← read u (some x) u.w.length expr
  guard (result fn == int)
  return .map workers (← v.data.mapM fun a => integerAt x a fn)

def select (u : File) (i : Nat) : Option Job :=
  match kind u i with
  | "Interpolation" => formatted u i
  | "Comprehension" => build u i
  | "Call" => mapped u i
  | "Binary" => arithmetic u i
  | _ => none

def parse (raw : Bytes) (i : Nat) : Option Job := do
  let u ← openFile "main.thor" raw
  select u i

def resultOf (r : Resources) : Step Trace ThorHelperCode.Data → Step Trace Frozen
  | .leave e s => .leave e s
  | .diverge s => .diverge s
  | .ok s v => match store r v with
    | some f => .ok s f
    | none => .leave (ThorHelperEffects.failureCode 5) s

def run (native : Bool) (r : Resources) (raw : Bytes) (i : Nat) :=
  if r.word != 4 && r.word != 8 then none else
  (parse raw i).map fun j => resultOf r (invoke native runtime r j [])

theorem generated (r raw i) : run true r raw i = run false r raw i := by
  simp only [run,same]

theorem owned {r raw i xs v}
    (got : run true r raw i = some (.ok xs v)) {s} (before : valid s) :
    run false r raw i = some (.ok xs v) ∧ r.result.count = v.data.length ∧
    r.result.failed = false ∧ v.data.length * required r v ≤ r.limit ∧
    ∃ data t, material false s v = some (data,t) ∧ material true s v = some (data,t) ∧
      valid t ∧ t.issued.length = s.issued.length + ThorStageSnapshot.count v.shape := by
  refine ⟨by rw [← generated]; exact got,?_⟩
  unfold run at got
  split at got
  · contradiction
  obtain ⟨j,_,out⟩ := Option.map_eq_some_iff.mp got
  cases x : invoke true runtime r j [] with
  | ok trace a =>
    rw [x,resultOf] at out
    cases y : store r a with
    | none => rw [y] at out; contradiction
    | some f =>
      rw [y] at out
      cases out
      obtain ⟨_,good,_,room,ok,len⟩ := publication y
      obtain ⟨data,t,p,q,h,l,_⟩ := ThorParsedAllocation.backing before good
      exact ⟨len,ok,room,data,t,p,q,h,l⟩
  | _ => rw [x] at out; contradiction
end ThorParsedHelpers
