import P3Policy
import P3MapMachine

namespace Production.Standard.Stage
open PartC Calls
set_option autoImplicit false

-- Each transition consumes one distinct original request. Re-entering a
-- normal procedure at runtime does not request another host evaluation.
inductive Schedule where
  | ready (fs : Calls.Package)
  | reject (why : Cause)
  | compute (fs : Calls.Package) (r : Request) (next : Datum → Schedule)

def choose (fs : Calls.Package) (pending : List Request) : Option (Request × Effects) :=
  pending.findSome? fun r =>
    let e := analyze fs r
    if e.pending then none else some (r,e)

def arrange (src : Calls.Package) : Nat → Values → Schedule
  | n,done =>
    let (fs,todo) := prepare src done
    match todo with
    | [] => .ready fs
    | r::_ =>
      match choose fs todo with
      | none => .reject ⟨"comptime","cyclic-demand",r.id.2,[]⟩
      | some (next,e) =>
        match e.stopped with
        | some c => .reject c
        | none =>
          match n with
          | 0 => .reject ⟨"comptime","cyclic-demand",next.id.2,[]⟩
          | k+1 => .compute fs next (fun value => arrange src k ((next.id,value)::done))

def schedule (fs : Calls.Package) : Schedule :=
  if (locations fs).isEmpty then .ready fs else arrange fs (locations fs).length []

def start (fs : Calls.Package) (r : Request) : Flow.Config (machine fs) :=
  (⟨Literal.initial,1⟩,⟨{scopes := [⟨r.body,[]⟩], cells := []},[]⟩)

-- A plain result must survive the ordinary, type-specific call decoder.
-- Its lifetime and identity cannot depend on host scratch storage.
def restore (ty : Ty) (vs : List Value) : Option Datum := do
  guard ty.plain
  let [v] := vs | none
  guard v.references.isEmpty
  decode ty v

def plan (finish : Calls.Package → Flow.Runtime) : Schedule → Flow.Plan
  | .ready fs => .accept (finish fs)
  | .reject why => .reject why []
  | .compute fs r next =>
    .demand .value r.id.2 (Flow.work (start fs r)) fun vs _ =>
      match restore r.ty vs with
      | none => .reject ⟨"comptime","host-result-type",r.id.2,[]⟩ []
      | some x => plan finish (next x)

-- A finite witness is separate from schedule and plan. A successful
-- witness records every host result in order, even for nested requests.
structure Witness where
  code : Calls.Package
  values : Values := []
  events : List Effect := []

def replay (steps : Nat) : Schedule → Option Witness
  | .reject _ => none
  | .ready fs => some ⟨fs,[],[]⟩
  | .compute fs r next => do
    let result ← Flow.finish steps (start fs r)
    let vs ← Host.answer .value result.result
    let x ← restore r.ty vs
    let tail ← replay steps (next x)
    return ⟨tail.code,(r.id,x)::tail.values,result.output ++ tail.events⟩

theorem delivers {steps s witness} (ran : replay steps s = some witness)
    (finish : Calls.Package → Flow.Runtime) (w es) :
    Flow.resolve w es (plan finish s) =
      some (.valid (Flow.runtime (finish witness.code) (es ++ witness.events))) := by
  induction s generalizing witness es with
  | reject => contradiction
  | ready =>
    rw [replay] at ran
    cases ran
    simp [plan,Flow.resolve]
  | compute fs r next ih =>
    simp only [replay,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ran
    obtain ⟨result,ran,vs,answer,x,decoded,tail,rest,rfl⟩ := ran
    rw [plan,Flow.answered ran answer]
    simp only [decoded,ih x rest,List.append_assoc]

theorem noRetry {fs r next why shared es}
    (failed : Host.Process.result (Flow.work (start fs r)) = some ⟨es,why,shared⟩)
    (no : Host.answer .value why = none) (finish w prior) :
    Flow.resolve w prior (plan finish (.compute fs r next)) =
      some (Flow.badJob r.id.2 why) := by
  rw [plan,Flow.resolve,failed]
  simp only [no]

theorem decoded {t vs d} (valid : restore t vs = some d) :
    t.plain ∧ ∃ v, vs = [v] ∧ v.references = [] ∧ decode t v = some d := by
  cases vs with
  | nil => simp [restore,guard] at valid
  | cons v rest =>
    cases rest with
    | nil =>
      simp [restore,guard,Option.bind_eq_some_iff] at valid
      exact ⟨valid.1,v,rfl,valid.2⟩
    | cons => simp [restore,guard] at valid

end Production.Standard.Stage

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

def plan (fs : Package) : Flow.Plan :=
  match fs.flatMap (fun f => f.2.errors) with
  | [] => Stage.plan Mapping.runtime (Stage.schedule fs)
  | first::rest => .reject first rest

def extend (remaining : Flow.Source) : Flow.Source := fun p i =>
  match recognize p i with
  | some fs => plan fs
  | none => remaining p i

end Production.Standard.Calls
