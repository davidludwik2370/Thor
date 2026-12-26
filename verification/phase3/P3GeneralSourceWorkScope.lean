import P3GeneralSourceWorkLanes
import P3GeneralSourcePrerequisites

/- Job names are lexical. A shallow alias denotes the original submission,
   never a second launch. Deferral keeps its lexical key until scope exit.
   Ordinary arguments and recovered owners remain ordinary local values. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Callee Site)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

structure Ticket where
  atLaunch : Callee
  payload : Ground
  moved : Bool

structure Scope where
  env : Lexical
  jobs : List (Callee × Ticket) := []

inductive Line (c : Body.Context) where
  | start (dst : Option Callee) (r : Request c) (args : Control.Project Item)
  | complete (p : Site) (key : Callee) (dst : Option Callee)

variable {c : Body.Context}

def ticket (c : Body.Context) (bs : Lexical) (q : Scope) (t : Tree) : Option Ticket := do
  let .inr e ← binding c.src c.answers c.unit (Opt.ungroup t) bs.frames | none
  q.jobs.lookup (e.site,c.head.key.2)

def argumentGraph (r : Request c) : Option (Control.Project Item) := do
  let xs := r.written.filterMap id
  guard (xs.all fun x => x.tests.all (·.value))
  let rs ← Initial.graph c.src c.answers c.cmd (xs.flatMap (·.targets))
  guard (Views.valid rs)
  return Body.executableBody rs c.head.key

def call (c : Body.Context) (bs : Lexical) (q : Scope) (t : Tree) (dst : Option Callee) :
    Option (Line c × Scope) := do
  let name ← Service.memberName c bs t .workers
  if name == "wait" || name == "join" then
    let [id] := (← Service.associate c.unit t ["j"]).args | none
    let j ← ticket c bs q id
    guard ((name == "join") == j.moved && j.moved == dst.isSome)
    let after := match dst with
      | none => q
      | some k =>
        let ts := [(k,j.payload)]
        {q with env := {q.env with types := ts ++ q.env.types,definitions := withInputs ts q.env.definitions}}
    return (.complete (site c.unit t) j.atLaunch dst,after)
  let r ← request c bs t
  guard ((r.op == .partition) == dst.isNone)
  let ctx ← argumentGraph r
  let after := match dst with
    | none => q
    | some k => {q with jobs := (k,⟨k,r.payload,r.op == .spawn⟩)::q.jobs}
  return (.start dst r ctx,after)

def statement (c : Body.Context) (bs : Lexical) (q : Scope) (t : Tree) :
    Option (Option (Line c) × Scope) := do
  if (header t).kind == "Declaration" then
    guard (variableGroup t && !(details t).promoted && ((header t).wire.roles.lookup "type").isNone)
    let [n] ← localNames c.unit t | none
    guard (n.name != "_" && (← Body.markers c t [n]).isEmpty)
    let [rhs] ← group t "values" | none
    let k := (n.site,c.head.key.2)
    if let some j := ticket c bs q rhs then
      return (none,{q with jobs := (k,j)::q.jobs})
    let (cmd,after) ← call c bs q (Opt.ungroup rhs) (some k)
    return (some cmd,after)
  guard ((header t).kind == "ExpressionStatement")
  let (cmd,after) ← call c bs q (← child t "expr") none
  return (some cmd,after)

-- Straight-line scopes have one normal exit. Keep deferred operations
-- in reverse source order. Other control constructs need the enclosing
-- control judgment and receive no fall-through meaning here.
def blockAt (c : Body.Context) (env : Lexical) (t : Tree) : Option (List (Line c)) := do
  let b ← Raw.block c.unit c.head.key.2 t
  let sel ← Local.passes c.src c.answers c.unit env c.head.key.2 b
  let mut now := []
  let mut later := []
  let mut q : Scope := ⟨env,[]⟩
  let mut ended := false
  for i in [:b.order.length] do
    let some x := b.order[i]? | none
    if ← Catalog.active sel.checking x.path then
      let (line,frame) ← cursor b sel.collecting sel.checking i
      guard (Catalog.visible frame).isSome
      if (header line).kind == "When" then continue
      guard (!ended)
      if (header line).kind == "Return" then
        guard (c.head.outputs.isEmpty && (← group line "values").isEmpty)
        ended := true
        continue
      let delayed := (header line).kind == "Defer"
      let stmt ← if delayed then child line "stmt" else some line
      if delayed then guard ((header stmt).kind == "ExpressionStatement")
      let bs := push c.src c.answers c.unit b q.env frame
      let (cmd,after) ← statement c {bs with deferred := delayed} q stmt
      q := after
      if let some v := cmd then
        if delayed then later := v::later else now := v::now
  return now.reverse ++ later

def procedure (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (p : Site) :
    Option (Σ c : Body.Context, List (Line c)) := do
  let d ← declared s a p
  let h ← Types.signature s a p
  guard (!h.pureFn && h.outputs.isEmpty && h.convention == "odin")
  let (_,t) ← d.routine
  let frame ← procedureFrame d.unit d.value
  let params := h.inputs.map (fun f => ((f.binder,h.key.2),f.param.type))
  let env := {outermost s a with frames := [frame],types := params,definitions := formals s a p params}
  let c : Body.Context := ⟨s,a,cmd,d.unit,h⟩
  return ⟨c,← blockAt c env t⟩

abbrev Locals := Equations.Layout.Activation Item
abbrev Handles := List (Callee × Nat)

def scope (out : Locals → Program) : List (Line c) → Locals → Handles → Program
  | [],env,_ => out env
  | .start dst r ctx :: rest,env,ids =>
    submit r ctx env fun token =>
      match dst,token with
      | none,none => scope out rest env ids
      | some k,some job => scope out rest env ((k,job)::ids)
      | _,_ => .gap r.site
  | .complete p k dst :: rest,env,ids =>
    match ids.lookup k with
    | none => .gap p
    | some job => .synchronize p job dst.isSome fun result =>
      match dst,result with
      | none,none => scope out rest env ids
      | some key,some x =>
        scope out rest {env with locals := (slot key false env.serial,x)::env.locals} ids
      | _,_ => .gap p

theorem completion {env : Locals} {ids : Handles} {k job} (has : ids.lookup k = some job)
    (out : Locals → Program) (p : Site) (rest : List (Line c)) :
    scope out (.complete p k none :: rest) env ids = .synchronize p job false (fun
      | none => scope out rest env ids
      | some _ => .gap p) := by
  simp only [scope,has,Option.isSome]
  congr 1
  funext x
  cases x <;> rfl

end Production.Standard.General.Source.Raw.Work
