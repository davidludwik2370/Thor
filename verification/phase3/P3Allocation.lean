import P3AttrUses
import P3Stage

/- Inspect the unscheduled program. Optional folding cannot discharge a
   run-time obligation. Only proved guards may drop a branch here and
   #run enters the host, whose scratch space is not run-time allocation. -/
namespace Production.Standard.Attributes
open PartC Calls Packages
set_option autoImplicit false

-- In this first-order language a callback carries an address, never
-- an environment. The actuals are immutable facts at entry, not
-- assumptions about later reads of mutable bindings.
abbrev Job := String × Stage.Stack

inductive Effect where
  | operation (atUse : Site)
  | enter (atUse : Site) (key : Job)
  deriving DecidableEq

structure Analysis where
  stack : Stage.Stack := []
  facts : List (Site × Datum) := []
  effects : List Effect := []

def Analysis.note (s : Analysis) (k : Step) (effects : List Effect := []) : Analysis :=
  {s with stack := Stage.abstractStep s.stack k, effects := s.effects ++ effects}

def Analysis.assign (s : Analysis) (slot : Site) : Analysis :=
  let rest := s.facts.filter (·.1 != slot)
  let known := match s.stack with
    | some (.pointer addr)::_ => (slot, Datum.pointer addr)::rest
    | some (.flag b)::_ => (slot, Datum.flag b)::rest
    | some (.number n)::_ => (slot, Datum.number n)::rest
    | _ => rest
  {s with stack := s.stack.drop 1, facts := known}

def Analysis.join (a b : Analysis) : Analysis :=
  {stack := Stage.joinStack a.stack b.stack
   facts := a.facts.filter fun (p,v) => b.facts.lookup p == some v
   effects := a.effects ++ b.effects}

-- Preserve the entire scoped declaration as the cause, rather than
-- reporting the synthetic call to delete at the binding's name.
def created (p slot : Site) : List Step → Site
  | .free q owner true::_ => if q == slot && owner == slot then span slot p else p
  | _ => p

def Analysis.invoke (s : Analysis) (p : Site) (key : String) (arity : Nat) :=
  Effect.enter p (key,(s.stack.take arity).reverse)

def target (s : Analysis) (p : Site) (a : Arrow) : Effect :=
  match s.stack.drop a.inputs.length with
  | some (.pointer (some addr))::_ => s.invoke p addr.key a.inputs.length
  | _ => .operation p

mutual
  def visit (s : Analysis) (tail : List Step) : Step → Analysis
    | .read _ slot => {s with stack := s.facts.lookup slot :: s.stack}
    | .bind _ slot => s.assign slot
    | .gather p op =>
      let trace := match op with | .seal _ => [Effect.operation p] | _ => []
      s.note (.gather p op) trace
    | .series p op => s.note (.series p op) (if op.allocates then [.operation p] else [])
    | .format (.finish p n manual) => s.note (.format (.finish p n manual)) [.operation p]
    | .create p slot n => s.note (.create p slot n) [.operation (created p slot tail)]
    | .free p slot delayed => s.note (.free p slot delayed) [.operation p]
    | .call p key n => s.note (.call p key n) [s.invoke p key n]
    | .generic p key args => s.note (.generic p key args) [s.invoke p (instanceKey key args) args.length]
    | .indirect p a b => s.note (.indirect p a b) [target s p a]
    | .required _ _ false _ => {s with stack := none::s.stack}
    | .required _ _ true body | .retained _ body | .candidate _ _ _ _ body => inspectSteps s body
    | .short skip rhs =>
      let left := Stage.truth s.stack
      if left == some skip then s else
        let start := {s with stack := s.stack.drop 1}
        let b := inspectSteps start rhs
        let result := Stage.shortResult skip left (Stage.truth b.stack)
        {b with stack := result.map Datum.flag :: start.stack}
    | .branch _ yes no =>
      let start := {s with stack := s.stack.drop 1}
      match Stage.truth s.stack with
      | some true => inspectSteps start yes
      | some false => inspectSteps start no
      | none =>
        let entry := {start with effects := []}
        let out := (inspectSteps entry yes).join (inspectSteps entry no)
        {out with effects := s.effects ++ out.effects}
    | .loop _ test body | .again _ test body =>
      -- No value stored by an earlier iteration justifies removing an
      -- effect from a later one. Check the guard even on zero iterations.
      let t := inspectSteps {} test
      if Stage.truth t.stack == some false then
        {s with stack := [], effects := s.effects ++ t.effects}
      else {effects := s.effects ++ t.effects ++ (inspectSteps {} body).effects}
    | k => s.note k
  def inspectSteps (s : Analysis) : List Step → Analysis
    | [] => s
    | k::ks => inspectSteps (visit s ks k) ks
end

abbrev Graph := List (Job × List Effect)
-- A synthetic cleanup starts at the declaration's binder. Extend its
-- range to cover any prefix attached to that particular binder.
def located (ps : Policies) : Effect → Effect
  | .enter p key => .enter p key
  | .operation p =>
    let attr := ps.findSome? fun (slot,policy) =>
      if slot.1 == p.1 && slot.2.1 == p.2.1 then policy.start else none
    .operation ((attr.map (span · p)).getD p)

def summarize (fs : Calls.Package) (job : Job) : Option (List Effect) := do
  let f ← fs.lookup job.1
  guard (job.2.length == f.head.params.length)
  let facts := (f.head.params.zip job.2).filterMap fun ((_,b),value) =>
    value.map fun v => (b.atName,v)
  return (inspectSteps {facts} f.code).effects.map (located f.tags)

-- Build one layer of concrete calls at a time, sharing identical
-- specializations and arguments. If recursive calls keep changing
-- their facts, hand off to the remaining source semantics. Never
-- turn a partial exploration into an allocation error or a success.
def draw (fs : Calls.Package) : Nat → Graph → List Job → Option Graph
  | _,g,[] => some g
  | 0,_,_::_ => none
  | n+1,g,work => do
    let batch ← work.mapM fun job => do return (job,← summarize fs job)
    let all := batch ++ g
    let next := batch.flatMap fun (_,es) => es.filterMap fun
      | .enter _ dst => if (all.lookup dst).isNone then some dst else none
      | .operation _ => none
    draw fs n all next.eraseDups

abbrev PathsTo := List (Job × List Site)

def extend (g : Graph) (seen : PathsTo) : PathsTo :=
  seen.foldl (fun acc (name,path) =>
    ((g.lookup name).getD []).foldl (fun next item =>
      match item with
      | .operation _ => next
      | .enter p dst => if (next.lookup dst).isSome then next else next ++ [(dst,path ++ [p])]) acc) seen

def closure (g : Graph) : Nat → PathsTo → PathsTo
  | 0,seen => seen
  | n+1,seen =>
    let more := extend g seen
    if more.length == seen.length then seen else closure g n more

-- Validate closure independently of iteration count. Truncation and
-- missing callees cannot imply that the contract has been checked.
def closed (g : Graph) (seen : PathsTo) : Bool :=
  seen.all fun (name,_) => (g.lookup name).any fun es => es.all fun
    | .operation _ => true
    | .enter _ dst => (seen.lookup dst).isSome

def firstIssue (g : Graph) (seen : PathsTo) (root : Site) : Option Cause :=
  seen.findSome? fun (name,path) => (g.lookup name).bind fun es =>
    es.findSome? fun
      | .enter .. => none
      | .operation p => some ⟨"check","attr-no-alloc",p,root::path⟩

def examine (g : Graph) (key : Job) (root : Site) : Option (Option Cause) := do
  let seen := closure g g.length [(key,[])]
  guard ((seen.lookup key).isSome && closed g seen)
  return firstIssue g seen root

def allocationIssues (ps : Policies) (fs : Calls.Package) : Option (List Cause) := do
  if !ps.any (·.2.free.isSome) then return []
  let findings ← ps.mapM fun (p,a) => do
    let some marker := a.free | return []
    let targets := fs.filter (·.2.head.decl == p)
    if targets.isEmpty then return [Cause.mk "check" "attr-no-alloc" marker []]
    let issues ← targets.mapM fun (key,f) => do
      let start := (key,List.replicate f.head.params.length none)
      let effects ← draw fs (fs.length+1) [] [start]
      examine effects start f.head.extent
    return issues.filterMap id
  return findings.flatten

def enforce (pages : List Page) (paths : Paths) (r : Resolved) (fs : Calls.Package) :
    Option Calls.Package := do
  let ps := allTags pages fs
  if ps.isEmpty then return fs
  let uses ← errors pages paths r fs
  let issues := uses ++ (← allocationIssues ps fs)
  if issues.isEmpty then return fs
  guard ((fs.lookup "main").isSome)
  return fs.map fun (key,f) =>
    (key,if key == "main" then {f with errors := f.errors ++ issues} else f)

end Production.Standard.Attributes
