import P3GeneralMixedHeaders

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- A result goes to the indicated declaration exactly once. A view
-- retains every possible source listed in the promise. An owner
-- has no parent and must carry its own release authority.
structure Recipient where
  key : Site
  parents : Option (List Caller.Use)
  deriving DecidableEq

inductive Publication where
  | view (key : Site) (sources : List Caller.Use)
  | flag (key call : Site)
  | owner (key : Site)
  | bundle (slots : List Recipient)
  deriving DecidableEq

structure Actual where
  use : Caller.Use
  contract : Contracts.Demand
  deriving DecidableEq

def Actual.linear (x : Actual) : Bool :=
  x.contract.clause.kind == .consume || x.contract.clause.kind == .take

inductive Operand where
  | slice (x : Actual)
  | literal (value : Bool)
  | bound (key : Site)
  deriving DecidableEq

def Operand.storage : Operand → Option Actual
  | .slice x => some x
  | _ => none

structure Invocation where
  site : Site
  target : Callee
  args : List Operand
  print : Option Site
  bound : Option Publication
  deriving DecidableEq

def sourceOf (xs : List Actual) (c : Contracts.Component) : Option Caller.Use := do
  let [x] := xs.filter (fun a => a.contract.input == c) | none
  guard (!x.linear)
  return x.use

def attachment (xs : List Actual) (returns : List Contracts.Promise)
    (key : Site) : Option Publication := do
  let [r] := returns | none
  match r.origin with
  | .owned => return .owner key
  | .view cs =>
    guard (!cs.isEmpty && decide cs.Nodup)
    return .view key (← cs.mapM (sourceOf xs))

def parseOperand (s : Caller.Scope) (spec : Contracts.Summary)
    (f : Linking.Formal Ground) (ts : Surface.Terms) : Option Operand := do
  let [x] := ts | none
  let ds := spec.demands.filter (fun d => d.input.binder == f.binder)
  match Replay.tag f.param.type with
  | some 1 =>
    guard ds.isEmpty
    match ← Caller.flag s x with
    | .const b => return .literal b
    | .value k => return .bound k
  | some 2 =>
    let [d] := ds | none
    guard (d.destination.isNone && [.read,.write,.consume,.take].contains d.clause.kind)
    return .slice ⟨⟨← s.find x .slice,x.site⟩,d⟩
  | _ => none

-- Only a named Boolean result may decide a conditional transfer.
-- Passing or printing a Boolean is distinct from consuming an owner.
def destination (spec : Contracts.Summary) (inputs : List Actual)
    (results : List (General.Result Ground)) (atCall : Site)
    (key output : Option Site) : Option (Option Publication) := do
  let guards := spec.demands.filterMap (·.clause.test)
  match key,output,results with
  | none,none,[] =>
    guard (guards.isEmpty && spec.returns.isEmpty)
    pure none
  | none,some _,[r] =>
    guard (guards.isEmpty && spec.returns.isEmpty &&
      (Replay.tag r.type == some 0 || Replay.tag r.type == some 1))
    pure none
  | some k,none,[r] =>
    if Replay.tag r.type == some 1 then
      guard (spec.returns.isEmpty && guards.all fun c => r.binder.any fun b => b.1 == c.name)
      return some (.flag k atCall)
    guard (guards.isEmpty && Replay.tag r.type == some 2)
    return some (← attachment inputs spec.returns k)
  | _,_,_ => none

def invokeAt (lib : Library) (s : Caller.Scope) (terms : Surface.Terms)
    (output : Option Site) (key : Option Site := none) : Option Invocation := do
  let [name,group] := terms | none
  guard (name.id && group.text == "(" && (s.locals.lookup name.text).isNone)
  let u ← lib.declarations.lookup name.text
  let head := u.sig.head
  let spec ← u.summary
  let xs := Standard.Calls.arguments group.body
  guard (xs.length == head.inputs.length && (head.inputs.map (·.binder)).Nodup)
  let inputs ← (head.inputs.zip xs).mapM fun (f,ts) => parseOperand s spec f ts
  let storage := inputs.filterMap Operand.storage
  guard (spec.demands.length == storage.length)
  let site ← Standard.Calls.region terms
  let dest ← destination spec storage head.outputs site key output
  return ⟨site,head.key,inputs,output,dest⟩

def unshadowed (lib : Library) (s : Caller.Scope) :=
  s.locals.all fun p => (lib.declarations.lookup p.1).isNone &&
    !["delete","make","len","fmt","append","true","false"].contains p.1

def bindCall (lib : Library) (s : Caller.Scope) (line : Surface.Terms) :
    Option (Invocation × Caller.Scope) := do
  let [x,colon,eq,name,args] := line | none
  guard (colon.text == ":" && eq.text == "=")
  let call ← invokeAt lib s [name,args] none (some x.site)
  let kind : Caller.TypeOf := match call.bound with
    | some (.flag ..) => .flag
    | _ => .slice
  let t ← s.declare x kind
  guard (unshadowed lib t)
  return (call,t)

def application (lib : Library) (s : Caller.Scope) (line : Surface.Terms) : Option Invocation := do
  if let [ns,dot,fn,args] := line then
    guard (s.fmt && ns.text == "fmt" && dot.text == "." && fn.text == "println" &&
      args.text == "(" && (s.locals.lookup "fmt").isNone)
    return ← invokeAt lib s args.body (some (← Standard.Calls.region line))
  invokeAt lib s line none

-- The existing table instruction can read either kind of header.
-- Bounds refer to the current logical length, not allocated capacity.
def listIndex (s : Caller.Scope) (line : Surface.Terms) : Option (Caller.Stmt × Caller.Scope) := do
  let [x,colon,eq,ys,ix] := line | none
  guard (colon.text == ":" && eq.text == "=")
  let parent ← s.find ys .list
  return (.index (Standard.Calls.span ys.site ix.site) x.site parent
    (← Caller.indexOf ix),← s.declare x .slice)

inductive Instruction where
  | act (stmt : Caller.Stmt)
  | call (atCall : Invocation)
  | choose (neg : Bool) (cond : Caller.Condition) (yes no : List Instruction)

-- An additional call syntax shares the caller's lexical scope and
-- both branch parsers. Resolution never gets to see runtime arguments.
abbrev ReadCall := Caller.Scope → Surface.Terms → Option (Invocation × Caller.Scope)

def parseWith (lib : Library) (other : ReadCall) : Nat → Caller.Scope → List Surface.Terms → Option (List Instruction)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | fuel+1,s,line::rest => do
    let first::tail := line | none
    if first.text == "if" then
      let test := tail.takeWhile (·.text != "{")
      let yes::after := tail.drop test.length | none
      let neg := test.head?.any (·.text == "!")
      let terms := if neg then test.drop 1 else test
      let (before,cond) ← match invokeAt lib s terms none (some first.site) with
        | some call => do
          let some (.flag k _) := call.bound | none
          pure ([Instruction.call call],Caller.Condition.flag (.value k))
        | none => do
          let (_,cond) ← Caller.condition s test
          pure ([],cond)
      let no ← match after with
        | [] => some []
        | [kw,block] => do
          guard (kw.text == "else" && block.text == "{")
          parseWith lib other fuel s (Contracts.Rows.lines block.body)
        | _ => none
      let body ← parseWith lib other fuel s (Contracts.Rows.lines yes.body)
      return before ++ .choose neg cond body no :: (← parseWith lib other fuel s rest)
    if let some (call,t) := other s line <|> bindCall lib s line then
      return .call call :: (← parseWith lib other fuel t rest)
    if let some call := application lib s line then
      return .call call :: (← parseWith lib other fuel s rest)
    let (cmd,t) ← listIndex s line <|> Caller.statement s line
    guard (unshadowed lib t)
    return .act cmd :: (← parseWith lib other fuel t rest)

def parse (lib : Library) := parseWith lib (fun _ _ => none)

end Production.Standard.General.History.SourcePlace.Calls.Mixed
