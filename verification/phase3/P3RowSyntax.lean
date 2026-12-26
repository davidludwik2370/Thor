import P3Containers

/- The row checker reads two independent things. A signature and its
   annotation set the obligations. Only the parameters and statements,
   never the annotation, determine the possible exits. -/
namespace Production.Standard.Contracts.Rows
open PartC Calls Containers
set_option autoImplicit false

abbrev Names := List (String × Site)
structure Environment where
  storage : List Component
  flags : Names
  returning : Option String

def Environment.fresh (e : Environment) (x : Node) :=
  x.id && (lookup e.storage x.text).isNone && (e.flags.lookup x.text).isNone &&
  e.returning != some x.text && !["append","in","return","if","for","defer"].contains x.text

def Environment.resolve (e : Environment) (name : Node) (shape : Contracts.Shape) :
    Option Site := do
  let found ← lookup e.storage name.text
  guard (found.shape == shape)
  return found.binder

-- Boolean inputs, intermediate Boolean bindings and the count returned
-- by appending a single element. The comparison is part of the program.
inductive Test where
  | literal (value : Bool)
  | localFlag (binder : Site)
  | neg (x : Test)
  | short (skip : Bool) (left right : Test)
  | appended (atCall target input : Site) (expectOne : Bool)
  deriving DecidableEq

inductive Command where
  | write (atWrite target input : Site)
  | each (atLoop atDelete input : Site)
  | release (atDelete input : Site) (deferred : Bool)
  | save (binder : Site) (test : Test)
  | branch (atIf : Site) (test : Test) (yes no : List Command)
  | leave (atReturn : Site) (result : Option Test)

def appendTest (e : Environment) (ns : List Node) : Option Test := do
  let (fn,args,op,lit) ← match ns with
    | [a,b,c,d] =>
      if a.text == "append" then some (a,b,c,d) else some (c,d,b,a)
    | _ => none
  guard (fn.text == "append" && args.text == "(" && ["==","!="].contains op.text &&
    ["0","1"].contains lit.text)
  let [[dst],[src]] := arguments args.body | none
  return .appended (span fn.site args.site) (← e.resolve dst .list) (← e.resolve src .flat)
    ((op.text == "==") == (lit.text == "1"))

def test (e : Environment) : Nat → List Node → Option Test
  | 0,_ => none
  | n+1,ns => do
    for (op,skip) in [("||",true),("&&",false)] do
      let xs := split op ns
      if xs.length > 1 then
        let a::rest ← xs.mapM (test e n) | none
        return rest.foldl (Test.short skip) a
    match ns with
    | [x] =>
      if x.text == "(" then return ← test e n x.body
      if x.text == "true" || x.text == "false" then return .literal (x.text == "true")
      return .localFlag (← e.flags.lookup x.text)
    | op::more =>
      if op.text == "!" then
        guard (more.all fun x => !["==","!="].contains x.text)
        return .neg (← test e n more)
      appendTest e ns
    | _ => none

def lines (ns : List Node) := (split ";" ns).filter (!·.isEmpty)

def deletion (ns : List Node) : Option (Site × Node × Bool) := do
  let (args,later) := if ns.head?.any (·.text == "defer") then (ns.drop 1,true) else (ns,false)
  let [del,group] := args | none
  guard (del.text == "delete" && group.text == "(")
  let [name] := group.body | none
  return (span del.site group.site,name,later)

-- A complete traversal visits every occurrence of a row once. A defer
-- in its body executes at the end of that iteration. A partial loop or
-- an early break cannot justify this instruction.
def traversal (e : Environment) (ns : List Node) : Option Command := do
  let [kw,name,within,source,b] := ns | none
  guard (kw.text == "for" && e.fresh name && within.text == "in" && b.text == "{")
  let [line] := lines b.body | none
  let (atDelete,item,_) ← deletion line
  guard (item.text == name.text)
  return .each (← region ns) atDelete (← e.resolve source .rows)

def simple (e : Environment) (fuel : Nat) (ns : List Node) : Option (Command × Environment) := do
  let x::tail := ns | none
  let p ← region ns
  if x.text == "for" then return (← traversal e ns,e)
  if x.text == "return" then
    if e.returning.isSome then return (.leave p (some (← test e fuel tail)),e)
    guard tail.isEmpty
    return (.leave p none,e)
  if let some (site,name,later) := deletion ns then
    return (.release site (← e.resolve name .rows) later,e)
  if let [ptr,eq,value] := tail then
    if ptr.text == "^" && eq.text == "=" then
      return (.write p (← e.resolve x .emptySlot) (← e.resolve value .flat),e)
  let colon::eq::rhs := tail | none
  guard (colon.text == ":" && ["=",">"].contains eq.text && e.fresh x)
  return (.save x.site (← test e fuel rhs),{e with flags := (x.text,x.site)::e.flags})

def body : Nat → Environment → List (List Node) → Option (List Command)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,e,row::rest => do
    let first::tail := row | none
    if first.text == "if" then
      let cond := tail.takeWhile (·.text != "{")
      let yes::after := tail.drop cond.length | none
      let no ← match after with
        | [] => some []
        | [kw,b] => do
          guard (kw.text == "else" && b.text == "{")
          body n e (lines b.body)
        | _ => none
      let stmt := Command.branch (← region row) (← test e n cond) (← body n e (lines yes.body)) no
      return stmt :: (← body n e rest)
    let (stmt,env) ← simple e n row
    return stmt :: (← body n env rest)

structure Procedure where
  env : Environment
  parameters : List String
  obligations : List Demand
  code : List Command
  atContract : Site
  weight : Nat

def read (weight : Nat) (d : Packages.Decl) : Option Procedure := do
  let ann ← d.clauses
  let declared ← signature d
  let _::args::_ := d.rhs | none
  let formals := arguments args.body
  let named ← formals.mapM field
  let mut flags := []
  for p in formals do
    if let [name,_,ty] := p then
      if ty.text == "bool" then flags := (name.text,name.site)::flags
      else return ← none
  let env : Environment := ⟨named.filterMap Prod.snd,flags,d.outcome⟩
  guard (!declared.demands.isEmpty && declared.demands.all fun v =>
    match v.clause.kind with
    | .take => v.destination.isSome
    | .drain | .consume => v.input.shape == .rows
    | _ => false)
  let block ← d.rhs.getLast?
  return ⟨env,named.map Prod.fst,declared.demands,← body weight env (lines block.body),ann.site,weight⟩

end Production.Standard.Contracts.Rows
