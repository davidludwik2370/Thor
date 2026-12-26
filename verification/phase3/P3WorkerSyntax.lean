import P3WorkerPlan

namespace Production.Standard.Workers
open PartC Calls
set_option autoImplicit false

def natural (x : Node) : Option Nat := do
  return (← Blocks.number (ThorFrontResolve.spelling x.text)).toNat

def lines (ns : List Node) := (split ";" ns).filter (!·.isEmpty)

-- Exclude language tokens, builtins, blank identifiers and shadowing.
def identifier (x : Node) :=
  x.id && x.text != "_" && !["import","package","proc","fn","for","in","if","else",
    "break","continue","return","switch","case","do","defer","or_return","or_else",
    "or_panic","foreign","typeid","where","using","distinct","struct","union","enum",
    "when","map","set","dynamic","or_break","or_continue","fallthrough","bit_set",
    "bit_field","matrix","cast","transmute","auto_cast","not_in","asm"].contains x.text

def procDecl (ns : List Node) : Option (Node × List Node × List (List Node)) := do
  let [name,l,r,kw,params,body] := ns | none
  guard ([l.text,r.text,kw.text,params.text,body.text] == [":",":","proc","(","{"])
  return (name,params.body,lines body.body)

-- A direct callback with a total pointwise action. Neither callback
-- captures any parent, performs I/O, nor touches an empty lane.
def callback (ns : List Node) : Option (String × Callback) := do
  let (fn,[arg,c,d,t],[[kw,i,mem,z,dots,len,group,body]]) ← procDecl ns | none
  guard (identifier fn && identifier arg && identifier i && i.text != arg.text)
  guard ([c.text,d.text,t.text] == [":","[","int"] && d.body.isEmpty)
  guard ([kw.text,mem.text,z.text,dots.text,len.text,group.text,body.text] ==
    ["for","in","0","..<","len","(","{"] && group.body.map Node.text == [arg.text])
  let [access] := lines body.body | none
  let cell := fun (src index : Node) => src.text == arg.text && index.text == "[" &&
      index.body.map Node.text == [i.text]
  let (p,action) ← match access with
    | [blank,eq,x,k] => do
      guard (blank.text == "_" && eq.text == "=" && cell x k)
      pure (span x.site k.site,Action.inspect)
    | [x,k,eq,y,j,plus,one] => do
      guard (cell x k && cell y j && eq.text == "=" && plus.text == "+" && one.text == "1")
      pure (span x.site k.site,Action.increment)
    | _ => none
  return (fn.text,⟨fn.site,p,action⟩)

structure Names where
  reserved : List String
  space : String
  functions : List (String × Callback)
  owner : Option String
  jobs : List (String × Nat) := []
  used : List String := []
  fmt : Bool

def Names.fresh (r : Names) (x : Node) := identifier x && !r.reserved.contains x.text

def startJob (r : Names) (fn group : Node) : Option (Call × Callback × String) := do
  let [x]::tail := arguments group.body | none
  guard (r.owner == some x.text)
  let (how,action) ← match fn.text,tail with
    | "read",[[a]] => pure (Call.read,a)
    | "write",[[a]] => pure (Call.write,a)
    | "spawn",[[a]] => pure (Call.spawn,a)
    | "write_range",[[lo],[hi],[a]] => do pure (.range ⟨← natural lo,← natural hi⟩,a)
    | "split_write",[[k],[a]] => do pure (.split (← natural k),a)
    | "partition",[[k],[a]] => do pure (.partition (← natural k),a)
    | _,_ => none
  return (how,← r.functions.lookup action.text,action.text)

def worker (r : Names) (nodes : List Node) : Option (Op × Names) := do
  let (binding,call) := match nodes with
    | x::c::eq::rest => if c.text == ":" && eq.text == "=" then (some x,rest) else (none,nodes)
    | _ => (none,nodes)
  let [key,dot,fn,group] := call | none
  guard (key.text == r.space && dot.text == "." && group.text == "(")
  let p := span key.site group.site
  let ns ← match binding with
    | none => pure r
    | some x => do guard (r.fresh x); pure {r with reserved := x.text::r.reserved}
  if fn.text == "wait" || fn.text == "join" then
    let [j] := group.body | none
    let k ← r.jobs.lookup j.text
    if fn.text == "wait" then
      guard binding.isNone
      return (.finish p k false,r)
    let some name := binding | none
    guard r.owner.isNone
    return (.finish p k true,{ns with owner := some name.text})
  let (c,f,name) ← startJob r fn group
  let ns := {ns with used := name::r.used}
  if let .partition _ := c then
    guard binding.isNone
    return (.submit p 0 c f,ns)
  let some j := binding | none
  let k := j.site.2.1
  return (.submit p k c f,{ns with jobs := (j.text,k)::ns.jobs, owner := if c == .spawn then none else r.owner})

def statement (r : Names) (row : List Node) : Option (Op × Names) := do
  if let [del,args] := row then
    let [x] := args.body | none
    guard (del.text == "delete" && args.text == "(" && r.owner == some x.text)
    return (.free (span del.site args.site),r)
  if let [f,dot,showFn,args] := row then
    if f.text == "fmt" then
      let [x,k] := args.body | none
      let [i] := k.body | none
      guard (r.fmt && dot.text == "." && showFn.text == "println" && args.text == "(" &&
        r.owner == some x.text && k.text == "[")
      return (.print (span x.site k.site) (← natural i),r)
  worker r row

-- A deferred release is tied to the owner at registration. No name is
-- ever rebound in this grammar. A fresh join therefore cannot validate
-- a previously scheduled release, even when the bytes did not move.
def retainedAtExit (op : Op) (before after : Names) : Bool :=
  match op with
  | .free _ => before.owner.isSome && before.owner == after.owner
  | .finish _ _ false => true
  | _ => false

def stream : Names → List Op → List (List Node) → Option (List Op × Names)
  | r,clean,[] => some (clean,r)
  | r,clean,row::rest => do
    let x::xs := row | none
    if x.text == "defer" then
      let (op,_) ← statement r xs
      let (ops,last) ← stream r (op::clean) rest
      guard (retainedAtExit op r last)
      return (ops,last)
    let (op,r') ← statement r row
    let (ops,last) ← stream r' clean rest
    return (op::ops,last)

def raw (path : String) (bytes : ThorInput.Bytes) : Option Program := do
  guard (!bytes.contains 47 && !bytes.contains 35)
  let pkg::imp::rest := lines (← tokens path bytes) | none
  guard (pkg.map Node.text == ["package","main"])
  let [kw,w,literal] := imp | none
  guard (kw.text == "import" && identifier w && literal.text == "\"thor:workers\"")
  let fmt := rest.head?.any fun row => row.map Node.text == ["import","\"core:fmt\""]
  let decls := if fmt then rest.drop 1 else rest
  let entries ← decls.dropLast.mapM callback
  let reserved := w.text :: entries.map Prod.fst
  guard reserved.Nodup
  let (name,[],first::rows) ← procDecl (← decls.getLast?) | none
  guard (name.text == "main")
  let [x,c,eq,mk,group] := first | none
  guard (identifier x && !reserved.contains x.text &&
    [c.text,eq.text,mk.text,group.text] == [":","=","make","("])
  let [[d,int],[n]] := arguments group.body | none
  guard (d.text == "[" && d.body.isEmpty && int.text == "int")
  let (ops,last) ← stream {reserved := x.text::reserved, space := w.text, functions := entries, owner := some x.text, fmt} [] rows
  guard (!entries.isEmpty && entries.all (fun e => last.used.contains e.1) &&
    fmt == ops.any (fun o => match o with | .print .. => true | _ => false))
  return ⟨← natural n,span mk.site group.site,ops⟩

def recognize (p : Platform) (i : Origins.Prepared) : Option Program := do
  guard (Reference.plain p i.command)
  let [e] := i.entries | none
  guard (e.name == "main.thor")
  let c := Packages.context p i
  guard (c.lib.installed.isSome && c.roots.lookup "thor" == c.lib.installed)
  let program ← raw (Origins.key e.dir e.name) e.raw
  guard (checked program)
  return program

end Production.Standard.Workers
