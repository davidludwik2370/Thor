import P3NumberSyntax

/- Direct numbers are values. The logical contents and backing allocation
   are separate. A single source-level copy acquires its own slot, while
   the result of an expression goes directly into its destination. -/
namespace Production.Standard.Numbers
open PartC Calls
set_option autoImplicit false

inductive Op where
  | read (atSite : Site) (binding : Binding)
  | acquire (atSite : Site) (binding : Binding)
  | release (atSite : Site) (binding : Binding)
  | output (atSite : Site) (line : String)
  deriving DecidableEq

def accesses (v : Value) := v.reads.map (fun r => Op.read r.1 r.2)

structure Frame where
  bindings : Env := []
  reserved : List String := ["Integer","Rational","basic","print","delete","main"]
  fresh : Nat := 1
  deferred : List (Site × String) := []
  output : Bool := false

def evaluateRight (f : Frame) (targetKind : Option Kind) (xs : List Node) : Option Value := do
  let expr ← expression xs
  let k ← targetKind <|> hint f.bindings expr
  let v ← eval f.bindings expr k
  guard (v.number.kind == k)
  return v

def Frame.add (f : Frame) (name : Node) (v : Value) (fixed scopedOwner : Bool) : List Op × Frame :=
  let binding : Binding := ⟨v.number,f.fresh,fixed⟩
  let deferred := if scopedOwner then (name.site,name.text)::f.deferred else f.deferred
  (accesses v ++ [.acquire name.site binding],
    {f with
      bindings := (name.text,binding)::f.bindings
      fresh := f.fresh+1
      reserved := name.text::f.reserved
      deferred := deferred})

def declare (f : Frame) (name : Node) (tail : List Node) (scopedOwner : Bool) :
    Option (List Op × Frame) := do
  guard (Workers.identifier name && !f.reserved.contains name.text)
  let (targetKind,op,terms) ← match tail with
    | first::rest =>
      if ["=",">"].contains first.text then pure (none,first,rest)
      else do
        let k ← Kind.read first.text
        let marker::xs := rest | none
        pure (some k,marker,xs)
    | [] => none
  guard (["=",">"].contains op.text)
  return f.add name (← evaluateRight f targetKind terms) (op.text == ">") scopedOwner

def drop (f : Frame) (p : Site) (name : String) : Option (List Op × Frame) := do
  let b ← f.bindings.lookup name
  return ([.release p b],{f with bindings := f.bindings.filter (·.1 != name)})

def deferDrop (f : Frame) (p : Site) (name : String) : Option (List Op × Frame) := do
  guard (f.bindings.lookup name).isSome
  return ([],{f with deferred := (p,name)::f.deferred})

structure Replacement where
  name : String
  site : Site
  old : Binding
  value : Value
  deriving DecidableEq

def prepare (f : Frame) (op : String) (lhs rhs : List Node) : Option Replacement := do
  let [name] := lhs | none
  let old ← f.bindings.lookup name.text
  guard (!old.fixed)
  let v ← evaluateRight f old.number.kind rhs
  if op == "=" then return ⟨name.text,name.site,old,v⟩
  let computed ← binary (String.ofList op.toList.dropLast) old.number v.number
  return ⟨name.text,name.site,old,⟨computed,(name.site,old)::v.reads⟩⟩

def Replacement.next (r : Replacement) (i : Nat) : Binding := ⟨r.value.number,i,r.old.fixed⟩

-- Materialize *every* RHS against one environment. Release previous
-- owners only after the final read, including self- and cross-assignment.
def replace (f : Frame) (rs : List Replacement) : List Op × Frame :=
  let new := rs.zipIdx f.fresh
  let before := new.flatMap fun (r,i) => accesses r.value ++ [.acquire r.site (r.next i)]
  let after := rs.map fun r => Op.release r.site r.old
  let installed := new.map fun (r,i) => (r.name,r.next i)
  let kept := f.bindings.filter (fun entry => !(rs.map Replacement.name).contains entry.1)
  (before ++ after,{f with bindings := installed ++ kept, fresh := f.fresh + rs.length})

def assignments (f : Frame) (row : List Node) : Option (List Op × Frame) := do
  let cut := row.findIdx fun n =>
    ["=","+=","-=","*=","/=","%=","%%=","&=","&~=","|=","~=","<<=",">>="].contains n.text
  let op ← row[cut]?
  let lhs := arguments (row.take cut)
  let rhs := arguments (row.drop (cut+1))
  guard (!lhs.isEmpty && lhs.length == rhs.length && (op.text == "=" || lhs.length == 1))
  let rs ← (lhs.zip rhs).mapM (fun (x,y) => prepare f op.text x y)
  guard (rs.map Replacement.name).Nodup
  return replace f rs

def printRow (f : Frame) (p : Site) (args : List Node) : Option (List Op × Frame) := do
  let vs ← (arguments args).mapM (evaluateRight f none)
  guard (!vs.isEmpty)
  let text := String.intercalate " " (vs.map fun v => v.number.display)
  return (vs.flatMap accesses ++ [.output p (text ++ "\n")],{f with output := true})

def statement (f : Frame) (row : List Node) : Option (List Op × Frame) := do
  if let [b,d,name,group] := row then
    if [b.text,d.text,name.text,group.text] == ["basic",".","print","("] then
      return ← printRow f (span b.site group.site) group.body
  if let [del,group] := row then
    if del.text == "delete" && group.text == "(" then
      let [name] := group.body | none
      return ← drop f (span del.site group.site) name.text
  if let [kw,del,group] := row then
    if [kw.text,del.text,group.text] == ["defer","delete","("] then
      let [name] := group.body | none
      return ← deferDrop f (span del.site group.site) name.text
  if let name::colon::tail := row then
    if colon.text == ":" then return ← declare f name tail false
    if let sep::rest := tail then
      if colon.text == "~" && sep.text == ":" then return ← declare f name rest true
  assignments f row

def stream (f : Frame) : List (List Node) → Option (List Op)
  | [] => do
    guard f.output
    let (ops,last) ← f.deferred.foldlM (fun (acc,state) (site,key) => do
      let (release,next) ← drop state site key
      pure (acc ++ release,next)) ([],f)
    guard last.bindings.isEmpty
    return ops
  | row::tail => do
    let (ops,next) ← statement f row
    return ops ++ (← stream next tail)

def raw (path : String) (bytes : ThorInput.Bytes) : Option (List Op) := do
  let [pkg,imp,decl] := Workers.lines (← tokens path bytes) | none
  guard (pkg.map Node.text == ["package","main"] && imp.map Node.text == ["import","\"thor:basic\""])
  let (main,[],rows) ← Workers.procDecl decl | none
  guard (main.text == "main")
  stream {} rows

def recognize (p : Platform) (i : Origins.Prepared) : Option (List Op) := do
  guard (Reference.plain p i.command)
  let [e] := i.entries | none
  guard (e.name == "main.thor")
  let c := Packages.context p i
  guard (c.lib.installed.isSome && c.roots.lookup "thor" == c.lib.installed)
  raw (Origins.key e.dir e.name) e.raw

end Production.Standard.Numbers
