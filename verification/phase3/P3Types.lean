import P3Choice
import P3Library

/- Source-level type identity and inference. Scalar representations follow
   the native 64-bit profiles of the call interpreter. Record offsets follow
   declaration order and alignment. The ordered list of names visible in
   the current file is distinct from the catalogue of canonical types. -/
namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

abbrev Types := List (String × Ty)
structure Catalogue where
  names : Types := []
  records : List Shape := []
  constants : Choice.Constants := []
  odinBounds : Bool := false
  source : ThorInput.Bytes := []
  services : Library.Scope := []

def Port.type : Port → Ty
  | .info d => .info d
  | .int => .int | .bool => .bool | .slice => .slice | .formal k => .formal k
def Ty.port : Ty → Option Port
  | .info d => some (.info d)
  | .int => some .int | .bool => some .bool | .slice => some .slice
  | .formal k => some (.formal k)
  | _ => none
def Port.bound : Port → Bool | .formal _ => false | _ => true
def Arrow.bound (a : Arrow) := a.inputs.all Port.bound && a.result.all Port.bound
def Ty.concrete : Ty → Bool | .formal _ => false | .callback a => a.bound | _ => true
def Ty.plain : Ty → Bool | .table _ | .zipped _ | .info _ | .slice | .callback _ | .formal _ => false | _ => true

-- Pure callable types lose their static promise when converted to a
-- plain proc. An erased value cannot recover it by a second conversion.
def Arrow.accepts (dest src : Arrow) :=
  (!dest.pureFn || src.pureFn) && dest.inputs == src.inputs && dest.result == src.result

def Port.value : Port → Port | .info d => .info d.value | t => t
def Ty.value : Ty → Ty | .info d => .info d.value | t => t
def Ty.capture : Ty → Option (Bool × Capture)
  | .info (.supplied locked what) => some (locked,what)
  | _ => none
def Arrow.abi (a : Arrow) := Arrow.name
  {a with pureFn := false, inputs := a.inputs.map Port.value, result := a.result.map Port.value}
def Ty.native : Ty → String | .callback a => a.abi | t => t.value.name
def Ty.callable : Ty → Bool | .callback _ => true | _ => false
def Ty.width : Ty → Nat
  | .info d => if d.value == .position then 40 else 16
  | .int | .callback _ => 8 | .bool => 1 | .slice => 16
  | .table .growing => 40 | .table _ => 32
  | .zipped fs => (1+fs.length)*8
  | .record s => s.layout.width | .formal _ => 0
def Ty.alignment : Ty → Nat
  | .info _ => 8
  | .int | .slice | .callback _ => 8 | .bool => 1
  | .table _ | .zipped _ => 8
  | .record s => s.layout.alignment | .formal _ => 0
def Ty.bools : Ty → List Nat
  | .record s => s.boolBytes | .bool => [0] | _ => []

def qualified : List Node → Option String
  | [x] => if x.id then some x.text else none
  | [pkg,dot,x] =>
    if pkg.id && x.id && dot.text == "." then some (pkg.text ++ "." ++ x.text) else none
  | _ => none

def Catalogue.simple (c : Catalogue) (xs : List Node) : Option Ty :=
  match typeOf xs with
  | some t => some t
  | none => if xs.map Node.text == ["string"] then some (.info .text)
    else (qualified xs).bind fun k => c.names.lookup k

def Catalogue.canonical (c : Catalogue) (key : String) : Option Ty :=
  match key with
  | "int" => some .int
  | "bool" => some .bool
  | "[]int" => some .slice
  | _ => (c.records.find? (·.layout.identity == key)).map Ty.record

def Catalogue.fields (c : Catalogue) (s : Shape) : Option (List Field) :=
  s.layout.fields.mapM fun (name,pos,key) => do
    let ty ← c.canonical key
    guard (ty.plain && pos + ty.width ≤ s.layout.width)
    return ⟨name,pos,ty⟩

def align (n a : Nat) := ((n + a - 1) / a) * a

def layout (name : String) (fields : Types) : Option Shape := do
  guard (!fields.isEmpty && (fields.map Prod.fst).Nodup && fields.all fun f => f.2.plain)
  let (bytes,a,items,tests) := fields.foldl (fun (past,big,items,booleans) f =>
    let start := align past f.2.alignment
    let desc := (f.1,start,f.2.name)
    (start+f.2.width,max big f.2.alignment,desc::items,
      booleans ++ f.2.bools.map (start+·))) (0,1,[],[])
  return ⟨⟨name,align bytes a,a,items.reverse⟩,tests⟩

-- Split "a, b: T, c: U" into two groups. A type attaches to all
-- pending names. A trailing name without a type is not a group.
abbrev Group := List Node × List Node
def groupParts (parts : List (List Node)) : Option (List Group) := do
  let parts := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  let (pending,rev) ← parts.foldlM (fun (waiting,done) part => do
    let x::rest := part | none
    guard x.id
    if rest.isEmpty then return (x::waiting,done)
    let sep::ty := rest | none
    guard (sep.text == ":" && !ty.isEmpty)
    return ([],((x::waiting).reverse,ty)::done)) (([] : List Node),([] : List Group))
  guard pending.isEmpty
  return rev.reverse

def Catalogue.port (c : Catalogue) (ts : List Node) : Option Port :=
  (c.simple ts).bind Ty.port

-- 'names' contains ordinary arguments only. A capture cannot name
-- another automatic argument, even when the two have the same ABI.
def metadata (names : List String) (ts : List Node) : Option Detail := do
  let op::hash::tag::tail := ts | none
  guard ([">","="].contains op.text && hash.text == "#" && hash.site.2.2 == tag.site.2.1)
  let what ← match tag.text,tail with
    | "caller_expression",[] => some Capture.call
    | "caller_location",[] => some Capture.location
    | "caller_expression",[g] => do
      let [x] := g.body | none
      guard (g.text == "(" && x.id && names.contains x.text)
      pure (.argument (names.idxOf x.text))
    | _,_ => none
  return .supplied (op.text == ">") what

def Catalogue.arrow (c : Catalogue) (xs : List Node) : Option Arrow := do
  let k::args::tail := xs | none
  guard (["fn","proc"].contains k.text && args.text == "(")
  let params := arguments args.body
  let inputs ← if params.any (fun e => e.any (·.text == ":")) then do
      let groups ← groupParts params
      guard ((groups.flatMap (·.1.map Node.text)).Nodup)
      let (_,ports) ← groups.foldlM (fun (ordinary,ports) (names,ts) => do
        if let some d := metadata ordinary ts then
          guard (names.length == 1 && names.all (·.text != "_"))
          return (ordinary,ports ++ [.info d])
        guard (ordinary.length == ports.length)
        return (ordinary ++ names.map Node.text,ports ++ List.replicate names.length (← c.port ts)))
        (([] : List String),([] : List Port))
      pure ports
    else params.mapM c.port
  let result ← match tail with
    | [] => some none
    | op::ts => do
      guard (op.text == "->")
      if ts.length == 1 && ts.head?.any (fun x => x.text == "(" && x.body.isEmpty) then pure none
      else pure (some (← c.port ts))
  let pureFn := k.text == "fn"
  -- Slice-bearing ordinary proc signatures need a separate effect contract.
  guard (pureFn || (!inputs.contains .slice && result != some .slice))
  return ⟨pureFn,inputs,result⟩

def Catalogue.resolve (c : Catalogue) (xs : List Node) : Option Ty :=
  c.simple xs <|> (c.arrow xs).map Ty.callback

def record (c : Catalogue) (name : String) (body : List Node) : Option Shape := do
  let fields ← (← groupParts (arguments body)).mapM fun (names,syntaxNodes) => do
    let ty ← c.resolve syntaxNodes
    pure (names.map fun n => (n.text,ty))
  layout name fields.flatten

-- A binder is introduced at $T. A later occurrence of T reuses
-- that binder. File aliases are resolved only in the declaring file.
def formalGroup (c : Catalogue) (st : Types × Env) (g : Group) : Option (Types × Env) := do
  let (vars,prev) := st
  let (names,nodes) := g
  let ordinary := prev.filter (fun b => b.2.ty.capture.isNone)
  if let some d := metadata (ordinary.map Prod.fst) nodes then
    let [x] := names | none
    guard (x.text != "_")
    return (vars,prev ++ [(x.text,Binding.mk (.info d) x.site true .inferred none false)])
  guard (ordinary.length == prev.length)
  if let [eq,v] := nodes then
    if eq.text == "=" then
      let [x] := names | none
      let ty ← if ["true","false"].contains v.text then some Ty.bool
        else if (Blocks.number (ThorFrontResolve.spelling v.text)).isSome then some Ty.int else none
      return (vars,prev ++ [(x.text,Binding.mk ty x.site true .inferred none false)])
  let (ty,more) ← match nodes with
    | [sigil,key] => do
      if sigil.text != "$" then
        pure (← c.resolve nodes,vars)
      else
        guard (key.id && ((vars ++ c.names).lookup key.text).isNone)
        let t := Ty.formal key.text
        pure (t,(key.text,t)::vars)
    | _ => do pure (← Catalogue.resolve {c with names := vars ++ c.names} nodes,vars)
  return (more,prev ++ names.map (fun v => (v.text,Binding.mk ty v.site true .inferred none false)))

-- Strip exactly one qualifier at the start of an individual name.
-- This happens before grouping types. Record fields use groupParts
-- directly and therefore cannot inherit procedure directives.
def qualifiedParam (part : List Node) : Option (List Node × Option (Site × Permission)) := do
  if let hash::tag::name::rest := part then
    if hash.text == "#" then
      guard (hash.site.2.2 == tag.site.2.1 && name.id)
      let access ← match tag.text with
        | "ro" => some Permission.readOnly
        | "mut" => some Permission.writable
        | _ => none
      return (name::rest,some (name.site,access))
  return (part,none)

def parameters (c : Catalogue) (xs : List Node) : Option (Types × Env) := do
  let inputs := arguments xs
  let opened ← inputs.mapM fun row => do
    if row.head?.any (·.text == "using") then
      let _::name::colon::ty := row | none
      guard (name.id && colon.text == ":" && !ty.isEmpty)
      pure (name::colon::ty,some name.site)
    else pure (row,none)
  let openedNames := opened.filterMap Prod.snd
  let parts ← (opened.map Prod.fst).mapM qualifiedParam
  let tags := parts.filterMap Prod.snd
  let (vars,raw) ← (← groupParts (parts.map Prod.fst)).foldlM (formalGroup c) ([],[])
  let params ← raw.mapM fun (name,b) => do
    let mode := (tags.lookup b.atName).getD .inferred
    guard (mode == .inferred || b.ty == .slice)
    pure (name,{b with permission := mode, promotes := openedNames.contains b.atName})
  return (vars,params)

-- Preserve declaration order, including grouped names. The slot for a
-- named output is its declaration site, even under lexical shadowing.
def outputList (c : Catalogue) (group : Node) : Option (List Output) := do
  guard (group.text == "(")
  let parts := arguments group.body
  let rows := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  guard (!rows.isEmpty)
  if group.body.any (·.text == ":") then
    let groups ← groupParts rows
    return (← groups.mapM fun (names,ts) => do
      let t ← c.resolve ts
      guard (names.all (·.text != "_"))
      return names.map fun n => Output.mk t (some (n.text,n.site))).flatten
  rows.mapM fun ts => do return ⟨← c.resolve ts,none⟩

def signature (c : Catalogue) (fmt : Bool) (weight : Nat) (xs : List Node)
    (contracted := false) :
    Option Header := do
  let n::a::b::k::args::tail := xs | none
  guard ((n.id || n.text == "main") && a.text == ":" && b.text == ":" &&
    ["fn","proc"].contains k.text && args.text == "(")
  let (vars,params) ← parameters c args.body
  let defaults := (arguments args.body).filterMap fun row => match row with
    | [name,_,eq,v] => if eq.text == "=" then some (name.text,[v]) else none
    | _ => none
  guard (((params.map Prod.fst) ++ (vars.map Prod.fst)).Nodup)
  let body ← tail.getLast?
  guard (body.text == "{")
  let localTypes := {c with names := vars ++ c.names}
  let (result,outputs) ← match tail.dropLast with
    | [] => some (none,[])
    | arrow::ty => do
      guard (arrow.text == "->")
      if ty.length == 1 && ty.head?.any (·.text == "(") then
        let results ← outputList localTypes (← ty.head?)
        guard (results.all fun r => r.ty.plain || !r.ty.concrete)
        let names := results.filterMap (fun r => r.binder.map Prod.fst)
        guard ((names ++ params.map Prod.fst ++ vars.map Prod.fst).Nodup)
        pure (if results.length == 1 then results.head?.map Output.ty else none,results)
      else
        let r ← Catalogue.resolve localTypes ty
        guard (r != .slice || k.text == "fn" || contracted)
        pure (some r,[])
  let pureFn := k.text == "fn"
  guard (!pureFn || !outputs.isEmpty || result.isSome || tail.length == 1)
  guard (!pureFn || params.all fun p => !p.2.promotes || p.2.ty.concrete)
  guard (!pureFn || params.all fun p => match p.2.ty with | .callback a => a.pureFn | _ => true)
  guard (result.all fun t => match t with | .callback _ => false | _ => true)
  guard (n.text != "main" || (!pureFn && params.isEmpty && result.isNone && outputs.isEmpty))
  let resultAt ← if result.isSome || !outputs.isEmpty then region (tail.dropLast.drop 1) else some n.site
  return ⟨n.text,n.site,span k.site body.site,params,result,pureFn,fmt,body.body,weight,resultAt,none,defaults,outputs⟩

def Header.poly (h : Header) : Bool :=
  h.params.any (fun p => !p.2.ty.concrete) || h.dependent.isSome

def replacePort (vars : Types) : Port → Option Port
  | .formal name => (vars.lookup name).bind Ty.port
  | ty => some ty

def replaceTy (vars : Types) : Ty → Option Ty
  | .formal name => vars.lookup name
  | .callback a => do
    return .callback ⟨a.pureFn,← a.inputs.mapM (replacePort vars),← a.result.mapM (replacePort vars)⟩
  | ty => some ty

def unify (vars : Types) (pair : Ty × Ty) : Option Types := do
  let (expected,got) := pair
  guard got.concrete
  match expected with
  | .formal k =>
    guard got.plain
    match vars.lookup k with
    | none => return (k,got)::vars
    | some ty => guard (ty == got); return vars
  | _ => guard (replaceTy vars expected == some got); return vars

-- Unconstrained data variables still range over plain types. Only the
-- declared target of the query can supply a callable type binding here.
def Header.infer (h : Header) (vars : Types) (pair : Ty × Ty) : Option Types := do
  if let some d := h.dependent then
    if let (.formal k,.callback a) := pair then
      let f ← h.params.lookup d.callback
      guard (f.ty == .formal k && a.bound && (!h.pureFn || a.pureFn))
      if let some prior := vars.lookup k then
        guard (prior == .callback a)
        return vars
      return (k,.callback a)::vars
  unify vars pair

-- Look up the types of the earlier parameters by name, in the order
-- written in the witness. This is not necessarily the formal order.
def ResultDefault.select (d : ResultDefault) (params : Env) (vars : Types) : Option Ty := do
  let f ← params.lookup d.callback
  let .callback a ← replaceTy vars f.ty | none
  guard a.bound
  let actual ← d.inputs.mapM fun name => do replaceTy vars (← params.lookup name).ty
  guard (actual == a.inputs.map Port.type)
  let r ← a.result
  guard (r.type.plain && actual.all Ty.plain)
  return r.type

def Header.bindTypes (h : Header) (actual : List Ty) : Option Types := do
  let pairs := (h.params.map (·.2.ty)).zip actual
  if let some d := h.dependent then
    let known ← pairs.foldlM h.infer []
    guard ((known.lookup d.name).isNone && (h.params.lookup d.name).isNone)
    let result ← d.select h.params known
    return (d.name,result)::known
  pairs.foldlM unify []

structure Instance where
  head : Header
  vars : Types
  actual : List Ty

def specialize (h : Header) (actual : List Ty) : Option Instance := do
  guard (h.params.length == actual.length)
  let vars ← h.bindTypes actual
  let ps ← h.params.mapM fun (name,b) => do
    return (name,{b with ty := ← replaceTy vars b.ty})
  let result ← h.result.mapM (replaceTy vars)
  let outputs ← h.outputs.mapM fun r => do return {r with ty := ← replaceTy vars r.ty}
  guard (ps.map (·.2.ty) == actual && outputs.all (·.ty.plain))
  return ⟨{h with params := ps,result,outputs,dependent := none},vars,actual⟩

-- Parentheses and commas cannot occur in a user identifier. Use the
-- canonical nominal types, never a spelling at the call site.
def instanceKey (symbol : String) (actual : List Ty) : String :=
  symbol ++ "(" ++ String.intercalate "," (actual.map Ty.name) ++ ")"

end Production.Standard.Calls
