import P3BlockSteps
import P3Nodes

/- Source-side calls. Parse a package before binding any body. In
   particular a forward reference, a recursive reference and a call to
   another file use the same table. No generated symbol is an input. -/
namespace Production.Standard.Calls
open PartC
open ThorFrontParse (txt finish join isName)
set_option autoImplicit false

-- Physical representation of a named record. The identity comes from
-- the declaration, never from the spelling of a caller's import alias.
structure Shape where
  layout : Layout
  boolBytes : List Nat
  deriving DecidableEq

-- A parameter reference is a zero-based position in the written
-- signature. Renaming a formal does not change the callable contract.
inductive Capture where
  | argument (index : Nat) | call | location
  deriving DecidableEq

def Capture.name : Capture → String
  | .argument i => "#caller_expression(" ++ toString i ++ ")"
  | .call => "#caller_expression"
  | .location => "#caller_location"

inductive Detail where
  | text | position | supplied (automatic : Bool) (what : Capture)
  deriving DecidableEq

def Detail.value : Detail → Detail
  | .supplied _ .location => .position
  | .supplied _ _ => .text
  | d => d

def Detail.name : Detail → String
  | .text => "string"
  | .position => "runtime.Source_Code_Location"
  | .supplied locked what => (if locked then ":>" else ":=") ++ what.name

-- A function value carries its declared contract, independently of the
-- spelling of the target's parameter names. Variables in an arrow belong
-- to the surrounding procedure and are substituted at specialization.
inductive Port where
  | info (detail : Detail)
  | int | bool | slice | formal (key : String)
  deriving DecidableEq

def Port.name : Port → String
  | .info d => d.name
  | .int => "int" | .bool => "bool" | .slice => "[]int" | .formal k => "$" ++ k

structure Arrow where
  pureFn : Bool
  inputs : List Port
  result : Option Port
  deriving DecidableEq

def Arrow.name (a : Arrow) :=
  (if a.pureFn then "fn(" else "proc(") ++ String.intercalate "," (a.inputs.map Port.name) ++ ")" ++
  ((a.result.map fun t => "->" ++ t.name).getD "")

namespace Gather

-- These three runtime headers cannot be substituted for a slice.
inductive Header where
  | growing | keys | pairs
  deriving DecidableEq

def Header.name : Header → String
  | .growing => "[dynamic]int" | .keys => "set[int]" | .pairs => "map[int]int"

end Gather

inductive Ty where
  | info (detail : Detail)
  | int | bool | slice
  | record (shape : Shape)
  | table (kind : Gather.Header)
  -- A local zip stores one length plus one borrowed column per label.
  | zipped (fields : List (String × Site))
  | callback (signature : Arrow)
  | formal (name : String)
  deriving DecidableEq

def Ty.name : Ty → String
  | .info d => d.name
  | .int => "int" | .bool => "bool" | .slice => "[]int"
  | .record r => r.layout.identity
  | .table k => k.name
  | .zipped fs => "#soa[]struct{" ++ String.intercalate "," (fs.map fun kv => kv.1 ++ ":int") ++ "}"
  | .callback a => a.name
  | .formal k => "$" ++ k
def typeOf : List Node → Option Ty
  | [n] => if n.text == "int" then some .int else if n.text == "bool" then some .bool else none
  | [dim,n] => if dim.text == "[" && dim.body.isEmpty && n.text == "int" then some .slice else none
  | _ => none

-- The immutability of a parameter binding says nothing about the
-- writability of its elements. The latter belongs to a single name.
inductive Permission where
  | inferred | readOnly | writable
  deriving DecidableEq

structure Field where
  key : String
  offset : Nat
  ty : Ty
  deriving DecidableEq

structure Binding where
  ty : Ty
  atName : Site
  fixed : Bool
  permission : Permission
  -- A promoted field denotes a path within the original binding.
  -- It has no value or local slot of its own.
  member : Option Field := none
  promotes : Bool := false
abbrev Env := List (String × Binding)
def parameter (xs : List Node) : Option (String × Binding) := do
  let n::colon::ts := xs | none
  guard (n.id && colon.text == ":")
  return (n.text,⟨← typeOf ts,n.site,true,.inferred,none,false⟩)

-- Only references to earlier arguments enter a dependent type query.
-- The call site supplies values, but this witness can inspect types only.
structure ResultDefault where
  name : String
  atName : Site
  atQuery : Site
  callback : String
  inputs : List String
  deriving DecidableEq

structure Output where
  ty : Ty
  binder : Option (String × Site) := none

structure Header where
  symbol : String
  decl : Site
  extent : Site
  params : Env
  result : Option Ty
  pureFn : Bool
  fmt : Bool
  body : List Node
  weight : Nat
  resultAt : Site
  dependent : Option ResultDefault := none
  defaults : List (String × List Node) := []
  outputs : List Output := []

def Header.results (h : Header) :=
  if h.outputs.isEmpty then h.result.toList else h.outputs.map Output.ty

def Header.resultVars (h : Header) : Env :=
  h.outputs.filterMap fun r => r.binder.map fun (name,p) =>
    (name,⟨r.ty,p,false,.inferred,none,false⟩)

def header (fmt : Bool) (weight : Nat) (xs : List Node) : Option Header := do
  let n::a::b::k::args::tail := xs | none
  guard ((n.id || n.text == "main") && a.text == ":" && b.text == ":" &&
    ["fn","proc"].contains k.text && args.text == "(")
  let params ← (arguments args.body).mapM parameter
  guard ((params.map Prod.fst).Nodup)
  let body ← tail.getLast?
  guard (body.text == "{")
  let result ← match tail.dropLast with
    | [] => some none
    | arrow::ty => do
      guard (arrow.text == "->")
      let r ← typeOf ty
      guard (r != .slice || k.text == "fn")
      pure (some r)
  let pureFn := k.text == "fn"
  guard (!pureFn || result.isSome)
  guard (n.text != "main" || (!pureFn && params.isEmpty && result.isNone))
  let resultAt ← if result.isSome then region (tail.dropLast.drop 1) else some n.site
  return ⟨n.text,n.site,span k.site body.site,params,result,pureFn,fmt,body.body,weight,resultAt,none,[],[]⟩

def fileHeaders (file : String) (raw : ThorInput.Bytes) : Option (List Header) := do
  let pkg::rest := split ";" (← nodes file raw) | none
  guard (pkg.map Node.text == ["package","main"])
  let fmt := rest.head?.any fun row => row.map Node.text == ["import","\"core:fmt\""]
  let rows := if fmt then rest.drop 1 else rest
  let decls := if rows.getLast?.any List.isEmpty then rows.dropLast else rows
  guard (!decls.isEmpty)
  decls.mapM (header fmt (raw.length+1))

abbrev Table := List (String × Header)
def table (input : Origins.Prepared) : Option Table := do
  let fs := input.entries
  guard ((fs.map (·.name)).Nodup)
  let families ← fs.mapM fun f => do
    guard (f.name.endsWith ".thor" && (f.name.dropEnd 5).toString.toList.all Char.isAlpha &&
      f.name.length > 5)
    fileHeaders (Origins.key f.dir f.name) f.raw
  let hs := families.flatten
  let names := hs.map Header.symbol
  guard (names.Nodup && names.contains "main" &&
    hs.all (fun f => f.params.all fun p => !names.contains p.1))
  return hs.map fun f => (f.symbol,f)

end Production.Standard.Calls
