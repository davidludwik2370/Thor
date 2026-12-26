import ThorProduction
import ThorIndexPlan

/- A closed production grammar. Witnesses give names, operations and literals,
   never code fragments. All spans are half-open UTF-8 byte offsets. -/
namespace ThorProduction
open ThorTyped

structure Unary where
  name : String
  param : String
  poly : Bool
  neg : Bool

structure Store where
  index : Nat
  fold : Bool
  callee : String
  value : Nat

structure Shape where
  defs : List Unary
  entry : String
  owner : String
  size : Nat
  alias : Option (String × String)
  stores : List Store
  result : String
  position : Int
  -- Optional, wholly copied native driver. The typed theorem is for the
  -- called regions, not the native assertion about an expected answer.
  client : Option Int

structure Origin where
  file : String
  salt : String
  skips : Nat

def Origin.nameAt (o : Origin) (n : Nat) :=
  "__thor_" ++ o.salt ++ "_" ++ String.join (List.replicate n "x_")

def Origin.pre (o : Origin) := o.nameAt o.skips

-- Search by character equality. No native substring function is trusted
-- by kernel reduction, and a collision inside a longer identifier counts.
def occurs (pattern : List Char) : List Char → Bool
  | [] => false
  | c :: cs => pattern.isPrefixOf (c :: cs) || occurs pattern cs

def Origin.fresh (o : Origin) (src : String) :=
  let used := fun i => occurs (o.nameAt i).toList src.toList
  !(used o.skips) && (List.range o.skips).all used

theorem firstUnused (o : Origin) (src : String) (h : o.fresh src) :
    occurs o.pre.toList src.toList = false ∧
    ∀ i < o.skips, occurs (o.nameAt i).toList src.toList := by
  simpa [Origin.fresh,Origin.pre] using h

def alpha (c : Char) := c.isAlpha || c == '_'
def ident (s : String) := (s.toList.head?.any Char.isAlpha) &&
  s.toList.all (fun c => alpha c || c.isDigit) &&
  !["main","package","context","proc","fn","return","type_of","int","make","defer",
     "import","if","panic","T","len","typeid","true","false","nil","for","when",
     "switch","else","case","in","do","break","continue","struct","enum",
     "map","union","distinct","using","cast","or_else","or_return","or_panic"].contains s

def Origin.ok (o : Origin) :=
  o.salt.length == 12 && o.salt.toList.all (fun c => c.isDigit || "abcdef".toList.contains c) &&
  o.file != "" && o.file.toList.all (fun c =>
    decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '"' && c != '\\')

def Shape.resolveName (s : Shape) (name : String) :=
  match s.alias with
  | some (a,b) => if name == a then b else name
  | none => name

def Shape.lookup (s : Shape) (name : String) :=
  s.defs.find? fun d => d.name == s.resolveName name

def Shape.good (s : Shape) :=
  let names := s.entry :: s.owner :: s.defs.map Unary.name ++ s.alias.toList.map Prod.fst
  names.all ident && decide names.Nodup && s.defs.all (fun d => ident d.param) &&
  (s.alias.all fun a => s.defs.any fun d => d.name == a.2 && !d.poly) &&
  decide (0 < s.size ∧ s.size ≤ 4096 ∧ -(s.size : Int) ≤ s.position ∧ s.position < s.size) &&
  s.stores.all (fun w => decide (w.index < s.size ∧ w.value < 2^63) &&
    (s.lookup w.callee).isSome && !(w.fold && s.alias.any (·.1 == w.callee))) &&
  (s.lookup s.result).isSome && s.client.all (Config.fits {})

def Unary.sig (d : Unary) :=
  "proc(" ++ d.param ++ (if d.poly then ": $T) -> T" else ": int) -> int")

def Unary.expr (d : Unary) := (if d.neg then "-" else "") ++ d.param
def Unary.row (d : Unary) :=
  d.name ++ " :: " ++ d.sig ++ " { return " ++ d.expr ++ " }\n"

def Unary.nodes (d : Unary) := 14 + d.poly.toNat + d.neg.toNat
def Shape.node (s : Shape) := 3 + (s.defs.map Unary.nodes).sum
def Shape.heading (s : Shape) :=
  "package main\n\n" ++ String.join (s.defs.map Unary.row) ++ s.entry ++ " :: proc() -> int {\n"
def Shape.driver (s : Shape) := s.client.map fun n =>
  "package main\nmain :: proc() {\n    if " ++ s.entry ++ "() != " ++ toString n ++
  " { panic(\"bad\") }\n}\n"

def Shape.make (s : Shape) := "make([]int, " ++ toString s.size ++ ")"
def Shape.binding (s : Shape) := "    " ++ s.owner ++ " ~:= " ++ s.make ++ "\n"
def Shape.callback (s : Shape) (out : Bool) :=
  match s.alias with
  | none => ""
  | some (a,b) => "    " ++ a ++ (if out then " := " else " :> ") ++ b ++ "\n"

def Store.place (w : Store) (s : Shape) := s.owner ++ "[" ++ toString w.index ++ "]"
def Store.call (w : Store) := w.callee ++ "(" ++ toString w.value ++ ")"
def Store.row (w : Store) (s : Shape) :=
  "    " ++ w.place s ++ " = " ++ (if w.fold then "#run " else "") ++ w.call ++ "\n"

def Shape.beginStores (s : Shape) := s.heading ++ s.binding ++ s.callback false
def Shape.beforeReturn (s : Shape) := s.beginStores ++ String.join (s.stores.map (·.row s))
def Shape.exitStart (s : Shape) := "    return " ++ s.result ++ "("
def Shape.access (s : Shape) := s.owner ++ "[" ++ toString s.position ++ "]"
def Shape.source (s : Shape) := s.beforeReturn ++ s.exitStart ++ s.access ++ ")\n}\n"

def Shape.readAt (s : Shape) : Site :=
  let i := s.beforeReturn.utf8ByteSize + s.exitStart.utf8ByteSize
  ⟨0,i,i+s.access.utf8ByteSize⟩

def Shape.location (s : Shape) (o : Origin) :=
  let line := 5 + s.defs.length + s.alias.toList.length + s.stores.length
  let col := s.exitStart.utf8ByteSize + s.owner.utf8ByteSize + 2
  "{\"" ++ o.file ++ "\"," ++ toString line ++ "," ++ toString col ++ ",\"" ++ s.entry ++ "\"}"

def Shape.helperName (s : Shape) (o : Origin) :=
  o.pre ++ "access_" ++ toString s.readAt.first ++ "_" ++ toString s.readAt.last

def Shape.args (s : Shape) (o : Origin) : ThorIndexPlan.Arguments :=
  ⟨o.pre ++ "access_" ++ toString s.readAt.first ++ "_", o.pre ++ "sequence", "len",
   s.location o, true, "(" ++ o.pre ++ "capture_0^)", toString s.position⟩

def Shape.helper (s : Shape) (o : Origin) :=
  let p := o.pre
  if s.position < 0 then
    s.helperName o ++ " :: proc \"odin\"(" ++ p ++ "capture_0: $" ++ p ++ "Capture_0, $" ++
    p ++ "Result: typeid) -> " ++ p ++ "Result {\n" ++ ThorIndexPlan.odin (s.args o) ++ "\n}\n\n"
  else ""

theorem helperSchedule (s : Shape) (o : Origin) :
    ThorIndexPlan.append (s.args o) (ThorIndexPlan.schedule.flatMap ThorIndexPlan.emit) "" =
      ThorIndexPlan.odin (s.args o) := ThorIndexPlan.text _

def Shape.load (s : Shape) (o : Origin) :=
  if s.position < 0 then
    s.helperName o ++ "(&(" ++ s.owner ++ "), type_of(" ++ o.pre ++ "sequence.element(" ++ s.owner ++ ")))"
  else s.access

def Shape.scoped (s : Shape) (o : Origin) :=
  let a := o.pre ++ "scope_allocator_" ++ toString (s.node+8)
  "    " ++ a ++ "_value := context.allocator; " ++ a ++ " := &" ++ a ++ "_value; " ++
  s.owner ++ " := " ++ s.make ++ "; defer { " ++ o.pre ++ "scoped.cleanup(&" ++
  s.owner ++ ", " ++ a ++ "^) }\n"

def Shape.imports (s : Shape) (o : Origin) :=
  let imp := fun (n path : String) => "\nimport " ++ o.pre ++ n ++ " \"" ++ path ++ "\"\n"
  let fixedCall := fun name => (s.lookup name).any (fun d => !d.poly)
  let needsMeta := fixedCall s.result || s.stores.any (fun w => w.fold || fixedCall w.callee)
  (if needsMeta then imp "meta" "base:intrinsics" else "") ++
  (if s.stores.any Store.fold then imp "builtin" "base:builtin" else "") ++
  imp "scoped" "__thor_runtime:scoped" ++
  (if s.position < 0 then imp "sequence" "__thor_runtime:sequence" else "")

def Store.folded (w : Store) (s : Shape) : Int :=
  if (s.lookup w.callee).any Unary.neg then -(w.value : Int) else w.value

def Store.render (w : Store) (s : Shape) (o : Origin) :=
  let metaName := o.pre ++ "meta."
  let arg := if w.fold then
      metaName ++ "type_proc_return_type(type_of(" ++ metaName ++ "procedure_of(" ++ w.call ++ ")),0)(" ++
      toString (w.folded s) ++ ")"
    else w.call
  "    " ++ w.place s ++ " = " ++ arg ++ "\n"

def Shape.beforeExit (s : Shape) (o : Origin) :=
  s.heading ++ s.helper o ++ s.scoped o ++ s.callback true ++ String.join (s.stores.map (·.render s o))
def Shape.body (s : Shape) (o : Origin) := s.beforeExit o ++ s.exitStart ++ s.load o ++ ")\n}\n"

-- Include the producer's actual control records. Derive even subtree
-- boundaries, parser IDs and operand ranges from the source grammar.
abbrev Span := Nat × Nat
structure Control where
  isReturn : Bool
  node : Nat
  src : Span
  dst : Span
  inputs : List Span
  stop : Nat
  deriving DecidableEq

def controls : List Unary → Nat → Nat → Nat → List Control
  | [],_,_,_ => []
  | d :: ds,i,node,n =>
    let first := i + d.name.utf8ByteSize + 4
    let last := i + d.row.utf8ByteSize - 1
    let sigEnd := first + d.sig.utf8ByteSize
    let ret := sigEnd + 3
    ⟨false,node,(first,last),(first,last),[(first,sigEnd),(sigEnd+1,last)],n+2⟩ ::
    ⟨true,node+10+d.poly.toNat,(ret,last-2),(ret,last-2),[(ret+7,last-2)],n+2⟩ ::
    controls ds (last+1) (node+d.nodes) (n+2)

def Shape.ledger (s : Shape) (o : Origin) :=
  let n := 2 * (s.defs.length + 1)
  let first := s.heading.utf8ByteSize - 16
  let last := s.source.utf8ByteSize - 1
  let out := (s.body o).utf8ByteSize - 1
  let ret := s.beforeReturn.utf8ByteSize + 4
  let retNode := s.node + 14 + 3*s.alias.toList.length + (s.stores.map (fun w => if w.fold then 9 else 7)).sum
  controls s.defs 14 3 0 ++
    [⟨false,s.node,(first,last),(first,out),[(first,first+13),(first+14,last)],n⟩,
     ⟨true,retNode,(ret,last-2),((s.beforeExit o).utf8ByteSize + 4,out-2),[(ret+7,last-2)],n⟩]

-- Bind the supplementary source map at the two expansion sites that can
-- introduce new values. The first evaluation advances each stream by its
-- own length. A later identical call still has a distinct origin.
abbrev Location := Span × Span

def expansions (s : Shape) (o : Origin) : List Store → Nat → Nat → List Location
  | [],_,_ => []
  | w :: ws,i,j =>
    let a := i + (w.row s).utf8ByteSize
    let b := j + (w.render s o).utf8ByteSize
    let rest := expansions s o ws a b
    if w.fold then
      let offset := 7 + (w.place s).utf8ByteSize
      ((j+offset,b-1),(i+offset,a-1)) :: rest
    else rest

def Shape.loadStart (s : Shape) (o : Origin) := (s.beforeExit o).utf8ByteSize + s.exitStart.utf8ByteSize
def Shape.expanded (s : Shape) (o : Origin) :=
  let before := s.heading ++ s.helper o ++ s.scoped o ++ s.callback true
  let calls := expansions s o s.stores s.beginStores.utf8ByteSize before.utf8ByteSize
  let pos := s.loadStart o
  if s.position < 0 then
    calls ++ [((pos,pos+(s.load o).utf8ByteSize),(s.readAt.first,s.readAt.last))]
  else calls

def Shape.regions (s : Shape) (o : Origin) : List Location :=
  let i := s.heading.utf8ByteSize-1
  let j := s.loadStart o + (s.helperName o).utf8ByteSize + 1
  let origin := (s.readAt.first,s.readAt.last)
  if s.position < 0 then
    [((i,i+(s.helper o).utf8ByteSize),origin),((j,j+s.owner.utf8ByteSize+3),origin)]
  else []

structure Image where
  thor : String
  odin : String
  nativeIn : Option String
  nativeOut : Option String
  steps : List Control
  expanded : List Location
  regions : List Location
  deriving DecidableEq

def Shape.image (s : Shape) (o : Origin) : Image :=
  ⟨s.source,s.body o ++ s.imports o,s.driver,s.driver,s.ledger o,s.expanded o,s.regions o⟩

end ThorProduction
