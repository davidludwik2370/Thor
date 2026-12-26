import P3TicketPool
import P3Nodes

/- A checked source grammar. Lexical addresses are byte positions of
   declarations. A loop can revisit a slot, but allocation generations
   never come from slot numbers. The two arms are checked before either
   executes. Unsupported syntax delegates the entire request. -/
namespace Production.Standard.Blocks
open PartC
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Slot := Nat

inductive Atom where
  | num (v : Word)
  | read (slot : Slot)
inductive Op where
  | plus | minus | times
inductive Term where
  | atom (v : Atom)
  | binary (op : Op) (x y : Atom)
inductive Test where
  | present (slot : Slot) (positive : Bool)
  | flag (slot : Slot) (positive : Bool)
  | lit (v : Bool)
  | eq (x y : Atom)
  | lt (x y : Atom)

inductive GraphOp where
  | create (dst : Slot) (init : Atom)
  | wire (dst offset target : Nat)
  | shallow (src dst : Slot)
  | alias (src : Slot) (path : List Nat) (dst : Slot)
  | read (src : Slot) (path : List Nat) (dst : Slot)
  | write (src : Slot) (path : List Nat) (value : Atom)
  | walk (src : Slot) (goal : Graph.Goal)

inductive CopyDest where
  | owner (dst : Slot)
  | exported (dst : Slot)
  | replace (writer : Slot)

inductive ShareOp where
  | copy (src : Slot) (target : CopyDest)
  | saved (cell : Value) (target : CopyDest)
  | create (dst : Slot) (ty : Tickets.Base) (v : Atom)
  | acquire (src dst : Slot) (kind : VetTickets.Kind)
  | parent (src dst : Slot) (shape : Tickets.Shape)
  | child (src dst : Slot)
  | alias (src dst : Slot)
  | valid (src : Slot) (dst : Option Slot)
  | get (src : Slot) (dst : Option Slot)
  | set (src : Slot) (v : Atom)
  | close (src : Slot) (later : Bool)

inductive Stmt where
  | share (site : Site) (op : ShareOp)
  | printFlag (site : Site) (value : Atom)
  | graph (p : Site) (size : Nat) (op : GraphOp)
  | stack (p : Site) (dst : Slot) (cell : Value)
  | work (p : Site) (size : Nat) (state : Graph.Work)
  | assign (site : Site) (slot : Slot) (value : Term)
  | arena (site : Site)
  | make (site name : Site) (slot : Slot)
  | alias (site : Site) (slot source : Slot)
  | fetch (site name : Site) (slot source : Slot)
  | put (site : Site) (dst : Slot) (value : Term)
  | free (site : Site) (slot : Slot) (delayed : Bool)
  | print (site : Site) (value : Atom)
  | branch (site : Site) (guard : Test) (yes no : List Stmt)
  | repeatWhile (site : Site) (guard : Test) (body : List Stmt)
  | ret (site : Site)

inductive Kind where
  | plain | localNode | root | edge | status | flag
  | handle (ty : Tickets.Shape) (ticket : VetTickets.Kind)
  deriving DecidableEq

structure Var where
  site : Site
  fixed : Bool
  slice : Bool
  view : Bool := false
  kind : Kind := .plain

abbrev Env := List (Bytes × Var)

def digit (n : Nat) := 48 ≤ n && n ≤ 57

-- Single letters with optional decimal suffixes are always identifiers.
def identifier : Bytes → Bool
  | [] => false
  | c::cs => 97 ≤ c && c ≤ 122 && cs.all digit

def number (b : Bytes) : Option Word := do
  guard (!b.isEmpty && b.all digit && (b.length == 1 || b.head? != some 48))
  let n := b.foldl (fun v d => v * 10 + (d - 48)) 0
  guard (n < 2^63)
  return BitVec.ofNat 64 n

def variableAt (vars : Env) (name : Bytes) (slice : Bool) : Option Var := do
  let v ← vars.lookup name
  guard (v.kind == .plain && v.slice == slice)
  return v

def atom (vars : Env) (token : Bytes) : Option Atom := do
  if let some n := number token then return .num n
  return .read (← variableAt vars token false).site.2.1

def term (vars : Env) : List Bytes → Option Term
  | [a] => Term.atom <$> atom vars a
  | [a,o,b] => do
    let x ← atom vars a
    let y ← atom vars b
    -- Operations on untyped constants have different overflow rules.
    guard ((number a).isNone || (number b).isNone)
    let op ← if o == [43] then some Op.plus else if o == [45] then some Op.minus
      else if o == [42] then some Op.times else none
    return .binary op x y
  | _ => none

def condition (vars : Env) : List Bytes → Option Test
  | [c] => if c == spelling "true" then some (.lit true)
    else if c == spelling "false" then some (.lit false) else none
  | [a,op,b] => do
    let x ← atom vars a
    let y ← atom vars b
    if op == [61,61] then return .eq x y
    if op == [60] then return .lt x y
    none
  | _ => none

inductive Region where
  | root
  | yes (site : Site) (test : Test)
  | no (site : Site) (test : Test) (first : List Stmt)
  | loop (site : Site) (test : Test)

structure Frame where
  region : Region
  vars : Env
  reversed : List Stmt := []
  returned : Bool := false

structure Layout where
  typeName : Bytes
  fields : List Bytes

structure Reader where
  file : String
  current : Frame := ⟨.root,[],[],false⟩
  parents : List Frame := []
  errors : List Cause := []
  prints : Bool := false
  basic : Bool := false
  installed : Bool := false
  schema : Option Layout := none
  expectedGuard : Option (Bytes × Bool) := none
  usedGraph : Bool := false
  shared : Option Bytes := none
  usedTicket : Bool := false

def Reader.push (r : Reader) (stmt : Stmt) :=
  {r with current.reversed := stmt :: r.current.reversed}

def Reader.openScope (r : Reader) (kind : Region) :=
  {r with current := {region := kind, vars := r.current.vars}, parents := r.current :: r.parents}

def Reader.finish (r : Reader) (otherwise : Bool) : Option Reader := do
  let parent :: rest := r.parents | none
  let before := {r with current := parent, parents := rest}
  let body := r.current.reversed.reverse
  match r.current.region with
  | .root => none
  | .yes site test =>
    if otherwise then return before.openScope (.no site test body)
    return before.push (.branch site test body [])
  | .no site test yes =>
    guard (!otherwise)
    return before.push (.branch site test yes body)
  | .loop site test =>
    guard (!otherwise)
    return before.push (.repeatWhile site test body)

def enclosed (b left right : Bytes) : Option Bytes := do
  guard (left.length + right.length < b.length && left.isPrefixOf b && right.isSuffixOf b)
  return (b.drop left.length).take (b.length - left.length - right.length)

def interval (file : String) (lo : Nat) (token : Bytes) : Site :=
  (file,lo,lo + token.length)

def scalarRhs (vars : Env) (whereAt name : Site) (slot : Slot)
    (ts : List Bytes) : Option Stmt := do
  if let [b] := ts then
    if let some v := enclosed b [] (spelling "[0]") then
      return .fetch whereAt name slot (← variableAt vars v true).site.2.1
  return .assign name slot (← term vars ts)

def declare (r : Reader) (n : Nat) (name : Bytes) (fixed explicitInt : Bool)
    (rhs : List Bytes) (whereAt : Site) : Option Reader := do
  let env := r.current.vars
  guard (identifier name && (env.lookup name).isNone && r.shared != some name)
  let atName := interval r.file n name
  let added (slice : Bool) (view := false) := {r with current.vars := (name,⟨atName,fixed,slice,view,.plain⟩) :: env}
  if rhs == [spelling "make([]int,",spelling "1)"] then
    guard (!fixed && !explicitInt)
    return (added true).push (.make whereAt atName n)
  if let [one] := rhs then
    if let some source := enclosed one [] (spelling "[:]") then
      guard (!fixed && !explicitInt)
      return (added true true).push (.alias atName n (← variableAt env source true).site.2.1)
  return (added false).push (← scalarRhs env whereAt atName n rhs)


def graphPrefix := "package main\nimport \"core:fmt\"\nimport \"thor:basic\"\n"
def graphPost := "}\nmain :: proc() {\n"

-- A homogeneous layout. The declaration supplies the type and the
-- ordered names of its edges. Reject duplicates and unknown fields.
def Layout.size (l : Layout) := 8 + 8*l.fields.length

def schema (bytes : Bytes) : Option (Layout × Nat) := do
  let first := spelling graphPrefix
  guard (first.isPrefixOf bytes)
  let line := (bytes.drop first.length).takeWhile (· != 10)
  let ty := line.takeWhile (· != 32)
  guard ([spelling "Node",spelling "Link",spelling "Tree",spelling "Cell"].contains ty ||
    (ty.head?.any fun b => 65 ≤ b && b ≤ 90 && ty.tail.all digit))
  let fields ← enclosed line (ty ++ spelling " :: struct {value: int, ") (spelling ": ^" ++ ty ++ [125])
  let names := (fields.splitOn 44).map fun n => n.dropWhile (· == 32)
  guard (names.all (fun n => identifier n || ["next","left","right","head","tail","other"].any
    (fun word => n == spelling word)) && names.eraseDups == names)
  let pre := first ++ line.dropLast ++ spelling graphPost
  guard (pre.isPrefixOf bytes)
  return (⟨ty,names⟩,pre.length)

def Layout.field (l : Layout) (name : Bytes) : Option Nat := do
  let i := l.fields.idxOf name
  guard (i < l.fields.length)
  return 8 * (i+1)

def recordVar (env : Env) (b : Bytes) : Option (Slot × Kind) := do
  let v ← env.lookup b
  guard (v.kind == .localNode || v.kind == .root || v.kind == .edge)
  return (v.site.2.1,v.kind)

def Reader.addGraph (r : Reader) (name : Bytes) (p : Site) (kind : Kind) : Option Reader := do
  guard (identifier name && (r.current.vars.lookup name).isNone)
  return {r with current.vars := (name,⟨p,false,false,false,kind⟩) :: r.current.vars}

def Reader.graphLine (r : Reader) (l : Layout) (b : Bytes) (lo : Nat) : Option Reader := do
  let env := r.current.vars
  let bytes := l.size
  let file := r.file
  let rhsPos (v : Bytes) := interval file (lo+b.length-v.length) v
  let lhs :: rest := b.splitOn 32 | none
  let here := interval file lo lhs
  if let [error,op,call] := rest then
    guard (op == spelling ":=")
    let name ← enclosed lhs [] [44]
    let arg ← enclosed call (spelling "basic.deepclone(") [41]
    let addr := arg.head? == some 38
    let (src,k) ← recordVar env (if addr then arg.tail else arg)
    guard (addr == (k == .localNode))
    let named ← r.addGraph name (interval file lo name) .root
    let next ← named.addGraph error (interval file (lo+lhs.length+1) error) .status
    return {next.push (.graph (rhsPos call) bytes (.walk src (.copy lo))) with
      usedGraph := true, expectedGuard := some (error,true)}
  let [op,rhs] := rest | none
  if op == spelling ":=" then
    if let some arg := enclosed rhs (l.typeName ++ spelling "{value=") [125] then
      let init ← atom env arg
      return (← r.addGraph lhs here .localNode).push (.graph here bytes (.create lo init))
    if let some arg := enclosed rhs (spelling "basic.deepfree(") [41] then
      let (src,k) ← recordVar env arg
      guard (k == .root)
      let next ← r.addGraph lhs here .status
      return {next.push (.graph (rhsPos rhs) bytes (.walk src .dispose)) with
        expectedGuard := some (lhs,false)}
    let head :: fields := rhs.splitOn 46 | none
    let (src,k) ← recordVar env head
    if fields.getLast? == some (spelling "value") then
      let steps ← fields.dropLast.mapM l.field
      return (← r.addGraph lhs here .plain).push (.graph (rhsPos rhs) bytes (.read src steps lo))
    if fields.isEmpty && k == .localNode then
      return (← r.addGraph lhs here .localNode).push (.graph (rhsPos rhs) bytes (.shallow src lo))
    let steps ← fields.mapM l.field
    return (← r.addGraph lhs here .edge).push (.graph (rhsPos rhs) bytes (.alias src steps lo))
  guard (op == [61])
  let head :: fields := lhs.splitOn 46 | none
  let (src,k) ← recordVar env head
  if fields.getLast? == some (spelling "value") then
    let path ← fields.dropLast.mapM l.field
    return r.push (.graph here bytes (.write src path (← atom env rhs)))
  -- An address stored in a stack node must outlive the link. Limit
  -- graph construction to one outer scope. Cloning and reads can nest.
  guard (r.parents.isEmpty && k == .localNode)
  let [field] := fields | none
  let target ← enclosed rhs [38] []
  let (other,kind) ← recordVar env target
  guard (kind == .localNode)
  return r.push (.graph here bytes (.wire src (← l.field field) other))

def guardText (v : Bytes) (clone : Bool) :=
  spelling "if " ++ v ++ spelling (if clone then " != .None { panic(\"clone\") }"
    else " != .None { panic(\"free\") }")

-- Resolve a shared call against the imported package name. Each binding
-- carries its lexical slot, payload shape, and static handle kind.
def ticketName (b : Bytes) :=
  ThorFrontParse.isName ⟨b,0⟩ && !["true","false","nil","int","bool","fmt","main",
    "make","delete","fn"].any (fun s => b == spelling s)

def ticketType (vars : Env) (name : Bytes) : Option (Slot × Tickets.Shape × VetTickets.Kind) := do
  let v ← vars.lookup name
  let .handle t k := v.kind | none
  return (v.site.2.1,t,k)

def shareCall (ns b : Bytes) (op : String) :=
  enclosed b (ns ++ [46] ++ spelling op ++ [40]) [41]

def shareAtom (vars : Env) (b : Bytes) : Option (Tickets.Base × Atom) := do
  if b == spelling "true" then return (.bool,.num 1)
  if b == spelling "false" then return (.bool,.num 0)
  if let some v := vars.lookup b then
    if v.kind == .flag then return (.bool,.read v.site.2.1)
  return (.int,← atom vars b)

def shareTest (vars : Env) (ns text : Bytes) : Option Test := do
  let pos := text.head? != some 33
  let b := if pos then text else text.tail
  if let some arg := shareCall ns b "valid" then
    return .present (← ticketType vars arg).1 pos
  let v ← vars.lookup b
  guard (v.kind == .flag)
  return .flag v.site.2.1 pos

def shareRead (vars : Env) (ns b : Bytes) (dst : Option Slot) : Option (Kind × ShareOp) := do
  if let some arg := shareCall ns b "valid" then
    return (.flag,.valid (← ticketType vars arg).1 dst)
  let (slot,t,k) ← ticketType vars (← shareCall ns b "get")
  guard ((k == .read || k == .write) && t.depth == 0 && t.base != .slice)
  return (if t.base == .bool then .flag else .plain,.get slot dst)

def shareRhs (vars : Env) (ns b : Bytes) (dst : Slot) : Option (Kind × ShareOp) := do
  if let some v := vars.lookup b then
    let .handle _ _ := v.kind | none
    return (v.kind,.alias v.site.2.1 dst)
  if let some arg := shareCall ns b "create" then
    let (ty,v) ← shareAtom vars arg
    return (.handle ⟨ty,0⟩ .strong,.create dst ty v)
  if let some arg := shareCall ns b "create_copy" then
    let source ← variableAt vars (← enclosed arg [38] []) true
    return (.handle ⟨.slice,0⟩ .strong,.copy source.site.2.1 (.owner dst))
  if let some arg := shareCall ns b "create_child" then
    let (src,t,.strong) ← ticketType vars arg | none
    return (.handle t.parent .strong,.parent src dst t.parent)
  if let some arg := shareCall ns b "child" then
    let (src,t,k) ← ticketType vars arg
    guard ((k == .read || k == .write) && t.depth > 0)
    return (.handle {t with depth := t.depth-1} .strong,.child src dst)
  if let some value := shareRead vars ns b (some dst) then return value
  let ops : List (String × VetTickets.Kind × VetTickets.Kind) :=
    [("retain",.strong,.strong),("downgrade",.strong,.weak),("upgrade",.weak,.strong),
     ("try_read",.strong,.read),("try_write",.strong,.write)]
  let (arg,fromKind,toKind) ← ops.findSome? fun (op,fromKind,toKind) =>
    (shareCall ns b op).map fun arg => (arg,fromKind,toKind)
  let (src,t,k) ← ticketType vars arg
  guard (k == fromKind)
  return (.handle t toKind,.acquire src dst toKind)

def Reader.shareLine (r : Reader) (ns b : Bytes) (lo : Nat) : Option Reader := do
  let env := r.current.vars
  let here := interval r.file lo b
  let atEnd (v : Bytes) := interval r.file (lo+b.length-v.length) v
  let later := (spelling "defer ").isPrefixOf b
  let call := if later then b.drop 6 else b
  if let some arg := shareCall ns call "release" then
    return r.push (.share (atEnd call) (.close (← ticketType env arg).1 later))
  if let some args := shareCall ns b "replace_copy" then
    let [lhs,rhs] := args.splitOn 44 | none
    let (src,⟨.slice,0⟩,.write) ← ticketType env lhs | none
    let name ← enclosed (rhs.dropWhile (· == 32)) [38] []
    let value ← variableAt env name true
    return r.push (.share here (.copy value.site.2.1 (.replace src)))
  if let some args := shareCall ns b "set" then
    let [lhs,rhs] := args.splitOn 44 | none
    let (src,t,.write) ← ticketType env lhs | none
    let (ty,v) ← shareAtom env (rhs.dropWhile (· == 32))
    guard (t == ⟨ty,0⟩)
    return r.push (.share here (.set src v))
  if let some arg := enclosed b (spelling "fmt.println(") [41] then
    if let some v := env.lookup arg then
      if v.kind == .flag then return {(r.push (.printFlag here (.read v.site.2.1))) with prints := true}
    let (_,op) ← shareRead env ns arg none
    let site := interval r.file (lo+(spelling "fmt.println(").length) arg
    return {(r.push (.share site op)) with prints := true}
  let [name,op,rhs] := b.splitOn 32 | none
  if name == spelling "if" || name == spelling "for" then
    guard (rhs == [123])
    let test ← shareTest env ns op
    return r.openScope (if name == spelling "if" then .yes here test else .loop here test)
  guard (ticketName name && name != ns)
  let isDecl := op == [58,61] || op == [58,62]
  let old := env.lookup name
  guard (if isDecl then old.isNone else op == [61] && old.isSome)
  let dst ← if isDecl then some lo else old.map (·.site.2.1)
  if let some arg := shareCall ns rhs "copy_slice" then
    let (src,⟨.slice,0⟩,k) ← ticketType env arg | none
    guard (isDecl && op == [58,61] && (k == .read || k == .write))
    let v : Var := ⟨interval r.file lo name,false,true,false,.plain⟩
    let next := r.push (.share (atEnd rhs) (.copy src (.exported dst)))
    return {next with current.vars := (name,v)::env}
  let (kind,operation) ← shareRhs env ns rhs dst
  let next := r.push (.share (atEnd rhs) operation)
  if let some prev := old then
    guard (!prev.fixed && prev.kind == kind && !prev.slice)
    return next
  let v : Var := ⟨interval r.file lo name,op == [58,62],false,false,kind⟩
  return {next with current.vars := (name,v)::env}

def Reader.line (r : Reader) (start : Nat) (bytes : Bytes) : Option Reader := do
  let b := bytes.dropWhile (· == 32)
  if b.isEmpty then return r
  if let some (name,copy) := r.expectedGuard then
    guard (b == guardText name copy)
    return {r with expectedGuard := none}
  if b == [125] then return ← r.finish false
  if b == spelling "} else {" then return ← r.finish true
  guard (!r.current.returned)
  let lo := start + (bytes.length - b.length)
  let here := interval r.file lo b
  let env := r.current.vars
  let slot (v : Bytes) := variableAt env v true
  if let some ns := r.shared then
    if let some next := r.shareLine ns b lo then return {next with usedTicket := true}
  if b == spelling "context.allocator = basic.scoped_arena()" then
    guard r.basic
    let call := (r.file,lo + (spelling "context.allocator = ").length,here.2.2)
    return {(r.push (.arena call)) with installed := true}
  if b == spelling "return" then return {(r.push (.ret here)) with current.returned := true}
  if let some v := enclosed b (spelling "fmt.println(") [41] then
    return {(r.push (.print here (← atom env v))) with prints := true}
  if let some v := enclosed b (spelling "delete(") [41] then
    let a ← slot v
    -- Explicit free and deferred free can use a different allocator.
    -- Delegate these mixed scripts until the allocator argument is modeled.
    guard (!a.view && !r.basic)
    return r.push (.free here a.site.2.1 false)
  if let some v := enclosed b (spelling "defer delete(") [41] then
    let call := (r.file,lo+6,here.2.2)
    let a ← slot v
    -- Explicit free and deferred free can use a different allocator.
    -- Delegate these mixed scripts until the allocator argument is modeled.
    guard (!a.view && !r.basic)
    return r.push (.free call a.site.2.1 true)
  if let some layout := r.schema then
    if let some next := r.graphLine layout b lo then return next
  let tokens := b.splitOn 32
  let lhs :: rest := tokens | none
  if lhs == spelling "if" || lhs == spelling "for" then
    guard (rest.getLast? == some [123])
    let t ← condition env rest.dropLast
    return r.openScope (if lhs == spelling "if" then .yes here t else .loop here t)
  let atName := interval r.file lo lhs
  let rhsSite (terms : List Bytes) : Site :=
    (r.file,here.2.2 - (List.intercalate [32] terms).length,here.2.2)
  match rest with
  | [58,k] :: ts =>
    guard (k == 61 || k == 62)
    declare r lo lhs (k == 62) false ts (rhsSite ts)
  | [58] :: ty :: [k] :: ts =>
    guard (ty == spelling "int" && (k == 61 || k == 62))
    declare r lo lhs (k == 62) true ts (rhsSite ts)
  | [61] :: ts =>
    if let some v := enclosed lhs [] (spelling "[0]") then
      return r.push (.put atName (← slot v).site.2.1 (← term env ts))
    -- Rebind only an existing mutable view. It keeps no release
    -- authority and cannot prolong the underlying generation.
    if let [one] := ts then
      if let some source := enclosed one [] (spelling "[:]") then
        let dest ← slot lhs
        guard (r.basic && dest.view && !dest.fixed)
        return r.push (.alias atName dest.site.2.1 (← slot source).site.2.1)
    let dest ← variableAt env lhs false
    let next := r.push (← scalarRhs env (rhsSite ts) atName dest.site.2.1 ts)
    if !dest.fixed then return next
    return {next with errors := ⟨"check","binding-immutable",atName,[dest.site]⟩ :: r.errors}
  | _ => none

-- Exact ASCII subset. Unusual indentation cannot corrupt byte offsets.
-- Closing the main scope early or omitting any brace rejects the parse.
def header := "package main\nimport \"core:fmt\"\nmain :: proc() {\n"

def arenaHeader := "package main\nimport \"core:fmt\"\nimport \"thor:basic\"\nmain :: proc() {\n"

def sharedHeader (bytes : Bytes) : Option (Bytes × Bytes) := do
  let fixed := spelling "package main\nimport \"core:fmt\"\nimport "
  guard (fixed.isPrefixOf bytes)
  let line := (bytes.drop fixed.length).takeWhile (· != 10)
  let path := spelling "\"thor:shared\""
  let name ← if line == path then some (spelling "shared") else enclosed line [] ([32] ++ path)
  guard (ticketName name)
  return (name,fixed ++ line ++ spelling "\nmain :: proc() {\n")

structure Script where
  entry : Site
  statements : List Stmt
  errors : List Cause

def read (file : String) (bytes : Bytes) : Option Script := do
  let basic := (spelling arenaHeader).isPrefixOf bytes
  let layout := schema bytes
  let shared := sharedHeader bytes
  let pre := match layout with
    | some (_,n) => bytes.take n
    | none => (shared.map Prod.snd).getD (spelling (if basic then arenaHeader else header))
  let tailBytes := spelling "}\n"
  let raw ← enclosed bytes pre tailBytes
  guard (raw.getLast? == some 10)
  let lines := (raw.splitOn 10).dropLast
  let init : Reader := {file,basic,schema := layout.map Prod.fst,shared := shared.map Prod.fst}
  let (r,_) ← lines.foldlM (fun (data : Reader × Nat) line => do
    return (← data.1.line data.2 line,data.2 + line.length + 1)) (init,pre.length)
  guard (r.usedTicket == shared.isSome)
  guard (r.usedGraph == layout.isSome && r.expectedGuard.isNone)
  guard (r.parents.isEmpty && r.prints && r.installed == basic && r.errors.length ≤ 1)
  return ⟨(file,pre.length - 9,bytes.length - 1),r.current.reversed.reverse,r.errors.reverse⟩

end Production.Standard.Blocks
