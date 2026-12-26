import P3GeneralReference
import P3GeneralHostScalar
import P3GeneralDeterminism
import P3GeneralComprehend
import P3GeneralNestedSurface
import P3GeneralAggregateDelivery
import P3GeneralHelpers
import P3GeneralAllocation
import P3GeneralEnclosure
import P3GeneralQueries
import P3GeneralRowProgram

/- A partial source-to-tree relation for the fixed scalar domain.
   Use the original file headers, group structure and token spans.
   Do not call the compiler or inspect a prior reader's execution.
   Failure to construct a tree has no diagnostic or behavioral meaning. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

def displayArgument (s : Scope) (ts : Terms) : Option Expr := do
  let expr ← read s ts
  let ty := s.typeOf expr
  if let some t := ty then
    if t.members.isSome then
      return .primitive (← Calls.region ts) (.scalar (.enumText t)) [expr]
  if ty == some .duration then
    return .primitive (← Calls.region ts) (.scalar .durationText) [expr]
  if let some (.dynamicInts _) := ty then
    return .primitive (← Calls.region ts) (.dynamic (.view true)) [expr]
  return expr

-- A positional Odin any can refer to a place. Capture the address
-- once and dereference it at the print operation, after evaluating the
-- remaining arguments. A computed value must be captured immediately.
-- A subscript requiring runtime normalization computes a value, while
-- a constant offset into an addressable local can designate a place.
def fixedOffset (s : Scope) (base : Expr) (i : Int) : Option Nat := do
  if i ≥ 0 then return i.toNat
  guard (!s.here.catalogue.odinBounds)
  let .primitive _ .view [loc] := base | none
  let .cell (.fixed n _) ← s.shape loc | none
  let j := Calls.position n i
  guard (j ≥ 0 && j < n)
  return j.toNat

def addressOfArgument (s : Scope) (held e : Expr) : Option Passed := do
  if let .primitive p .load [loc] := e then
    match loc with
    | .name _ | .primitive _ (.fieldPlace _) _ | .primitive _ .dereference _ => pure ()
    | .primitive _ (.subscript _ .item) [base,.literal (.data (.number i))] =>
      guard (fixedOffset s base i.toInt).isSome
    | _ => none
    return ⟨loc,.primitive p .load [held],true⟩
  if let .primitive p (.observe native) [base,.literal (.data (.number i))] := e then
    let j ← fixedOffset s base i.toInt
    guard (j+1 < 2^63 && (← s.typeOf base) == .protectedSlice)
    let part := Resolved.Tree.primitive p (Operation.subscript native (.range true true))
      [base,integer j,integer (j+1)]
    return ⟨part,.primitive p (.observe native) [held,integer 0],true⟩
  let .primitive p op [.primitive q .load [loc]] := e | none
  match op with
  | .dynamic (.view _) | .dynamic .capacity | .length => pure ()
  | _ => none
  let .cell (.dynamicInts _) ← s.shape loc | none
  return ⟨loc,.primitive p op [.primitive q .load [held]],true⟩

def displayLine (s : Scope) (p : Site) (es : List Expr) : Expr :=
  let keys : List Callee := es.zipIdx.map fun (_,i) =>
    (p,[(toString i,⟨"any",[],[]⟩)])
  let captures := keys.zipWith (fun k e =>
    let x : Expr := .name k
    (addressOfArgument s x e).getD ⟨e,x,false⟩) es
  if captures.any (·.indirect) then
    .local keys (.list (captures.map Passed.save)) (.primitive p .println (captures.map Passed.use))
  else .primitive p .println es

def display (s : Scope) (xs : Terms) : Option Expr := do
  guard (!s.here.head.pureFn)
  let (p,key,args) ← imported s xs
  let args' := Choice.elements args.body
  if key == "core:fmt/print" then
    let [value] := args' | none
    let e ← expect (expression s s.here.weight) (.base (.info .text)) value
    return .primitive p .printText [e]
  -- The default basic.print separator and ending agree with println
  -- for the modeled positional values. Named options need their own rule.
  guard (key == "core:fmt/println" || key == "thor:basic/print")
  let [value] := args' | do
    guard (args'.length > 1)
    let es ← args'.mapM (displayArgument s)
    guard (← es.allM fun e => do pure ((← s.pack e).length == 1))
    if key == "core:fmt/println" then return displayLine s p es
    return .primitive p .println es
  if let [x] := grouped s.here.weight value then
    if Interpolation.tagged x then return ← transient s x p
  let e ← displayArgument s value
  let t ← s.typeOf e
  let op := if Records.includesRecord t then Operation.present s.here.catalogue.records s.here.catalogue.slots t else .println
  return .primitive p op [e]

-- A destination is captured before the right side. Whole-array
-- replacements write to the original place. Slice header immutability
-- must not be mistaken for ownership of the referenced storage.
def destination (s : Scope) (xs : Terms) : Option (Expr × Abi) :=
  writable s (expression s s.here.weight) xs

-- A single, statically named header assignment may replace a
-- protected reference. Keep the cell and its one release obligation.
-- The refined kind is available only in the sequential continuation.
def replaceHeader (s : Scope) (xs : Terms) : Option (String × Local × Expr) := do
  let [lhs,rhs] := Calls.split "=" xs | none
  let [root]::rest := Calls.split "." lhs | none
  let d ← s.names.lookup root.text
  guard (!d.fixed && !rest.isEmpty)
  let .cell (.guarded shape _) := d.kind | none
  let (_,rev) ← rest.foldlM (fun (t,rev) part => do
    let [x] := part | none
    let .record parent := t | none
    let f ← getField s.here.catalogue parent x
    return (f.ty,f::rev)) (Calls.Ty.record shape,([] : List Calls.Field))
  let val ← expect (expression s s.here.weight) (.base .slice) rhs
  let p ← Calls.region lhs
  let expr : Expr := .primitive p (.replaceView rev.reverse) [.name d.key,val]
  let kind ← s.shape expr
  return (root.text,⟨(p,[]),kind,false⟩,expr)

-- A blank consumes a result, including all its effects. Return one
-- extra Boolean with a discardable operand. It belongs to the selected
-- branch, so cleanup need not evaluate the condition or the value again.
def forDiscard (s : Scope) : Nat → Reader
  | 0 => fun _ _ => none
  | n+1 => fun goal xs => do
    let body := grouped s.here.weight xs
    let parse := expression s s.here.weight
    if branches body then return ← branching s parse (forDiscard s n) goal body
    if body.any (·.text == "?") then return ← ternary parse (forDiscard s n) goal body
    if Choice.tagged body then return ← forDiscard s n goal (← selectedTerms s body)
    if let [token] := body then
      if Interpolation.tagged token then
        let (manual,v) ← buildText s token
        return .term (.list [v,.literal (.data (.flag (!manual)))])
    -- Discarding an owned comprehension still materializes it. It
    -- has no automatic literal lifetime, even for a set result.
    if let some (dest,node) := Calls.Gather.destination body then
      if node.body.any (·.text == "for") then
        guard (!s.here.head.pureFn)
        let e ← gather s dest node
        return .term (.list [e,.literal (.data (.flag false))])
    let e ← (← parse goal body).tree
    let _ ← s.typeOf e
    let temporary := match e with
      | .primitive _ .integerSet _ => true
      | _ => false
    return .term (.list [e,.literal (.data (.flag temporary))])

structure Projected where
  -- Include even the unused positions when comparing branch types.
  full : Returns
  result : Expr

def resultKey (p : Site) (i : Nat) (role : String) : Callee :=
  (p,[(toString i,⟨role,[],[]⟩)])

-- Capture the entire row before releasing anything, then consume its
-- discarded temporaries in source order. A single invocation returning
-- a pack has its own ownership convention and must run just once.
def projectRow (s : Scope) (all : Terms) (mask : List Bool) : Option Projected := do
  let parse := expression s s.here.weight
  if all.any Calls.Results.keyword then
    let lhs := all.takeWhile (!Calls.Results.keyword ·)
    let op ← optional s parse all (some mask)
    let producer ← (parse none lhs).bind Operand.tree
    return ⟨(← s.pack (demandPair producer)).dropLast,op⟩
  let p ← Calls.region all
  let parts := Calls.arguments all
  let keys := mask.zipIdx.map fun (_,i) => resultKey p i "result"
  let use : Expr := .list ((keep keys mask).map Resolved.Tree.name)
  if parts.length == 1 && mask.length > 1 then
    let v ← read s all
    let producer := if mask.length == 2 then demandPair v else v
    let full ← s.pack producer
    guard (full.length == mask.length)
    return ⟨full,.local keys producer use⟩
  guard (parts.length == mask.length)
  let mut full : Returns := []
  let mut saved : List Callee := []
  let mut values : List Expr := []
  let mut drops : List Expr := []
  for ((part,blank),i) in (parts.zip mask).zipIdx do
    let k := resultKey p i "result"
    saved := k::saved
    if blank then
      let v ← (forDiscard s s.here.weight none part).bind Operand.tree
      let [.value ty,.value (.base .bool)] ← s.pack v | none
      let flag := resultKey p i "temporary"
      saved := flag::saved
      full := .value ty::full
      values := v::values
      if ty == .base (.info .text) || ty == .base (.table .keys) then
        let site ← Calls.region part
        let release : Expr := .primitive site .release [.name k]
        drops := .conditional (.name flag) release (.list [])::drops
    else
      let v ← (retainedText s s.here.weight none part).bind Operand.tree
      full := .value (← s.typeOf v)::full
      values := v::values
  let tail := drops.foldl (fun body drop => .thenDo drop body) use
  return ⟨full.reverse,.local saved.reverse (.list values.reverse) tail⟩

-- Result types must agree before removing blank positions. Assignment
-- can also select a break. A nonreturning arm has no output signature.
def projectedSwitch (s : Scope) (rhs : Terms) (mask : List Bool)
    (store : Option (Site × List Expr)) : Option Expr := do
  let d ← decision s (expression s s.here.weight) rhs
  let mut types : Option Returns := none
  let mut arms : TestsAndBodies := []
  for (test,body) in d.rows do
    let [row] := Choice.statements body | none
    if row.map Calls.Node.text == ["break"] then
      guard store.isSome
      arms := (test,.list [])::arms
    else if let some done := stoppingArm s body then
      arms := (test,done)::arms
    else
      let pack ← projectRow s (grouped s.here.weight row) mask
      guard (types.all (· == pack.full))
      types := some pack.full
      let work := match store with
        | some (p,dst) => Resolved.Tree.assign p dst [pack.result]
        | none => pack.result
      arms := (test,work)::arms
  guard types.isSome
  d.total arms.reverse

def selectedPack (s : Scope) (all : Terms) (mask : List Bool) : Option Expr := do
  if startsSwitch all then return ← projectedSwitch s all mask none
  return (← projectRow s all mask).result

def storedSwitch (s : Scope) (p : Site) (places : List Terms) (dst : List (Expr × Abi)) (rhs : Terms) :
    Option Expr := do
  let parse := expression s s.here.weight
  let mask := places.map isDiscard
  let keys ← (keep places mask).mapM fun xs => do
    let site ← Calls.region xs
    return ((site,[]) : Callee)
  guard (keys.length == dst.length && decide keys.Nodup)
  if mask.any id then
    let work ← projectedSwitch s rhs mask (some (p,keys.map Resolved.Tree.name))
    return .local keys (.list (dst.map Prod.fst)) work
  let d ← decision s parse rhs
  let arms ← d.rows.mapM fun (test,body) => do
    if let [[key]] := Choice.statements body then
      if key.text == "break" then return (test,(.list [] : Expr))
    if let some stop := stoppingArm s body then return (test,stop)
    let e ← resultRow (retainedText s s.here.weight) (some (dst.map Prod.snd)) body
    return (test,(.assign p (keys.map Resolved.Tree.name) [e] : Expr))
  return .local keys (.list (dst.map Prod.fst)) (← d.total arms)

def assignment (s : Scope) (lhs rhs : Terms) : Option Expr := do
  let places := Calls.arguments lhs
  let mask := places.map isDiscard
  let dst ← (keep places mask).mapM (destination s)
  guard (!places.isEmpty)
  let original := rhs
  let rhs ← selectedTerms s rhs true
  -- A static exit still evaluates the destinations once, even
  -- when the selected arm terminates without producing values.
  let exit := if rhs.map Calls.Node.text == ["break"] then some (.list [] : Expr)
    else stoppingArm s rhs
  if let some done := exit then
    guard (Choice.tagged (grouped s.here.weight original))
    let keys ← (keep places mask).mapM fun part => do
      return ((← Calls.region part,[]) : Callee)
    guard (decide keys.Nodup)
    return .local keys (.list (dst.map Prod.fst)) done
  let all := grouped s.here.weight rhs
  if startsSwitch all then
    return ← storedSwitch s (← Calls.region lhs) places dst all
  if mask.any id then
    return .assign (← Calls.region lhs) (dst.map Prod.fst)
      [← selectedPack s all mask]
  let vs ← supply s (dst.map Prod.snd) rhs
  return .assign (← Calls.region lhs) (dst.map Prod.fst) vs

-- The place and RHS are captured once, in that order. The load belongs
-- after the RHS. Only the chosen arithmetic operation sees the storage
-- representation, and assignment sees the original declared identity.
def scalarUpdate (p : Site) (t : Abi) (sym : String) (dest value : Expr) : Option Expr := do
  let key : Callee := (p,[("place",⟨"compound",[],[]⟩)])
  let rhs : Callee := (p,[("rhs",⟨"compound",[],[]⟩)])
  let x := relabel p t t.storage (.primitive p .load [.name key])
  let y := relabel p t t.storage (.name rhs)
  let op ← match ← t.reprOf with
    | .word _ | .integer => do
      guard (["+", "-", "*", "/", "%"].contains sym)
      pure (Operation.scalar (.calculate sym))
    | .binary _ => do
      if sym == "/" then pure Operation.floatDivide
      else
        guard (["+", "-", "*"].contains sym)
        pure (Operation.binary (← Calls.infixOp sym))
    | .flag => none
  let result := relabel p t.storage t (.primitive p op [x,y])
  return .local [key,rhs] (.list [dest,value]) (.assign p [.name key] [result])

def action (s : Scope) (xs : Terms) : Option Expr := do
  if let [lhs,rhs] := Calls.split "=" xs then return ← assignment s lhs rhs
  if let some (lhs,sym,rhs) := ["+","-","*","/","%","%%","&","&~","|","~","<<",">>"].findSome?
      (fun sym => match Calls.split (sym ++ "=") xs with
      | [lhs,rhs] => some (lhs,sym,rhs) | _ => none) then
    let (dst,ty) ← destination s lhs
    if let .big _ := ty then
      let p ← Calls.region lhs
      let value ← expect (expression s s.here.weight) ty rhs
      guard (sourceDomain sym value)
      let operation := Big.Op.binary sym
      return compound p (.exactOp operation) dst value
    if ty != .base .int then
      return ← scalarUpdate (← Calls.region lhs) ty sym dst (← expect (expression s s.here.weight) ty rhs)
    let op ← [("+",Calls.Op.add),("-",.sub),("*",.mul)].lookup sym
    return update (← Calls.region lhs) op dst (← expect (expression s s.here.weight) ty rhs)
  if let some drop := freeLocal s xs then return drop
  if let some e := numericCall s (expression s s.here.weight) xs then
    guard ((← s.pack e).isEmpty)
    return e
  if let some print := display s xs then return print
  if let some call := sequenceCall s (expression s s.here.weight) xs then return call
  let [f,args] := xs | none
  -- This reader admits only ordinary checked requests. Do not erase
  -- an assertion's condition here or intercept a user-defined call.
  let builtin := args.text == "(" && builtinName s f.text
  if builtin && ["append","resize","reserve","clear","pop"].contains f.text then
    let work ← dynamicCall s (expression s s.here.weight) f args
    if f.text == "append" || f.text == "pop" then
      return .assign f.site [.literal .discard] [work]
    return work
  if f.text == "copy" && builtin then
    let work ← copyCall s (expression s s.here.weight) f args
    return .assign f.site [.literal .discard] [work]
  if f.text == "assert" && builtin then
    let [condition] := Choice.elements args.body | none
    let test ← expect (expression s s.here.weight) (.base .bool) condition
    return .conditional test (.list []) (.trapAt (Calls.span f.site args.site) "assertion failed")
  if f.text == "panic" && builtin then
    let [arg] := args.body | none
    let text ← Constants.literal arg.text
    return .trapAt (Calls.span f.site args.site) (← ThorFrontLex.decode text.bytes)
  (← invoke s (expression s s.here.weight) f args).tree

-- Choose storage from the declared or inferred type. Storing an
-- integer array allocates one activation-local block. A value read is
-- a snapshot, a range takes a view, and exiting retires the block.
-- Each slot uses a stable dictionary of the possible declaration keys
-- of its signature. A dictionary entry by itself is never a call edge.
-- A literal that actually introduces a key is followed by discovery.
def binding (table : Table) (c : Calls.Catalogue) (p : Site) (immutable : Bool) (ty : Abi) (value : Expr) :
    Option (K × Expr) := do
  if immutable && Records.includesRecord ty then
    let frozen ← Records.freeze c ty
    if frozen == ty then return (.value ty,value)
    return (.value frozen,.primitive p (.seal c.records) [value])
  match ty with
  | .named .. | .nativeWord _ | .floating _ =>
    if immutable then return (.value ty,value)
    return (.cell ty,.primitive p (.scalarCell ty) [value])
  | .dynamicInts _ => return (.cell (.dynamicInts immutable),
      .primitive p (.dynamic (.localHeader immutable)) [value])
  | .big _ => return (.cell ty,.primitive p (.exactOp .localValue) [value])
  | .guarded shape _ => return (.cell ty,.primitive p (.localCell (.record shape)) [value])
  | .base (.callback a) =>
    if immutable then return (.value ty,value)
    let targets := table.filterMap fun (_,h) => enclosedTarget (some a) h
    return (.cell ty,.primitive p (.localCallback a targets) [value])
  | .fixed _ (.base .int) => return (.cell ty,.primitive p .localArray [value])
  | .base .int | .base .bool | .base (.info .text) | .base (.record _) =>
    if immutable then return (.value ty,value)
    let .base t := ty | none
    return (.cell ty,.primitive p (.localCell t) [value])
  | .rows level locked =>
    if immutable then return (.value (.rows level true),.primitive p .protect [value])
    guard (!locked)
    return (.value ty,value)
  | .base .slice | .protectedSlice =>
    if immutable then return (.value .protectedSlice,.primitive p .protect [value])
    guard (ty != .protectedSlice)
    return (.value ty,value)
  | _ => return (.value ty,value)

-- Keep mathematical constants unconverted until a consuming context.
-- For an aggregate, check formation before adding it to the scope,
-- including when the source never subsequently uses the declaration.
def addConstant (s : Scope) (name : Calls.Node) (rhs : Terms) : Option Scope := do
  if let [node] := rhs then
    if node.text == "[" && node.body.any (·.text == "for") then
      guard (name.text == "_" || available s name)
      let tree ← gather {s with staticBinding := true} none node
      let .array xs ← s.stagedValue tree | none
      if name.text == "_" then return s
      let v := Resolved.Tree.primitive node.site (Operation.construct xs.length (.base .int))
        (xs.map .literal)
      return {s with consts := (name.text,.term v)::s.consts}
  if name.text == "_" then
    let v ← expression {s with staticBinding := true} s.here.weight none rhs
    if let .term e := v then guard (constant e && (s.typeOf e).isSome)
    return s
  guard (available s name)
  if let some q := Query.localQuery {s with staticBinding := true} rhs then
    let types ← Query.add s.here.catalogue name.text (Records.localName name.text name.site) q
    return {s with here := {s.here with catalogue := types}}
  if let [key,body] := rhs then
    if key.text == "struct" then
      guard (body.text == "{")
      let c := s.here.catalogue
      let localTypes ← recordDeclaration c name.text (Records.localName name.text name.site) body.body
      return {s with here := {s.here with catalogue := localTypes}}
  if rhs.head?.any (·.text == "enum") then
    let c := s.here.catalogue
    let t ← enumDeclaration c (staticCases s) s.here.weight (Records.localName name.text name.site) rhs.tail
    let catalogue := {c with scalars := (name.text,t)::c.scalars}
    return {s with here := {s.here with catalogue}}
  let v ← expression {s with staticBinding := true} s.here.weight none rhs
  if let .term e := v then guard (constant e && (s.typeOf e).isSome)
  return {s with consts := (name.text,v)::s.consts}

def initializer (s : Scope) (name : Calls.Node) (terms : Terms) : Option (Scope × Local × Expr) := do
  guard (available s name)
  let written := terms.takeWhile fun x => !["=",">"].contains x.text
  let suffix := terms.drop written.length
  let imm := suffix.head?.any (·.text == ">")
  let (s,declared) ← if written.isEmpty then pure (s,none) else do
    if let some q := Query.localQuery s written then
      let key := Records.localName "#anonymous" name.site
      let (catalogue,t) ← Query.describe s.here.catalogue key q.results
      pure ({s with here := {s.here with catalogue}},some t)
    else pure (s,some (← scopedType s written))
  let value ← match suffix with
    | [] => do
      let ty ← declared
      pure (Resolved.Tree.primitive name.site (.initialize ty) [])
    | _::rhs => do
      guard (!rhs.isEmpty)
      let some ty := declared | read s rhs
      let v ← expect (expression s s.here.weight) ty rhs
      pure (.primitive name.site (.ascribe ty) [v])
  let ty ← s.typeOf value
  let (kind,init) ← binding s.headers s.here.catalogue name.site imm ty value
  return (s,⟨(name.site,[]),kind,imm⟩,init)

def enterLocal (d : Local) (init rest : Expr) : Expr :=
  let body := match d.kind with
    | .cell _ => Resolved.Tree.ensure rest (.primitive d.key.1 .retire [.name d.key])
    | _ => rest
  .local [d.key] init body

abbrev Slots := List (String × Local × Expr)

def openSlots (s : Scope) (xs : Slots) : Scope :=
  {s with names := xs.map (fun r => (r.1,r.2.1)) ++ s.names}

def surround (xs : Slots) (body : Expr) :=
  xs.foldr (fun x tail => enterLocal x.2.1 x.2.2 tail) body

-- The temporary keys use an empty span at the end of each identifier.
-- Real binders have nonempty spans. Bind all values before allocating
-- the first writable slot, so no declaration is visible on the RHS.
def savedKey (x : Calls.Node) : Callee := ((x.site.1,x.site.2.2,x.site.2.2),[])

structure Batch where
  saved : List Callee
  values : Expr
  slots : Slots
  automatic : List (Callee × Callee)

-- Result positions are captured before any binding becomes visible.
-- Register only the marked positions, in declaration order. The saved
-- value is the cleanup operand even when the visible header is locked.
def Batch.enter (b : Batch) (body : Expr) : Expr :=
  let tail := b.slots.foldr (fun x rest =>
    let d := x.2.1
    let cleanup := match b.automatic.lookup d.key with
      | none => rest
      | some key => Resolved.Tree.ensure rest (.primitive d.key.1 .release [.name key])
    enterLocal d x.2.2 cleanup) body
  .local b.saved b.values tail

def batch (s : Scope) (lhs rest : Terms) : Option Batch := do
  let written := rest.takeWhile fun x => !["=",">"].contains x.text
  let suffix := rest.drop written.length
  let imm := suffix.head?.any (·.text == ">")
  let declared ← if written.isEmpty then some none else (scopedType s written).map some
  let parts ← (Calls.arguments lhs).mapM fun part => do
    let x::rest := part | none
    guard (x.text == "_" || available s x)
    let autoRelease := !rest.isEmpty
    if autoRelease then
      guard (!s.here.head.pureFn && x.text != "_" && written.isEmpty &&
        !suffix.isEmpty && rest.map Calls.Node.text == ["~"])
    return (x,autoRelease)
  let allNames := parts.map Prod.fst
  let marked := parts.filterMap fun (x,on) => if on then some x.site else none
  guard (allNames.length > 1)
  let mask := allNames.map (·.text == "_")
  let names := keep allNames mask
  guard (!names.isEmpty && decide (names.map Calls.Node.text).Nodup)
  let vs ← match suffix with
    | [] => do
      let ty ← declared
      guard (!mask.any id)
      pure (names.map fun x => Resolved.Tree.primitive x.site (.initialize ty) [])
    | _::rhs => do
      guard (!rhs.isEmpty)
      let rhs ← selectedTerms s rhs
      if marked.isEmpty && mask.any id then
        pure [← selectedPack s (grouped s.here.weight rhs) mask]
      else if let some ty := declared then
        supply s (List.replicate names.length ty) rhs
      else do
        let vs ← (Calls.arguments rhs).mapM fun part =>
          (retainedText s s.here.weight none part).bind Operand.tree
        pure (if vs.length == 1 && allNames.length == 2 then vs.map demandPair else vs)
  let kinds ← s.pack (.list vs)
  guard (declared.all fun ty => kinds.all (· == .value ty))
  let positions := if marked.isEmpty then names else allNames
  guard (kinds.length == positions.length)
  -- Expand each producer according to its checked arity. A discarded
  -- component must consume a position, without registering a release.
  if !marked.isEmpty then
    let origins ← vs.mapM fun e => do
      return List.replicate (← s.pack e).length (produced e)
    for (x,ok) in positions.zip origins.flatten do
      if marked.contains x.site then guard ok
  let kept := if marked.isEmpty then kinds else keep kinds mask
  let slots ← (names.zip kept).mapM fun (x,k) => do
    let .value ty := k | none
    let raw : Expr := .name (savedKey x)
    let value ← if marked.contains x.site then do
        guard (ty == .base .slice)
        pure (Resolved.Tree.primitive x.site .scopedOwner [raw])
      else pure raw
    let (kind,init) ← binding s.headers s.here.catalogue x.site imm ty value
    pure (x.text,Local.mk (x.site,[]) kind imm,init)
  let automatic := names.filterMap fun x =>
    if marked.contains x.site then some ((x.site,[]),savedKey x) else none
  return ⟨positions.map savedKey,.list vs,slots,automatic⟩

def resultSlots (table : Table) (h : Header) : Option Slots := do
  let names := h.head.outputs.filterMap (·.binder)
  if names.isEmpty then return []
  guard (names.length == h.head.outputs.length)
  h.head.outputs.mapM fun r => do
    let some (name,p) := r.binder | none
    let (k,init) ← binding table h.catalogue p false r.type (.primitive p (.initialize r.type) [])
    let .cell _ := k | none
    return (name,⟨(p,[]),k,false⟩,init)

-- For the single-result pure record fragment the body checker allows
-- only lexical retirement on exit. No pending user cleanup can observe
-- or replace this result between here and delivery to the caller.
def prepareResult (s : Scope) (p : Site) (vs : List Expr) : Option (List Expr) := do
  if !s.here.head.pureFn then return vs
  let [.base (.record shape)] := s.here.head.outputs.map Result.type | return vs
  let c := s.here.catalogue
  if !(← RecordDelivery.managed c (.base (.record shape))) then return vs
  let [v] := vs | none
  return [.primitive p (.promoteFields c.records shape) [v]]

def exit (s : Scope) (p : Site) (rhs : Terms) : Option Expr := do
  let outputs := s.here.head.outputs
  let slots : List Expr := outputs.filterMap (fun r => r.binder.map fun b => Resolved.Tree.name (b.2,[]))
  if rhs.isEmpty then
    guard (slots.length == outputs.length)
    return .ret p (← prepareResult s p (slots.map fun slot => .primitive p .load [slot]))
  let vs ← if outputs.map Result.type == [.base (.info .text)] then do
      let [term] := Calls.arguments rhs | none
      pure [← expect (retainedText s s.here.weight) (.base (.info .text)) term]
    else contextSupply s (outputs.map Result.type) rhs
  let vs ← prepareResult s p vs
  if slots.isEmpty then return .ret p vs
  return .namedReturn p slots vs

def lateAction (s : Scope) (rest : Terms) : Option Expr := do
  -- A direct assignment to a named result is diagnosed. Compound
  -- updates change the local slot observed by later cleanup only.
  if let [lhs,_] := Calls.split "=" rest then
    let names := s.here.head.outputs.filterMap (fun r => r.binder.map Prod.fst)
    guard (!(Calls.arguments lhs).any fun g =>
      (grouped s.here.weight g).head?.any fun x => names.contains x.text)
  action s rest

-- Use the exiting shape of an exhaustive statement switch only if
-- control cannot enter or leave the arm by a local switch jump.
def localJump : Nat → Terms → Bool
  | 0,xs => !xs.isEmpty
  | n+1,xs => xs.any fun x => x.text == "break" || x.text == "fallthrough" ||
      (x.text == "{" && localJump n x.body)

def statementsSwitch (d : Decision) (parse : List Terms → Option Expr) (weight : Nat) :
    Option Expr := do
  let arms ← d.rows.mapM fun (test,row) => do return (test,← parse (Choice.statements row))
  if arms.any (·.1.isNone) && !d.rows.any (fun row => localJump weight row.2) then
    return ← d.total arms
  return d.close (.statementSwitch d.site arms)

-- A slice literal is not an owning make, even when the binding is
-- writable. Keep the ticket separate from every source-visible header.
-- The hidden local encloses the whole continuation, including its defers.
def literalBinding (s : Scope) (xs : Terms) : Option OwnedBinding := do
  let name::colon::rest := xs | none
  guard (colon.text == ":" && available s name)
  let written := rest.takeWhile fun x => !["=",">"].contains x.text
  let sep::rhs := rest.drop written.length | none
  let imm := sep.text == ">"
  let annotated := !written.isEmpty
  if annotated then guard (scopedType s written == some (.base .slice))
  let lit ← sliceLiteral s (expression s s.here.weight) rhs annotated
  let key : Callee := (name.site,[])
  let ty := if imm then Abi.protectedSlice else Abi.base .slice
  let d : Local := ⟨key,.value ty,imm⟩
  let next := {s with names := (name.text,d)::s.names}
  if lit.items.isEmpty then
    let zero : Expr := .primitive lit.site (.initialize (.base .slice)) []
    let value := if imm then Resolved.Tree.primitive lit.site .protect [zero] else zero
    return ⟨next,.local [key] value⟩
  if imm then
    if let some words := lit.words then
      let image : Expr := .primitive lit.site (.readOnlyInts s.here.head.key.2 words) []
      return ⟨next,.local [key] image⟩
  let hidden : Callee := (lit.site,[])
  let view : Expr := .primitive lit.site .view [.name hidden]
  let value := if imm then Resolved.Tree.primitive lit.site .protect [view] else view
  return ⟨next,fun body => .local [hidden] lit.backing
    (.ensure (.local [key] value body) (.primitive lit.site .retire [.name hidden]))⟩

-- A static declaration belongs to its entire lexical block. Hide
-- outer spellings only in this child. Retain the layouts and the
-- identity of values already typed in the parent. A nested procedure
-- would need a new entry in the call graph, not just a header.
def lexicalBlock (s : Scope) (rows : List Terms) : Option (Scope × List Terms) := do
  if !rows.any Lexical.fixed then return (s,rows)
  guard (!rows.any Lexical.procedure)
  let names := (← (rows.filter Lexical.fixed).mapM Lexical.declaredNames).flatten
  let types := s.here.catalogue
  let visible := {types with
    names := types.names.filter (fun x => !names.contains x.1)
    scalars := types.scalars.filter (fun x => !names.contains x.1)}
  let inner := {s with
    names := s.names.filter (fun x => !names.contains x.1)
    here := {s.here with catalogue := visible}}
  let g ← Lexical.openGroup addConstant inner rows
  return (g.scope,g.statements)

-- Runtime initializers see the preceding environment of a block
-- whose static declarations have already been resolved.
def block (s : Scope) : Nat → Bool → List Terms → Option Expr
  | 0,_,_ => none
  | _+1,_,[] => some (.list [])
  | n+1,atRoot,xs::tail => do
    let head::rest := xs | none
    let child := fun (scope : Scope) (rows : List Terms) => do
      let (inside,work) ← lexicalBlock scope rows
      block inside n false work
    -- A lexical block closes its own bindings and deferred actions
    -- before evaluating the rest in the incoming scope. In final fn
    -- position leave a braced result to contextual typing below.
    if head.text == "{" && rest.isEmpty && !(atRoot && tail.isEmpty && s.here.head.pureFn) then
      let work ← child {s.nested with fallAt := none} (Choice.statements head.body)
      return .thenDo work (← block s n atRoot tail)
    if ["break","continue","fallthrough"].contains head.text then
      guard (rest.isEmpty && tail.isEmpty)
      if head.text == "break" then return .leave head.site (← s.breakAt)
      if head.text == "continue" then return .again head.site (← s.loopAt)
      return .fall head.site (← s.fallAt)
    if head.text == "switch" || partialSelector xs then
      if atRoot && tail.isEmpty && s.here.head.pureFn then
        if let some e := exit s (← Calls.region xs) xs then return e
      let d ← decision s (expression s s.here.weight) xs
      let inner := {s with breakAt := some d.site,fallAt := some d.site}
      let work ← statementsSwitch d (child inner.nested) s.here.weight
      return .thenDo work (← block s n atRoot tail)
    if head.text == "for" then
      -- A single-statement body consumes only this statement. In
      -- particular a name it introduces cannot reach the next row.
      let header := rest.takeWhile (·.text != "do")
      if let _::single := rest.drop header.length then
        guard (!single.isEmpty)
        let control ← cycle s.nested head.site header
        let work ← child control.bodyScope.nested [single]
        return .thenDo (control.close work) (← block s n atRoot tail)
      -- The two header semicolons split the initializer, condition
      -- and post into consecutive rows. The new slot is local to the
      -- loop, including the post reached through a continue.
      if !rest.getLast?.any (·.text == "{") then
        let name::colon::rhs := rest | none
        guard (colon.text == ":")
        let test::post::after := tail | none
        let body ← post.getLast?
        guard (body.text == "{" && !post.dropLast.isEmpty)
        let (typed,localVar,init) ← initializer s.nested name rhs
        let inside := {typed with
          names := (name.text,localVar)::s.names
          loopAt := some head.site
          breakAt := some head.site
          fallAt := none}
        let work ← child inside.nested (Choice.statements body.body)
        let loop := Resolved.Tree.loop head.site (← read inside test) work (← action inside post.dropLast)
        return .thenDo (enterLocal localVar init loop) (← block s n atRoot after)
      let body ← rest.getLast?
      guard (body.text == "{")
      let control ← cycle s.nested head.site rest.dropLast
      let work ← child control.bodyScope.nested (Choice.statements body.body)
      return .thenDo (control.close work) (← block s n atRoot tail)
    if head.text == "when" then
      let test := rest.takeWhile (·.text != "{")
      let yes::extra := rest.drop test.length | none
      let (other,after) := match extra,tail with
        | [],(kw::more)::rows => if kw.text == "else" then (kw::more,rows) else ([],tail)
        | _,_ => (extra,tail)
      let no ← match other with
        | [] => some []
        | kw::fallback => do
          guard (kw.text == "else")
          if let [body] := fallback then
            guard (body.text == "{")
            pure (Choice.statements body.body)
          else
            guard (fallback.head?.any (·.text == "when"))
            pure [fallback]
      let .flag choice ← selection s s.here.weight test | none
      let rows := if choice then Choice.statements yes.body else no
      return ← block s n atRoot (rows ++ after)
    if head.text == "if" then
      let test := rest.takeWhile (·.text != "{")
      let yes::after := rest.drop test.length | none
      let condition ← read s test
      let left ← child {s.nested with fallAt := none} (Choice.statements yes.body)
      let right ← match after with
        | [] => some (.list [])
        | [kw,no] => do
          guard (kw.text == "else" && no.text == "{")
          child {s.nested with fallAt := none} (Choice.statements no.body)
        | _ => none
      return .thenDo (.conditional condition left right) (← block s n atRoot tail)
    if head.text == "return" then
      guard tail.isEmpty
      return ← exit s head.site rest
    if (StaticGroup.parse xs).isSome then
      let next ← Lexical.constants addConstant (Lexical.pendingCost [xs]) s [xs]
      return ← block next n atRoot tail
    -- A single marked name requires an inferred initializer, just
    -- like a marked position in a batch. Check before choosing any
    -- specialized consumer, including the string-header rule.
    if let marker::colon::more := rest then
      if marker.text == "~" && colon.text == ":" then
        guard (head.text != "_" && more.head?.any (fun t => t.text == "=" || t.text == ">"))
    if let some d := textBinding s xs <|> gatherBinding s xs <|> RowSource.literal s xs <|> literalBinding s xs then
      return d.close (← block d.inside n atRoot tail)
    if let [lhs,rhs] := Calls.split ":" xs then
      if lhs.any (·.text == ",") then
        let b ← batch s lhs rhs
        let inside := openSlots s b.slots
        let next ← block {inside with explicitOwners := b.automatic ++ inside.explicitOwners} n atRoot tail
        return b.enter next
    if let tilde::colon::more := rest then
      if tilde.text == "~" && colon.text == ":" then
        let (s,d,init) ← initializer s head more
        let next ← block {s with names := (head.text,d)::s.names} n atRoot tail
        if let .cell (.dynamicInts _) := d.kind then
          -- A resize can replace the backing after the declaration.
          -- Read the final header when cleanup actually runs.
          let current : Expr := .primitive head.site .load [.name d.key]
          let release : Expr := .primitive head.site .release [current]
          return enterLocal d (.primitive head.site .scopedOwner [init]) (.ensure next release)
        let .cell (.big _) := d.kind | none
        let drop : Expr := .primitive head.site (.exactOp .destroy) [.name d.key]
        return enterLocal d init (.ensure next drop)
    if let colon::more := rest then
      if colon.text == ":" then
        if let sep::rhs := more then
          if sep.text == ":" then
            return ← block (← addConstant s head rhs) n atRoot tail
        let (s,d,init) ← initializer s head more
        let next ← block {s with names := (head.text,d)::s.names} n atRoot tail
        return enterLocal d init next
    if atRoot && tail.isEmpty && s.here.head.pureFn && head.text != "defer" then
      return ← exit s (← Calls.region xs) xs
    if head.text == "defer" then return .ensure (← block s n atRoot tail) (← lateAction s rest)
    if let some (name,d,init) := replaceHeader s xs then
      let next ← block {s with names := (name,d)::s.names} n atRoot tail
      return .local [d.key] init next
    return .thenDo (← action s xs) (← block s n atRoot tail)

-- A compile-time value is recovered only from a typed key. The
-- calling declaration cannot supply any additional constants.
def bindings (h : Header) (key : Callee) : Option (List (String × Operand)) := do
  guard (key.1 == h.head.key.1 && key.2.map Prod.fst == h.staged)
  if !h.head.key.2.isEmpty then
    guard (h.head.key == key)
  -- Static values share the key with specialized types and inferred
  -- permission tags. Only actual value inputs enter the term scope.
  let values := key.2.filter fun row => !row.1.startsWith "$" && !row.1.startsWith "#ro." && !row.1.startsWith "#up."
  values.mapM fun (name,value) => do
    let f ← h.head.inputs.find? (·.name == name)
    let .base t := f.param.type | none
    match ← Calls.decode t value with
    | .number n => return (name,.exact (.whole n.toInt))
    | .flag b => return (name,.exact (.flag b))
    | .record raw => do
      guard (t == .info .text)
      return (name,.text ⟨← Calls.chunk (.record raw),some "string"⟩)
    | _ => none

-- 'using' introduces names for the existing fields. A pointer lends
-- places, a value lends read-only projections. Neither creates owners.
def exposedFields (s : Scope) : Option Slots := do
  let c := s.here.catalogue
  let mut slots : Slots := []
  for symbol in s.here.promoted do
    let d ← s.names.lookup symbol
    let (shape,byPtr) ← match d.kind with
      | .value (.pointer (.record r)) => some (r,true)
      | .value (.base (.record r)) => some (r,false)
      | _ => none
    for field in ← Records.fields c shape do
      let name := field.key
      guard ((s.names.lookup name).isNone && (s.consts.lookup name).isNone &&
        (slots.lookup name).isNone && (s.headers.lookup name).isNone)
      let id : Callee := (d.key.1,("#field." ++ name,⟨"using",[],[]⟩)::d.key.2)
      let tree := if byPtr then
          fieldLocation c d.key.1 field (.primitive d.key.1 .dereference [.name d.key])
        else fieldValue c d.key.1 field [] (.name d.key)
      let kind ← s.shape tree
      slots := (name,⟨id,kind,!byPtr⟩,tree)::slots
  return slots.reverse

def instanceBody (net : Lexical.Network) (entry : Lexical.Entry) (h : Header) (key : Callee)
    (stage : Lexical.Stage) : Option (Decl × Lexical.Network) := do
  let table := entry.visible
  let known ← bindings h key
  let ordinary ← h.globals.mapM globalValue
  let globals := ordinary ++ h.computed.map fun (k,v) => (k,Operand.term v)
  let head := h.instantiated key
  -- Check that every input of a fn has already been protected.
  if head.pureFn then
    for f in head.inputs do
      guard ((← Records.freeze h.catalogue f.param.type) == f.param.type)
    -- Direct record results are checked field by field on the closed
    -- graph. A fixed array of owners still needs an element rule.
    for r in head.outputs do
      if r.type != .base .slice && r.type != .base (.info .text) &&
          (Records.split r.type).isNone then
        guard ((← Records.freeze h.catalogue r.type) == r.type &&
          !(← Records.carriesText h.catalogue r.type))
  -- Check retained text and slice results together after closing the
  -- specialized call graph, including all possible runtime branches.
  let env : Locals := head.inputs.map fun f =>
    (f.name,⟨(f.binder,key.2),.value f.param.type,true⟩)
  let slots ← resultSlots table h
  let values := known ++ Lexical.inherited h entry.captured ++ globals
  let scope := openSlots ⟨table,{h with head},env,values,none,none,none,[],stage net,false,[]⟩ slots
  let borrowed ← exposedFields scope
  let group ← Lexical.openGroup addConstant (openSlots scope borrowed) (Choice.statements h.body)
  let active := {group.scope with stagedValue := stage (group.children ++ net)}
  let tree ← block active h.weight true group.statements
  -- Retiring a borrowed field here would retire the caller's storage.
  let tree := if borrowed.isEmpty then tree else
    Resolved.Tree.local (borrowed.map fun x => x.2.1.key) (.list (borrowed.map fun x => x.2.2)) tree
  return (⟨head,surround slots tree⟩,group.children)

-- Close over retained calls, including BOTH branches of a runtime
-- conditional. A recursive call to an existing key needs no expansion.
-- Nested declarations enter only the defining lexical group. Discovery
-- shares their checked bodies across calls with the same enclosing key.
-- Exhausting a search allowance cannot settle the source question.
abbrev Development := List Decl × Lexical.Network

def discover (stage : Lexical.Stage) : Nat → Lexical.Network → List Decl →
    List Callee → Option Development
  | 0,net,ds,ks =>
    if ks.all (fun k => ds.any fun d => d.head.key == k) then some (ds,net) else none
  | n+1,net,ds,ks => do
    let missing := ks.eraseDups.filter fun k => !ds.any (fun d => d.head.key == k)
    if missing.isEmpty then return (ds,net)
    let next ← missing.mapM fun k => do
      let entry ← Lexical.lookup net k
      instanceBody net entry (← resolveInstance entry.template k) k stage
    let more := next.map Prod.fst
    let children := next.flatMap Prod.snd
    let required := Lexical.initial children ++ more.flatMap fun d => refs d.body
    discover stage n (children ++ net) (ds ++ more) required

-- Match by declaration site, never the specialized instance suffix
-- or the spelling of the name. This includes protected-slice instances
-- as well as the original body of every unused ordinary procedure.
def restricted (hs : Table) (ds : Files) : List Callee :=
  let sites := hs.filterMap fun row =>
    if row.2.noAlloc.isSome then some row.2.head.key.1 else none
  ds.flatten.filterMap fun d =>
    if sites.contains d.head.key.1 then some d.head.key else none

def policies (hs : Table) (ds : Files) : Bool :=
  if hs.any (fun row => row.2.noAlloc.isSome) then
    Allocation.check (Allocation.extract ds) (restricted hs ds)
  else true

-- The same transitive closure and type checks serve package
-- initializers and local requests. A runtime caller cannot supply
-- a value to the host because inference starts in the empty scope.
def hostGraph (net : Lexical.Network) (stage : Lexical.Stage) (expr : Expr) :
    Option (Files × Bool) := do
  let keys := refs expr
  let (declarations,all) ← discover stage (net.map fun e => e.template.weight).sum net [] keys
  let hs := Lexical.catalogue all
  let ds := [declarations]
  guard (keys.all (connected ds) && RecordDelivery.check hs ds && policies hs ds && Helpers.check ds)
  let pureFn := keys.all fun key => (signature ds key).any (·.pureFn)
  return (ds,pureFn)

-- A nested request consumes one level when following a dependency
-- into a new body. Exhaustion leaves the source open. In particular
-- the reader cannot turn a cyclic demand into an ordinary call.
def stageCall : Nat → Lexical.Stage
  | 0,_,_ => none
  | n+1,net,e => do
    let (ds,pureFn) ← hostGraph net (stageCall n) e
    if Early.bare e then
      return .array (← Early.fixedResult ds e pureFn false 4000)
    Early.evaluate ds e pureFn true 4000

def localStage (table : Table) := stageCall (table.length + 1)

def declaration (table : Table) (h : Header) :=
  (instanceBody (Lexical.roots table) ⟨h,table,[]⟩ h h.head.key (localStage table)).map Prod.fst

-- Derive access candidates for helpers whose output does not alias
-- a protected input. This first pass never accepts a program. Specialized
-- bodies and all actual signatures still have to check together.
def independentResults (table : Table) : Table := Id.run do
  let inputs := table.filter fun (_,h) =>
    h.staged.isEmpty && h.variables.isEmpty &&
    h.head.signature.results.any Delivery.slice
  if inputs.isEmpty then return table
  let trials := inputs.filterMap fun (_,h) => declaration table h
  let candidates := trials.filter fun d => d.head.signature.results.length == 1
  let independent := Delivery.solve (inputs.map (·.2.head.key)) (candidates.length+1) candidates
  return table.map fun (sym,h) =>
    if independent.contains h.head.key then
      let output := h.head.outputs.map fun r => {r with type := Abi.base .slice}
      (sym,{h with independent := true, head := {h.head with outputs := output}})
    else (sym,h)

def files (table : Table) : Option Files := do
  let table := independentResults table
  let net := Lexical.roots table
  let budget := (table.map fun row => row.2.weight).sum
  let deps := table.flatMap (fun row => row.2.queryRoots)
  let (ds,all) ← discover (localStage table) budget net [] (Lexical.initial net ++ deps)
  guard (deps.all (fun k => ds.any fun d => d.head.key == k))
  guard (RecordDelivery.check (Lexical.catalogue all) [ds])
  return [ds]

-- The initializer belongs to its own file. Only resolved declarations
-- used from this expression are needed here. In particular main may
-- depend on this binding and is checked after the package is complete.
def initializerTree (s : Scope) (r : Demand) : Option Expr := do
  if let [node] := r.rhs then
    if node.text == "[" && node.body.any (·.text == "for") then
      guard (r.name.isSome && !r.explicitRun)
      return ← gather s none node
  if r.explicitRun then
    let parse := expression s s.here.weight
    if let some call := extremeCall s parse r.rhs <|> mathCall s parse r.rhs then return ← call.tree
    let [target,args] := r.rhs | none
    guard ((s.headers.lookup target.text).isSome && args.text == "(")
  read s r.rhs

def initializerCall (hs : Table) (r : Demand) : Option Expr := do
  -- The common environment may come from any header, even when the
  -- right side has no calls. Never borrow its file imports or locals.
  let base ← hs.lookup "main"
  let row := r.origin
  let scopeHead := {base with
    opened := row.opened
    weight := row.weight
    catalogue := {base.catalogue with source := row.raw,imports := row.opened,odinBounds := row.nativeBounds}}
  let globals ← base.globals.mapM globalValue
  let known := base.computed.map fun (k,v) => (k,Operand.term v)
  let s : Scope := ⟨hs,scopeHead,[],globals ++ known,none,none,none,[],localStage hs (Lexical.roots hs),true,[]⟩
  let expr ← initializerTree s r
  let (ds,pureFn) ← hostGraph (Lexical.roots hs) (localStage hs) expr
  -- These allowances only search for a finite witness. Failed checks
  -- leave the request open, including a false or unproved #assert.
  if let some v := Early.evaluate ds expr pureFn r.explicitRun 4000 then
    if r.name.isNone then
      let ok : Bool := match v with | .data (.flag b) => b | _ => false
      guard ok
    let ty ← Early.resultType ds expr
    return relabel (← Calls.region r.rhs) ty.storage ty (.literal v)
  guard r.name.isSome
  let xs ← Early.fixedResult ds expr pureFn r.explicitRun 4000
  return .primitive (← Calls.region r.rhs) (.construct xs.length (.base .int)) (xs.map .literal)

def initializerPass (hs : Table) (rows : List Demand) :=
  rows.foldl (fun (known,rest) row =>
    match initializerCall known row with
    | some v =>
      let next := match row.name with
        | none => known
        | some name => known.map fun (sym,h) =>
          (sym,{h with computed := (name,v)::h.computed})
      (next,rest)
    | none => (known,row::rest)) (hs,([] : List Demand))

def initializePackage : Nat → Table → List Demand → Option Table
  | _,hs,[] => some hs
  | 0,_,_ => none
  | n+1,hs,rows => do
    let (next,pending) := initializerPass hs rows
    guard (pending.length < rows.length)
    initializePackage n next pending.reverse

def table (host : Platform) (input : Origins.Prepared) : Option Table := do
  let (hs,rows) ← declarations host input
  initializePackage rows.length hs rows

def elaborate (host : Platform) (input : Origins.Prepared) : Option (Files × Callee) := do
  guard (Production.Standard.Reference.plain host input.command)
  let first ← input.entries.head?
  guard (input.entries.all (fun e => e.dir == first.dir))
  let table ← callingConvention host.host (← table host input)
  let root ← table.lookup "main"
  let ds ← files table
  guard (policies table ds && Helpers.check ds)
  guard (Ownership.valid table ds)
  return (ds,root.head.key)

def project (api : Public) (required : Context → Observation → Prop)
    (host : Platform) (input : Origins.Prepared) : Option Main := do
  let (ds,root) ← elaborate host input
  prepare ds root api required

def reader (api : Public) (required : Context → Observation → Prop) : Extension.Reader :=
  fun host input => (project api required host input).map fun m => m.project.plan api required

theorem fixed {api required host input plan}
    (ok : reader api required host input = some plan) : FromRules .core plan := by
  obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold project at found
  obtain ⟨⟨ds,root⟩,_,good⟩ := Option.bind_eq_some_iff.mp found
  exact (preparedProgram good).2.2.2.2

-- The optional evaluation budget belongs to this test of a derivation.
-- Failure, exhaustion or a reachable choice proves nothing either way.
def start (m : Main) : Flow.Config m.project.machine :=
  Control.config m.project (Authority.enter Literal.initial [])
    (.bind (.call m.root m.root.1 []) fun out =>
      if out.isEmpty then Control.skip else Resolved.malformed "main returned values") [] 0

theorem inputs (m : Main) (args bs) :
    Flow.enter m.project.machine (Flow.initial args bs) = some (Flow.outside bs (start m)) := rfl

def confirm (api : Public) (required : Context → Observation → Prop)
    (host : Platform) (input : Origins.Prepared) (fuel : Nat) : Option Flow.Answer := do
  let m ← project api required host input
  if Control.linear m.project fuel (start m) then Flow.finish fuel (start m) else none

-- This establishes what the source requires from the command. In
-- particular, a finite witness alone is insufficient for vet safety.
theorem duties {env host request input api required fuel answer}
    (entry : Production.Scope.Entry env host request input)
    (checked : confirm api required host (Reviewed.canonical input) fuel = some answer)
    (rest : Flow.Source) :
    ∃ m : Main, project api required host (Reviewed.canonical input) = some m ∧
      let b := Flow.behavior m.project.machine api required []
      language env (Extension.applyTo (reader api required) rest) host request =
        some (input.settings host,.valid b) ∧
      b.may (Flow.initial [] []) (.finite answer.output answer.result answer.shared) ∧
      Vetting.Safe b.memory := by
  unfold confirm at checked
  obtain ⟨m,found,body⟩ := Option.bind_eq_some_iff.mp checked
  have det : Control.linear m.project fuel (start m) := by
    cases h : Control.linear m.project fuel (start m) with
    | true => rfl
    | false => simp [h] at body
  have ran : Flow.finish fuel (start m) = some answer := by simpa [det] using body
  refine ⟨m,found,?_,?_,Control.closed (p := m.project) (inputs m) det ran⟩
  · exact delivered entry (decided.mpr ⟨m.project.plan api required,
      by simp [reader,found],rfl⟩) rest
  · exact ⟨start m,rfl,.inl (Flow.observed ran)⟩

end Production.Standard.General.Reference.Surface
