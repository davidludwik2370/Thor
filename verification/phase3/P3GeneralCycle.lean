import P3GeneralDecisions

/- Iteration captures a sequence once. An addressable array or slice
   reads the element of the original backing on each visit. A computed
   array is a value and the producing call precedes the first test. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

def available (s : Scope) (name : Calls.Node) :=
  binder name && (s.names.lookup name.text).all (fun d => s.outerKeys.contains d.key) &&
    (s.headers.lookup name.text).isNone &&
    !s.here.catalogue.occupied name.text && (s.consts.lookup name.text).isNone


-- Capture the destination and the RHS in that order, then load the
-- destination. The RHS can modify it through a different reference.
-- Both expressions run outside the scope of the synthetic bindings.
def compound (p : Site) (op : Operation) (dest value : Expr) : Expr :=
  let key : Callee := (p,[("place",⟨"compound",[],[]⟩)])
  let rhs : Callee := (p,[("rhs",⟨"compound",[],[]⟩)])
  let get : Expr := .primitive p .load [.name key]
  .local [key,rhs] (.list [dest,value])
    (.assign p [.name key] [.primitive p op [get,.name rhs]])

def update (p : Site) (op : Calls.Op) (dest value : Expr) : Expr :=
  compound p (.binary op) dest value

structure Iterand where
  initial : Expr
  extent : Expr
  element : Abi
  fetch : Expr

def sequence (s : Scope) (p : Site) (ts : Terms) (source cursor : Expr) :
    Option Iterand := do
  if let some (n,view,_) := arrayPlace s ts then
    guard (n > 0)
    return ⟨.primitive p .protect [view],integer n,.base .int,
            .primitive p (.observe false) [source,cursor]⟩
  if let some (_,d) := named s ts then
    if let .value (.indirectInts n) := d.kind then
      return ⟨.name d.key,integer n,.base .int,
              .primitive p (.parameterItem false) [source,cursor]⟩
  let e ← read s ts
  match ← s.typeOf e with
  | .fixed n t => do
    guard (n > 0)
    return ⟨e,integer n,t,.primitive p (.element false) [source,cursor]⟩
  | .dynamicInts _ =>
    return ⟨.primitive p (.dynamic (.view true)) [e],.primitive p .length [source],.base .int,
            .primitive p (.observe false) [source,cursor]⟩
  | .base (.table .growing) =>
    return ⟨.primitive p .sequenceView [e],.primitive p .length [source],.base .int,
            .primitive p (.observe false) [source,cursor]⟩
  | .rows n locked =>
    let loc : Expr := .primitive p (.subscript false .item) [source,cursor]
    let get : Expr := if locked then loc else .primitive p .load [loc]
    return ⟨e,.primitive p .length [source],Nested.element n locked,get⟩
  | .base .slice | .protectedSlice =>
    return ⟨.primitive p .protect [e],.primitive p .length [source],.base .int,
            .primitive p (.observe false) [source,cursor]⟩
  | _ => none

-- A discard consumes its positional input on every visit. Keep its
-- binding key for evaluation, but never put "_" in lexical scope.
def visibleIterations (entries : Locals) := entries.filter (·.1 != "_")

def forNames (s : Scope) (args : Terms) (element : Abi) : Option Locals := do
  let names ← (Calls.arguments args).mapM fun group => do
    let [x] := group | none
    guard (x.text == "_" || available s x)
    return x
  guard ((names.length == 1 || names.length == 2) &&
    decide ((names.map Calls.Node.text).filter (· != "_")).Nodup)
  return (names.zip [element,Abi.base .int]).map fun (x,t) =>
    (x.text,⟨(x.site,[]),.value t,true⟩)

structure Cycle where
  bodyScope : Scope
  close : Expr → Expr

-- Odin evaluates the lower bound at entry and the upper bound for
-- each test. Save the latter for an inclusive range. Completing its
-- final visit, including via continue, must not increment max(int).
def interval (s : Scope) (p : Site) (names lo hi : Terms) (inclusive : Bool) :
    Option Cycle := do
  -- A written int selects the same machine-word domain as the
  -- inferred range. Never silently erase a narrower annotation.
  let x::tail := names | none
  guard (tail.isEmpty || tail.map Calls.Node.text == [":","int"])
  guard (x.text == "_" || available s x)
  let lower ← expect (expression s s.here.weight) (.base .int) lo
  let upper ← expect (expression s s.here.weight) (.base .int) hi
  let slot : Callee := (p,[])
  let finish : Site := (p.1,p.2.2,p.2.2)
  let limit : Callee := (finish,[])
  let pos : Expr := .primitive p .load [.name slot]
  let bound : Expr := .primitive p .load [.name limit]
  let save : Expr := .assign p [.name limit] [upper]
  let test : Expr := if inclusive then
      .thenDo save (.primitive p (.binary .le) [pos,bound])
    else .primitive p (.binary .lt) [pos,upper]
  let step := update finish .add (.name slot) (integer 1)
  let post : Expr := if inclusive then
      .conditional (.primitive p (.binary .eq) [pos,bound]) (.leave p finish) step
    else step
  let localVar : Local := ⟨(x.site,[]),.value (.base .int),true⟩
  let env := visibleIterations [(x.text,localVar)] ++ s.names
  return ⟨{s with names := env,loopAt := some p,breakAt := some p,fallAt := none},fun body =>
    let loop : Expr := .loop p test (.local [localVar.key] pos body) post
    let region := if inclusive then
        .local [limit] (.primitive p (.localCell .int) [integer 0])
          (.ensure (.label finish loop) (.primitive p .retire [.name limit]))
      else loop
    .local [slot] (.primitive p (.localCell .int) [lower])
      (.ensure region (.primitive p .retire [.name slot]))⟩

-- A reference iteration binds a place in the saved view, never a
-- mutable copy of the element. Protected views have no writable path.
def writeSequence (s : Scope) (p : Site) (ts : Terms) (source cursor : Expr) :
    Option Iterand := do
  let init ← match arrayPlace s ts with
    | some (_,w,false) => some w
    | some _ => none
    | none => do
      let v ← read s ts
      match ← s.typeOf v with
      | .rows _ false | .base .slice => pure v
      | .dynamicInts _ => pure (.primitive p (.dynamic (.view false)) [v])
      | _ => none
  let ty := match s.typeOf init with
    | some (.rows n false) => Nested.element n false
    | _ => Abi.base .int
  return ⟨init,.primitive p .length [source],ty,
    .primitive p (.subscript false .item) [source,cursor]⟩

def cycle (s : Scope) (p : Site) (terms : Terms) : Option Cycle := do
  let next := {s with loopAt := some p,breakAt := some p,fallAt := none}
  let [names,ts] := Calls.split "in" terms | do
    let condition ← if terms.isEmpty then some (.literal (.data (.flag true))) else read s terms
    return ⟨next,fun body => .loop p condition body (.list [])⟩
  if let [lo,hi] := Calls.split "..<" ts then return ← interval s p names lo hi false
  if let [lo,hi] := Calls.split "..=" ts then return ← interval s p names lo hi true
  let saved : Callee := (p,[])
  let index : Callee := ((p.1,p.2.1,p.2.1),[])
  let pos : Expr := .primitive p .load [.name index]
  let byRef := names.head?.any (·.text == "&")
  let it ← (if byRef then writeSequence else sequence) s p ts (.name saved) pos
  let entries ← forNames s (if byRef then names.drop 1 else names) it.element
  let entries ← if byRef then do
      let (x,d)::rest := entries | none
      guard (x != "_")
      pure ((x,{d with kind := .cell it.element, fixed := false})::rest)
    else some entries
  let init : Expr := .list ([it.fetch,pos].take entries.length)
  let test : Expr := .primitive p (.binary .lt) [pos,it.extent]
  let step := update p .add (.name index) (integer 1)
  let release : Expr := .primitive p .retire [.name index]
  return ⟨{next with names := visibleIterations entries ++ s.names},fun body =>
    let each : Expr := .local (entries.map (·.2.key)) init body
    .local [saved] it.initial (.local [index] (.primitive p (.localCell .int) [integer 0])
      (.ensure (.loop p test each step) release))⟩

end Production.Standard.General.Reference.Surface
