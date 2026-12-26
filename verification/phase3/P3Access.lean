import P3CallBody

/- Local slice authority is a property of a path, not its backing
   address. A formal may require a writable argument even when its
   implementation is a no-op. Inferred requirements flow back along
   actual/formal pairs in the concrete, linked instance graph. -/
namespace Production.Standard.Calls.Access
open PartC
set_option autoImplicit false

-- A source position alone cannot distinguish different instantiations.
abbrev Key := String × Site
structure Need where
  source : Key
  here : Site
  callee : Option Key
  deriving DecidableEq

abbrev Graph := List Need
abbrev Reasons := List (Key × List Site)

def Need.path (d : Need) (why : Reasons) : Option (List Site) :=
  match d.callee with
  | none => some [d.here]
  | some k => (why.lookup k).map (d.here :: ·)

def infer (graph : Graph) (why : Reasons) : Reasons :=
  graph.filterMap fun d => do
    guard (why.lookup d.source).isNone
    return (d.source,← d.path why)

def grow (graph : Graph) : Nat → Reasons → Reasons
  | 0,why => why
  | n+1,why =>
    match infer graph why with
    | [] => why
    | row::rest => grow graph n (why ++ row::rest)

-- At most one round per distinct demand source plus a final check.
-- No unproved path is taken to mean an absence of writes.
def solve (graph : Graph) : Option Reasons := do
  let why := grow graph graph.length []
  guard (infer graph why).isEmpty
  return why

-- Which slice path is at the top of an expression? Neither a scalar
-- extracted from that path nor a new result of a checked function
-- is a borrowed slice. Plain record layouts contain no references.
abbrev InputPath := Option (Site × Site)
structure Cursor where
  stack : List InputPath := []
  needs : Graph := []
  copies : Graph := []
  aliases : List (Site × Site) := []

def Cursor.push (s : Cursor) (v : InputPath) := {s with stack := v::s.stack}
def Cursor.replace (s : Cursor) (n : Nat) (p : InputPath) : Option Cursor := do
  guard (n ≤ s.stack.length)
  return {s with stack := p::s.stack.drop n}

def locks (f : Function) : List (Site × List Site) :=
  let params := f.head.params.filterMap fun (_,b) =>
    if b.ty == .slice then some (b.atName,if b.permission == .readOnly then [b.atName] else [])
    else none
  params ++ f.slices

def invoke (fs : Package) (caller key : String) (arity : Nat) (s : Cursor) :
    Option Cursor := do
  let f ← fs.lookup key
  guard (f.head.params.length == arity && arity ≤ s.stack.length)
  let actual := (s.stack.take arity).reverse
  let edges := (actual.zip f.head.params).filterMap fun (input,_,param) => do
    guard (param.ty == .slice)
    let (slot,p) ← input
    return Need.mk (caller,slot) p (some (key,param.atName))
  -- A checked fn supplies independent storage. A contracted proc may
  -- return a borrow. Its path set and caller obligations are checked
  -- by Contracts.check on the linked package, before staging.
  let after := {s with stack := s.stack.drop arity,needs := s.needs ++ edges}
  return if !f.head.results.isEmpty then after.push none else after

def withUse (v : InputPath) (atUse : Site) := v.map fun pair => (pair.1,atUse)

-- This pass runs before staging. Runtime branches contribute both
-- arms. Compile-time selection has already removed inactive syntax.
mutual
  def one (fs : Package) (key : String) (masks : List (Site × List Site))
      (s : Cursor) : Step → Option Cursor
    | .push _ => some (s.push none)
    | .read p slot => some (s.push (if (masks.lookup slot).isSome then some ((s.aliases.lookup slot).getD slot,p) else none))
    | .required _ _ _ rhs | .candidate _ _ _ _ rhs => many fs key masks rhs s
    | .retained p rhs => do
      let r ← many fs key masks rhs s
      let v::tail := r.stack | none
      return {r with stack := withUse v p::tail}
    | .short _ rhs => do
      let _::tail := s.stack | none
      let r ← many fs key masks rhs {s with stack := tail}
      guard (r.stack.length == s.stack.length)
      return {r with stack := none::tail}
    | .negate | .project _ | .measure | .load _ => s.replace 1 none
    | .duplicate => do
      let v::_ := s.stack | none
      return s.push v
    | .interval _ => s.replace 3 none
    | .reduce _ n _ => s.replace n none
    | .binary _ | .arithmetic .. => s.replace 2 none
    | .construct _ fields => s.replace fields.length none
    | .indirect _ a _ => do
      -- A checked fn borrows the inputs and can return only independent
      -- storage. Ordinary proc callbacks here have no slice parameters.
      let count := a.inputs.length+1
      guard (count ≤ s.stack.length && (a.pureFn || (!a.inputs.contains .slice && a.result != some .slice)))
      let after := {s with stack := s.stack.drop count}
      return if a.result.isSome then after.push none else after
    | .call _ name count => invoke fs key name count s
    | .generic _ name types => invoke fs key (instanceKey name types) types.length s
    | .view p => do
      let v::tail := s.stack | none
      return {s with stack := withUse v p::tail}
    | .pick p form _ => do
      let v::tail := s.stack.drop form.arity | none
      return {s with stack := withUse v p::tail}
    | .store _ => do
      let _::some (slot,p)::tail := s.stack | none
      return {s with stack := tail,needs := s.needs ++ [⟨(key,slot),p,none⟩]}
    | .unpack count => do
      let none::rest := s.stack | none
      return {s with stack := List.replicate count none ++ rest}
    -- Terminal failure arms have no continuation to join. The shadow
    -- stack here only retains the successful arm's incoming shape.
    | .abort .. => some s
    | .arrange ps => do return {s with stack := ← Calls.Parallel.arrange ps s.stack}
    | .patch .. | .discard => do
      let _::tail := s.stack | none
      return {s with stack := tail}
    | .bind p slot => do
      let v::tail := s.stack | none
      -- Making a writable header alias itself requires writable access.
      if let some (origin,_) := v then
        if masks.lookup slot == some [] then
          -- A forbidden copy points at the declaration itself. For a
          -- permitted alias prefer a subsequent concrete write through it.
          let root := if masks.lookup origin == some [] then origin else slot
          return {s with
            stack := tail,aliases := (slot,root)::s.aliases,
            copies := s.copies ++ [⟨(key,origin),p,none⟩]}
      return {s with stack := tail,aliases := s.aliases.filter (·.1 != slot)}
    | .branch _ yes no => do
      let _::tail := s.stack | none
      let entry : Cursor := {stack := tail, aliases := s.aliases}
      let a ← many fs key masks yes entry
      let b ← many fs key masks no entry
      -- A scalar arm can have pending places and outer operands.
      -- Different reference results need an explicit alias join.
      guard (a.stack == b.stack)
      return {s with
        stack := a.stack,needs := s.needs ++ a.needs ++ b.needs,
        copies := s.copies ++ a.copies ++ b.copies,
        aliases := s.aliases.filter (fun link => a.aliases.contains link && b.aliases.contains link)}
    | .loop _ test body => do
      let cond ← many fs key masks test {aliases := s.aliases}
      let inside ← many fs key masks body {aliases := s.aliases}
      -- A comprehension in a later operand must leave the outer path stack intact.
      guard (s.stack.isEmpty || (cond.stack == [none] && inside.stack.isEmpty))
      return {s with
        needs := s.needs ++ cond.needs ++ inside.needs,
        copies := s.copies ++ cond.copies ++ inside.copies,
        aliases := s.aliases.filter (fun link => inside.aliases.contains link)}
    | .gather _ op => do
      guard (op.arity ≤ s.stack.length)
      let next := {s with stack := s.stack.drop op.arity}
      return if op.result then next.push none else next
    | .series _ op => s.replace op.arity none
    | .scan .. => none
    | .format op => s.replace op.arity none
    | .showInt _ => do
      let _::tail := s.stack | none
      return {s with stack := tail}
    | .leave _ => some {s with stack := []}
    | .create .. | .free .. | .start _ | .finishSwitch _ | .openFields .. => some s
    | .again .. | .barrier _ => none
  def many (fs : Package) (key : String) (masks : List (Site × List Site)) :
      List Step → Cursor → Option Cursor
    | [],s => some s
    | k::ks,s => do many fs key masks ks (← one fs key masks s k)
end

def explicitNeeds (key : String) (f : Function) : Graph :=
  f.head.params.filterMap fun (_,b) =>
    if b.permission == .writable then some ⟨(key,b.atName),b.atName,none⟩ else none

def demands (fs : Package) : Option Graph := do
  let rows ← fs.mapM fun (key,f) => do
    let s ← many fs key (locks f) f.code {}
    guard s.stack.isEmpty
    -- An indirect caller can see the concrete write when present.
    return s.needs ++ explicitNeeds key f ++ s.copies
  return rows.flatten

-- At the immediate boundary the explicit contract is the reason,
-- even when the body also writes to that formal.
def notes (fs : Package) (d : Need) (tail : List Site) : List Site := Id.run do
  if let some (key,p) := d.callee then
    if let some f := fs.lookup key then
      if f.head.params.any (fun (_,b) => b.atName == p && b.permission == .writable) then
        return [p]
  return tail

def violation (fs : Package) (why : Reasons) (d : Need) : Option Cause := do
  let f ← fs.lookup d.source.1
  let places ← (locks f).lookup d.source.2
  guard (!places.isEmpty)
  let _::rest ← d.path why | none
  return ⟨"check","binding-slice",d.here,places.flatMap (· :: notes fs d rest)⟩

def reports (fs : Package) : Option (List (String × Cause)) := do
  let graph ← demands fs
  let why ← solve graph
  return graph.filterMap fun d => (violation fs why d).map (d.source.1,·)

-- No change to instructions, calling convention, symbols or execution.
def checked (fs : Package) : Option Package := do
  guard (fs.map Prod.fst).Nodup
  let errors ← reports fs
  let result := fs.map fun (key,f) =>
    (key,{f with errors := f.errors ++ errors.filterMap (fun (atKey,e) =>
      if atKey == key then some e else none)})
  guard (coordinated (result.flatMap (fun pair => pair.2.errors)))
  return result

end Production.Standard.Calls.Access
