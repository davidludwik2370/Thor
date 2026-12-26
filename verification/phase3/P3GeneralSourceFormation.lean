import P3GeneralSourceSpecialize

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Equations
set_option autoImplicit false

namespace Types

-- Scope is inherited down a type expression. A header extends the
-- declaration scope one complete field group at a time. Nothing
-- from the store or the caller participates in this operation.
structure Scope where
  frames : Frames
  lookup : Lookup
  inHeader : Bool

def Scope.extend (env : Scope) (bs : Prefix) : Scope :=
  let frame : Catalog.Block := ⟨bs.map Bound.entry,[],[]⟩
  let inside := fun key => match bs.find? (·.entry.site == key) with
    | some b => some b.meaning
    | none => env.lookup key
  ⟨frame :: env.frames,inside,true⟩

theorem earlierPort {env : Scope} {bs : Prefix} {p b}
    (hit : bs.find? (·.entry.site == p) = some b) :
    (env.extend bs).lookup p = some b.meaning := by simp [Scope.extend,hit]

theorem outerPort {env : Scope} {bs : Prefix} {p}
    (miss : bs.find? (·.entry.site == p) = none) :
    (env.extend bs).lookup p = env.lookup p := by simp [Scope.extend,miss]

-- A nested procedure type has its own parameter scope. Keep lexical
-- constants and type witnesses, never the enclosing value parameters.
def Scope.headerBase (env : Scope) : Scope :=
  let retain := fun (b : Catalog.Block) =>
    let types := b.earlier.filter fun e => (env.lookup e.site).any fun x => x.ground.isSome || x.scalar.isSome
    {b with earlier := types, later := []}
  {env with frames := env.frames.map retain}

def addGroup (u : Frontend.Unit) (bs : Prefix) (f : Tree) (ps : List Field) :
    Option Prefix := do
  let ns ← group f "names"
  guard (ps.length == max 1 ns.length)
  (ps.zip ns).foldlM (fun acc (p,n) =>
    valueBinding acc u p n (p.callback.map (·.bindAt p.pos))) bs

-- Rebind a parameter at lookup, before any surrounding parentheses,
-- named operand or conditional selects it. A known code target cannot
-- strengthen the parameter's declared interface in a type expression.
def Scope.actual (frames : Frames) (k : Site) : Part → Part
  | .target h => if frames.any (fun b => b.earlier.any (·.site == k)) then
      .target (h.bindAt k) else .target h
  | v => v

theorem Scope.parameterActual {frames : Frames} {k h}
    (localName : frames.any (fun b => b.earlier.any (·.site == k))) :
    actual frames k (.target h) = .target (h.bindAt k) := by
  simp only [actual,localName,ite_true]

-- Direct.route owns written position, named permutation and arity.
-- Overload selection remains unique. An unanswered body obligation
-- is never evidence for selecting a different overload.
structure FormedCall where
  route : Direct
  result : Option Prototype
  instantiate : Bool
  obligations : List Mention

def formCall (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree) (xs : Children) :
    Option FormedCall := do
  guard ((header t).kind == "Call")
  let callee ← role t xs "callee"
  let f ← child t "callee"
  let args ← named t xs "args"
  let callee ← match callee with
    | .mixed hs => do
      let x ← Family.pick u t args hs
      match ← Family.provider hs x with
      | .inl h => pure (Part.target h)
      | .inr g => pure (Part.generic g)
    | v => some v
  if let .generic g := callee then
    let x ← g.instantiate (← g.route u t args)
    let (c,passed) ← applied s a u t g args x
    -- Hoist once, retaining the original placement, provider reads and
    -- substitution. Nothing here queues an activation or an initializer.
    return ⟨c,x.result,true,passed ++ c.headerNotes⟩
  let (c,cb) ← match callee with
    | .family hs => do pure (← Family.select u t args hs).data
    | _ => do
      let .mk h fills _ result ← callee.selected
      pure (← Direct.route u t f (args.map Part.width) h fills,result)
  let wants ← c.inputs
  guard (args.length == wants.length && args.length == c.written.length)
  let nodes ← group t "args"
  guard (nodes.length == args.length)
  let passed ← ((args.zip wants).zip (c.written.zip nodes)).mapM fun ((x,ps),(p,_),node) =>
    argumentAt s u node p x (ps.map Prod.fst)
  return ⟨c,cb,false,passed.flatten⟩

-- Derive the results and the body obligation from one route. There
-- is no second overload choice when a call occurs inside a type.
def witnessed (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree) (xs : Children) :
    Option (Part × List Mention) := do
  let call ← formCall s a u t xs
  let c := call.route
  let check := if call.instantiate then some {c with headerNotes := []} else none
  return (.applied c.head.outputs call.result,⟨c.atName,c.head,[],check⟩ :: call.obligations)

-- A field group's prefix is synthesized only after all its types
-- have been read. Failures keep the scope of the failed field, so
-- diagnostics cannot rediscover another declaration at file scope.
structure Reading (α : Type) where
  value : Option Part := none
  evidence : List α := []
  afterGroup : Option Prefix := none

abbrev ReadOne (α : Type) := Scope → Option Prefix → Reading α

def readGroups {α : Type} (u : Frontend.Unit) (env : Scope)
    (initial : Prefix) (xs : Parts (ReadOne α)) : Reading α := Id.run do
  let mut bs := initial
  let mut fields := []
  let mut facts := []
  for (f,read) in xs do
    let r := read (env.extend bs) none
    facts := facts ++ r.evidence
    let some ps := r.value.bind Part.ports | return {evidence := facts}
    let some more := addGroup u bs f ps | return {evidence := facts}
    bs := more
    fields := fields ++ ps
  return ⟨some (.fields fields),facts,some bs⟩

def readProcedure {α : Type} (u : Frontend.Unit) (env : Scope) (t : Tree)
    (xs : Parts (ReadOne α)) : Reading α := Id.run do
  let some params := child t "params" | return {}
  let some input := part xs params.span | return {}
  let outer := env.headerBase
  let ins := input outer (some [])
  let some bs := ins.afterGroup | return ins
  let some ps := ins.value.bind Part.ports | return {evidence := ins.evidence}
  let mut rs := []
  let mut facts := ins.evidence
  if ((header t).wire.roles.lookup "results").isSome then
    let some results := child t "results" | return {}
    let some output := part xs results.span | return {}
    let outs := output outer (some bs)
    facts := facts ++ outs.evidence
    let some ports := outs.value.bind Part.ports | return {evidence := facts}
    rs := ports
  return ⟨(prototype u t ps rs).map Part.procedure,facts,some bs⟩

-- One inherited-scope fold for types, static checks and diagnostics.
-- A compile-time choice keeps only the selected arm's evidence.
def inScope {α : Type} (u : Frontend.Unit)
    (step : Scope → Tree → Children → Option Part × List α) (env : Scope)
    (root : Tree) (groups : Option Prefix := none) : Reading α :=
  fold (α := ReadOne α) (fun t children outer groups =>
    if (header t).kind == "ProcedureType" then readProcedure u outer t children
    else if let some bs := groups then
      if (header t).kind == "Fields" then readGroups u outer bs children else {}
    else
      -- Only the signature is formed in a literal's surrounding type
      -- expression. Check its body in the distinct procedure frame.
      let immediate := if writtenProcedure t then
          children.filter fun (x,_) => (header t).wire.roles.lookup "type" == some x.span
        else children
      let parts := immediate.map fun (x,read) => (x,read outer none)
      let xs := parts.map fun (x,r) => (x,r.value)
      let (v,own) := step outer t xs
      let notes := if (header t).kind == "WhenExpr" then
          (do
            let yes ← (← (← role t xs "cond").scalar).flag?
            let cond ← part parts (← child t "cond").span
            let arm ← part parts (← child t (if yes then "x" else "y")).span
            return cond.evidence ++ arm.evidence).getD []
        else parts.flatMap fun (_,r) => r.evidence
      ⟨v,notes ++ own,none⟩) root env groups

end Types
end Production.Standard.General.Source.Raw
