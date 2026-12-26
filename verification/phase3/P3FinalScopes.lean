import P3FinalFiles

/- Lexical evidence before runtime interpretation. The same occurrence can
   have several enclosing specializations. An index in a block counts the
   original statements, even when a static arm has been excluded. -/
namespace Production.Standard.Final.Scopes
open PartC (Site Callee)
open General General.Source General.Spec Source.Sequence.Fold
open ThorFrontParse (Tree)
set_option autoImplicit false

structure Place where
  unit : Frontend.Unit
  node : Tree
  parents : List Tree := []
  frames : Raw.Frames := []
  guardPath : Catalog.Path := []
  owners : List Callee := []

def Place.key (v : Place) := Raw.site v.unit v.node
def Place.sub (v : Place) : Raw.Substitution := v.owners.head?.map Prod.snd |>.getD []
def Place.down (v : Place) (t : Tree) (fs : Raw.Frames) (guardPath : Catalog.Path := []) :=
  {v with node := t, parents := v.node :: v.parents, frames := fs,
          guardPath := v.guardPath ++ guardPath}

-- Only a constant initialized by this procedure literal gives the body
-- the name's identity. A stored literal retains its own source identity.
def Place.decl (v : Place) : Raw.Decl :=
  let anon : Raw.Binder := ⟨⟨"",v.key,.fileOnly,[]⟩,v.node,0⟩
  let named : Option Raw.Binder := do
    let stmt ← v.parents.head?
    guard ((Raw.header stmt).kind == "Declaration" && !Raw.variableGroup stmt)
    let vs ← Raw.group stmt "values"
    let bs ← Raw.binders v.unit stmt (← Raw.visibility v.unit stmt)
    guard (vs.length == bs.length)
    let (_,b) ← (vs.zip bs).find? fun (z : Tree × Raw.Binder) => z.1.span == v.node.span
    return b
  ⟨v.unit,named.getD anon,v.node⟩

def Place.binder (v : Place) := v.decl.binder.entry.site

def Place.step (v : Place) (a : Catalog.Answers) (j : Nat) : Option Place := do
  let u := v.unit
  let t := v.node
  let kind := (Raw.header t).kind
  if kind == "File" then
    let x ← (← Raw.items u [] t [])[j]?
    guard (Catalog.active a x.path == some true)
    return v.down x.item [] x.path
  if kind == "Block" || kind == "Case" then
    -- The braces of a switch contain arms, not a flattened block.
    -- Labels are in the outer scope, never in the arm's own scope.
    if kind == "Block" && v.parents.head?.any (fun p => (Raw.header p).kind == "Switch") then
      let arm ← (Raw.children t)[j]?
      guard ((Raw.header arm).kind == "Case")
      return v.down arm v.frames
    let labels ← if kind == "Case" then Raw.group t "types" else some []
    if let some label := labels[j]? then return v.down label v.frames
    let b ← Raw.block u v.sub t
    let k := j - labels.length
    let (stmt,frame) ← Raw.cursor b a a k
    return v.down stmt (frame::v.frames) (← b.order[k]?).path
  let child ← (Raw.children t)[j]?
  -- Written procedures introduce a new owner below, independently of
  -- whether execution will ever reach the literal.
  guard (!Raw.writtenProcedure t)
  if kind == "Fields" then
    let prev ← ((Raw.children t).take j).mapM (Raw.parameterNames u)
    return v.down child (⟨prev.flatten,[],[]⟩::v.frames)
  if kind == "When" || Raw.staticSwitch t then
    guard ((Raw.header t).wire.roles.lookup (if kind == "When" then "cond" else "expr") == some child.span)
  if let some row := Raw.Body.Switch.surface t "CompileSwitchExpr" then
    if row.rows.any (fun arm => arm.body.span == child.span) then
      let path := [([(Raw.site u child,v.sub)],true)]
      guard (Catalog.active a path == some true)
      return v.down child v.frames path
  if kind == "WhenExpr" then
    let c ← Raw.child t "cond"
    if child.span != c.span then
      let side := (Raw.header t).wire.roles.lookup "x" == some child.span
      guard (side || (Raw.header t).wire.roles.lookup "y" == some child.span)
      let path := [([(Raw.site u c,v.sub)],side)]
      guard (Catalog.active a path == some true)
      return v.down child v.frames path
  let bs ← if ["If","For","Range","Switch"].contains kind then
    do pure ((← Raw.controlFrame u t child)::v.frames) else pure v.frames
  return v.down child bs

def Place.enters (v : Place) (d : Calculus.Procedure) :=
  Raw.writtenProcedure v.node ∧ d.key.1 = v.binder ∧ d.path = v.guardPath ∧ d.enclosing = v.owners

def Place.inside (v : Place) (d : Calculus.Procedure) (t : Tree) : Option Place := do
  let frame ← Raw.procedureFrame v.unit v.node
  return {v.down t (frame :: v.frames) with owners := d.key :: v.owners}

-- Least closure, so a cycle of fictitious owners cannot justify itself.
inductive Here (s : Raw.Universe) (a : Catalog.Answers) (ds : List Calculus.Procedure) :
    Place → Prop where
  | file {u t} : (u,t) ∈ s.userFiles → Here s a ds ⟨u,t,[],[],[],[]⟩
  | next {v j w} : Here s a ds v → v.step a j = some w → Here s a ds w
  | signature {v d sig w} : Here s a ds v → d ∈ ds → v.enters d →
      Raw.child v.node "type" = some sig →
      w = {v.down sig v.frames with owners := d.key :: v.owners} → Here s a ds w
  | inside {v d body w} : Here s a ds v → d ∈ ds → v.enters d →
      Raw.child v.node "body" = some body → v.inside d body = some w → Here s a ds w

def use (v : Place) : Option NameRules.Use := do
  let x ← Raw.useAt v.unit v.node v.frames
  return ⟨x.blocks,x.root,x.member⟩

-- A name covering the callee of a Call, or the type operand of a query,
-- uses that child's actual spelling. Do not resolve the whole call as
-- an identifier.
def callee (v : Place) : Option NameRules.Use := do
  let x ← Raw.child v.node "callee"
  use (v.down x v.frames)

def category (v : Place) (b : Raw.Binder) : NameRules.Declaration := Id.run do
  if Raw.variableGroup b.declaration then return .storage
  let some vs := Raw.group b.declaration "values" | return .declaration
  let some rhs := vs[b.slot]? | return .declaration
  if let some alias := use (v.down rhs v.frames) then return .alias alias
  return .declaration

def filePromises (s : Raw.Universe) (file : String) : Bool :=
  s.userFiles.any fun f => Raw.path f.1 == file && (Raw.Check.filePromise f.1).isSome

def hook : List Raw.Check.Hook → Option Calculus.Hook
  | [] => some .ordinary
  | [.init] => some .init
  | [.fini] => some .fini
  | _ => none

-- Retain native annotations for the ABI and test harness. Strip only
-- these exact items when interpreting Thor policies. A native item in a
-- mixed list cannot swallow a later contract or no_alloc declaration.
def tagItems (u : Frontend.Unit) (t : Tree) :
    Option (Calls.Node × Calls.Node × List (List Calls.Node)) := do
  let ts := (ThorFrontParse.join u.pieces).filter fun token =>
    t.span.1 ≤ token.pos && ThorFrontParse.finish token ≤ t.span.2
  let ([],[form,sign]) ← ts.foldlM (Calls.group (Raw.path u) u.file.raw) ([],[]) | none
  guard (sign.text == "@")
  let parts := if form.text == "(" then Attributes.items form else [[form]]
  guard (!parts.isEmpty)
  return (sign,form,parts)

def words (d : Raw.Decl) : Option (List (List Calls.Node)) := do
  let gs ← if (Raw.header d.binder.declaration).kind == "Procedure" then some []
    else Raw.group d.binder.declaration "attributes"
  return (← gs.mapM (tagItems d.unit)).flatMap (·.2.2)

def annotations (d : Raw.Decl) : Option Raw.Check.Tags := do
  let groups ← if (Raw.header d.binder.declaration).kind == "Procedure" then some []
    else Raw.group d.binder.declaration "attributes"
  let mut tags : Raw.Check.Tags := {}
  for t in groups do
    let (sign,form,parts) ← tagItems d.unit t
    for xs in parts do
      let item ← xs.head?
      if xs.length == 1 && ["init","fini"].contains item.text then
        tags := {tags with hooks := tags.hooks ++ [if item.text == "init" then .init else .fini]}
      else if ["contract","no_alloc","unused","vet_ignore"].contains item.text then
        tags := {tags with toParsed := ← Attributes.add sign form tags.toParsed xs}
  if (Raw.header d.value).kind != "Procedure" then return tags
  return {tags with policy := {tags.policy with free := tags.policy.free <|> Raw.Check.filePromise d.unit}}

def tags (v : Place) (d : Calculus.Procedure) : Prop :=
  ∃ t, annotations v.decl = some t ∧ d.annotations = t.policy ∧
    hook t.hooks = some d.hook ∧
    Raw.Check.Written.selected d.key.1 t = some (d.contract.map Prod.snd)

-- The base catalog fixes every directory, spelling, import, visibility,
-- source order and conditional path. Only a procedure group adds members.
def candidates (s : Raw.Universe) (a : Catalog.Answers) (e : Names.Entry) : List Callee :=
  match Raw.Types.definitions s a e.site with
  | some (.family ps) => ps.map (·.head.key)
  | some (.mixed ps) => ps.map fun p => (Raw.Types.memberSite p,[])
  | _ => e.candidates

def catalog (s : Raw.Universe) (a : Catalog.Answers) : Catalog.Project :=
  {s.project with units := s.project.units.map fun u =>
    {u with files := u.files.map fun f =>
      {f with entries := f.entries.map fun x =>
        {x with item := {x.item with candidates := candidates s a x.item}}}}}

def atSource (s : Raw.Universe) (m : Project) := Here s m.basis.names.answers m.program.source

-- Bind each individual instance in both directions. Every ordinary
-- declaration, including an unused one, must occur. The call rules
-- determine the instantiations required of a polymorphic declaration.
structure Bound (s : Raw.Universe) (m : Project) : Prop where
  names : m.basis.names.project = catalog s m.basis.names.answers
  files : m.program.files = filePromises s
  classes : ∀ v, atSource s m v → (Raw.header v.node).kind = "Declaration" →
    ∃ bs, Raw.binders v.unit v.node .fileOnly = some bs ∧
      ∀ b ∈ bs, m.basis.names.declarations b.entry.site = category v b
  storage : ∀ v, atSource s m v →
    ∀ bs, ((Raw.header v.node).kind = "Field" ∧ Raw.parameterNames v.unit v.node = some bs ∨
      (Raw.header v.node).kind = "Range" ∧ Raw.rangeNames v.unit v.node = some bs) →
    ∀ b ∈ bs, m.basis.names.declarations b.site = .storage
  source : ∀ d ∈ m.program.source, ∃ v, atSource s m v ∧ v.enters d ∧ tags v d
  complete : ∀ v, atSource s m v → Raw.writtenProcedure v.node →
    ∀ sig body, Raw.child v.node "type" = some sig → Raw.child v.node "body" = some body →
    ¬Raw.Types.hasPoly sig → ¬v.parents.head?.any (fun x => (Raw.header x).kind == "Field") → ∃ d ∈ m.program.source, v.enters d ∧ d.key.2 = v.sub
  unique : (m.program.source.map Calculus.Procedure.key).Nodup

end Production.Standard.Final.Scopes

namespace Production.Standard.Final.Scopes
open PartC (Site Callee)
open General General.Source General.Spec Source.Sequence.Fold
set_option autoImplicit false

def attributes (v : Place) : Option Attributes.Policies := do
  let names ← Raw.binders v.unit v.node .fileOnly
  let vs := (Raw.group v.node "values").getD []
  names.mapM fun b => do
    let rhs := vs[b.slot]?.getD v.node
    let t ← annotations ⟨v.unit,b,rhs⟩
    return (b.entry.site,t.policy)

-- Write, capture and address-taking are all uses of the named object
-- for the mandatory unused rule. An attribute and a binder are not.
def refers (v : Place) : Bool := Id.run do
  if v.parents.any (fun t => (Raw.header t).kind == "Attribute") then return false
  if let some t := v.parents.head? then
    let row := Raw.header t
    if ["Declaration","Field"].contains row.kind &&
        (row.wire.groups.lookup "names").any (·.contains v.node.span) then return false
    if row.kind == "Range" &&
        (row.wire.groups.lookup "bindings").any (·.contains v.node.span) then return false
    if ["Selector","FieldValue"].contains row.kind &&
        row.wire.roles.lookup "field" == some v.node.span then return false
  return true

def referred (n : Calculus.NamesAt) (v : Place) : Option Policy.Reference := do
  guard (refers v)
  let x ← use v
  let y ← NameRules.locate n.project n.answers v.key x
  let .original d ← Origin.lookup n.environment y | none
  return ⟨d.site,v.key,.read⟩

def before (x y : Site) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2))))

structure Policies (s : Raw.Universe) (m : Project) : Prop where
  parsed : ∀ v, atSource s m v → (Raw.header v.node).kind = "Declaration" →
    (attributes v).isSome
  exact : ∀ row, row ∈ m.program.policies ↔
    ∃ v, atSource s m v ∧ (Raw.header v.node).kind = "Declaration" ∧
      ∃ rows, attributes v = some rows ∧ row ∈ rows
  order : (m.program.policies.map Prod.fst).Pairwise (fun x y => before x y)
  uses : ∀ r, r ∈ m.program.references ↔
    ∃ v, atSource s m v ∧ referred m.basis.names v = some r
  once : m.program.references.Nodup

-- The spelling and local blocks at each use are extracted in the
-- lexical file. Promotion consults the complete native field layout
-- and the qualifying using declaration, never just a field name.
-- A procedure value names the occurrence itself. Looking through a
-- call is reserved for an invocation that also checks its operands.
def atCursor (readName : Place → Option NameRules.Use)
    (n : Calculus.NamesAt) (v : Place) (o : Occurrence) :=
  o.atSource = v.key ∧ readName v = some (n.cursor o)

def usingAt (s : Raw.Universe) (m : Project) (v : Place) (o : Occurrence)
    (name : String) (ty : Ground) (receiver : Callee) :=
  ∃ base fields frame,
    atSource s m base ∧ (Raw.details base.node).promoted ∧
    (∃ names, Raw.group base.node "names" = some names ∧
      ∃ id ∈ names, Raw.site base.unit id = receiver.1 ∧
      ∃ x ∈ v.frames, ∃ b ∈ x.earlier, b.site = receiver.1) ∧
    Raw.Types.exposed (Raw.Types.definitions s m.basis.names.answers) ty = some fields ∧
    Names.Using.insert [] (receiver,[]) fields = some frame ∧
    ∃ route, frame.lookup name = some (receiver,route) ∧
      nearest (m.basis.names.promoted o) name = some (receiver,route)

end Production.Standard.Final.Scopes
