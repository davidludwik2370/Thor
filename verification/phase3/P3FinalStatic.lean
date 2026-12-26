import P3FinalCallbacks

/- Phase provenance. A required use is a property of a written position.
   It is independent of what the compiler happened to fold, cache or emit. -/
namespace Production.Standard.Final.Phase
open PartC (Site Callee Value Platform)
open General General.Spec General.Spec.Calculus General.Source Source.Sequence.Fold
open Scopes Written
open ThorFrontParse (Tree)
set_option autoImplicit false

def parents (v : Place) := v.parents.takeWhile (!Raw.writtenProcedure ·)

def marked (t : Tree) := (Raw.Operand.marker t).isSome

def demand (constant : Bool) (v : Place) : Source.Sequence.Fold.Demand := Id.run do
  let ps := parents v
  let wrappers := ps.takeWhile fun t => marked t || kind t == "Paren"
  let explicit := wrappers.any fun t => Raw.Operand.marker t == some true
  let outer := ps.drop wrappers.length
  if explicit && !constant && outer.head?.any (fun t => kind t == "ExpressionStatement") then
    return .statement
  -- An operand of an explicitly forced job is not independently
  -- published at the caller. It can consume a host-only intermediate.
  if outer.any fun t => Raw.Operand.marker t == some true then return .operand explicit
  if explicit then return .forced constant
  return .automatic constant

def demandAt (target : String × String) (task : Bool) (v : Place) (c : Phases.Call) :=
  c.demand.target = target ∧ c.demand.demand = demand task v ∧
    c.demand.underRuntime = (parents v).any (fun t => Raw.Operand.marker t == some false)

def atNode (s : Raw.Universe) (m : Project) (op : Signatures.Conversions)
    (target : String × String) (task : Bool) : Written.Boundary :=
  fun v tag p xs => Signatures.boundary s m op v tag p xs ∧
    ∀ c, Calculus.application tag.syntaxData = some c → demandAt target task v c

-- Guards, data constants, and type dimensions have distinct sources of
-- identity. In particular the key of a named constant is the binder and
-- not a possibly shared initializer span. A type alias is never run.
inductive Job where
  | condition
  | value (binding : Site) (name : String) (annotation : Option Ground)
  | test (directive : Site)
  | extent
  | fallback (ty : Ground)

def Job.address (job : Job) (p : Place) : Callee :=
  (match job with | .value k .. => k | _ => p.key, p.sub)

def Job.isGuard : Job → Bool
  | .condition => true
  | _ => false

def Job.assertion : Job → Option Site
  | .test site => some site
  | _ => none

def Job.ty (defaultType : Spec.Literal → Option Ground) (t : Calculus.Syntax) :
    Job → Option Ground
  | .condition | .test _ => some bool
  | .value _ _ (some ty) | .fallback ty => some ty
  | .extent => some (.native "int")
  | .value _ _ none => do
    let [x] := (Contexts.port t).raw | none
    match x with
    | .untyped l => defaultType l
    | .typed ty _ => return ty

def isShape (s : Raw.Universe) (a : Catalog.Answers) (v : Place) :=
  let t := v.node
  ["Procedure","ProcedureGroup","StructType","UnionType","EnumType","DistinctType",
    "BitFieldType","ProcedureType","BitSetType"].contains (kind t) ||
  (Raw.Types.readScoped s a v.unit v.frames (Raw.Types.definitions s a)
    (Raw.constants s a a) t).any Raw.Types.Part.alias

def sameChild (t : Tree) (k : String) (x : Tree) :=
  (Raw.child t k).any fun y => y.span == x.span

def writtenJob (s : Raw.Universe) (a : Catalog.Answers) (v : Place) : Option Job := do
  let t := v.node
  let parent ← v.parents.head?
  match kind parent with
  | "When" | "WhenExpr" => guard (sameChild parent "cond" t); return .condition
  | "ArrayType" =>
    guard (sameChild parent "len" t && kind t != "PolyType" && !ident t "_")
    return .extent
  | "Declaration" =>
    guard (!Raw.variableGroup parent && !isShape s a v)
    let xs ← Raw.group parent "values"
    let ns ← Raw.localNames v.unit parent
    let i ← xs.findIdx? (fun x => x.span == t.span)
    guard (xs.length == ns.length)
    let n ← ns[i]?
    let ty ← (Raw.child parent "type").mapM (typeAt s a v)
    return .value n.site n.name ty
  | "Call" =>
    let (site,cond) ← Written.assertion v.unit parent
    guard (cond.span == t.span)
    return .test site
  | _ => none

def descendant (v w : Place) :=
  v.unit = w.unit ∧ v.owners = w.owners ∧
  (w.node = v.node ∧ w.parents = v.parents ∨
    ∃ between, w.parents = between ++ v.node::v.parents)

-- Source constants external to this static term must be read through
-- their own lexical lookup. Nested static conditions carry their key.
def needs (s : Raw.Universe) (m : Project) (root pos : Place) (dep : Prerequisites.Input) :=
  let a := m.basis.names.answers
  let n := m.basis.names
  descendant root pos ∧ atSource s m pos ∧
  ((writtenJob s a pos = some .condition ∧ pos.key ≠ root.key ∧ dep = .prior (pos.key,pos.sub)) ∨
   (∃ x b, refers pos ∧ use pos = some x ∧
    NameRules.selects n.project a n.environment pos.key x (.original b) ∧
    let site := Catalog.UseSite.mk pos.key x.root x.selector x.blocks
    (∃ w job, atSource s m w ∧ writtenJob s a w = some job ∧
      (job.address w).1 = b.site ∧ dep = .named site w.sub) ∨
    ((∃ d ∈ m.program.source, d.key.1 = b.site) ∧ dep = .header site)))

def deps (s : Raw.Universe) (m : Project) (v : Place) (t : Calculus.Task) :=
  (∀ g, g ∈ t.dependencies ↔ ∃ pos, needs s m v pos g.item ∧ g.path = pos.guardPath) ∧
    t.dependencies.Nodup

def readOnly (p : Site) : Authority := fun _ => some p

def constantLocal (m : Project) (k : Callee) (l : String × Local) :=
  ∃ ty val, m.basis.constants k = some (ty,val) ∧
    l.2 = ⟨slot k true 0,ty,readOnly k.1,false⟩

def jobLocal (s : Raw.Universe) (m : Project) (root : Place) (l : String × Local) :=
  ∃ pos site sub, needs s m root pos (.named site sub) ∧
    ∃ d, Catalog.resolve m.basis.names.project m.basis.names.answers site = some d ∧
    l.1 = site.root ∧ constantLocal m (d.site,sub) l

def taskFrame (s : Raw.Universe) (m : Project) (root : Place) (t : Calculus.Task) :=
  t.lex.head = ⟨t.key,false,"odin",[],[]⟩ ∧
  t.lex.locals.flatten.Pairwise (fun x y => x.1 ≠ y.1) ∧
  (∀ x, x ∈ t.lex.locals.flatten ↔ jobLocal s m root x) ∧
  t.lex = {head := t.lex.head, locals := t.lex.locals}

def fromJob (s : Raw.Universe) (m : Project) (atom : LexicalAtom)
    (check : Written.Boundary) (v : Place) (j : Job) (t : Calculus.Task) :=
  t.key = j.address v ∧ t.path = v.guardPath ∧ t.asGuard = j.isGuard ∧ t.assertion = j.assertion ∧
    t.instances = v.owners ∧ j.ty m.basis.machine.types.defaultType t.tree = some t.ty ∧
    taskFrame s m v t ∧ deps s m v t ∧ Written.tree atom s m check v t.instances t.tree

end Production.Standard.Final.Phase
