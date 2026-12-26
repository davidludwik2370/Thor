import P3FinalStatic

namespace Production.Standard.Final.Phase
open PartC (Site Callee Platform)
open General General.Spec General.Spec.Calculus General.Source Source.Sequence.Fold
open Scopes Written
open ThorFrontParse (Tree)
set_option autoImplicit false

-- A compile-time switch evaluates its subject once. A miss continues
-- to the next label, and the default is considered only after all misses.
-- Keep one answer bit per original arm for Catalog.active. These bits
-- are consequences of the selection, not new independent choices.
def switchShape (t : Tree) : Option Raw.Body.Switch.Syntax :=
  if Raw.staticSwitch t then arms t else Raw.Body.Switch.surface t "CompileSwitchExpr"

def select (u : Frontend.Unit) (r : Tree → Option Raw.Constant)
    (shape : Raw.Body.Switch.Syntax) : Option (List (Site × Bool)) := do
  let subject ← shape.selector.mapM r
  let defaults := shape.rows.filter (·.tests.isEmpty)
  guard (defaults.length ≤ 1)
  let miss := defaults.head?.map (·.body.span)
  let labels := shape.rows.map (fun z => (z.tests,some z.body.span))
  let chosen ← Raw.Body.Switch.first (Raw.Body.Switch.staticTest u r subject) (some miss) labels
  return shape.rows.map fun z => (Raw.site u z.body,chosen == some z.body.span)

def rows (s : Raw.Universe) (m : Project) (v : Place) := do
  let a := m.basis.names.answers
  let known := fun p => ((m.basis.constants (p,v.sub)).bind fun value =>
    Raw.ScalarInput.constant value.2) <|> Raw.constants s a a p
  let get := fun t => ((m.basis.constants (Raw.site v.unit t,v.sub)).bind fun value =>
    Raw.ScalarInput.constant value.2) <|> Raw.scalarIn v.frames s a a v.unit known t
  select v.unit get (← switchShape v.node)

def flag (m : Project) (v : Place) (k : Site) (bit : Bool) (t : Calculus.Task) :=
  t.key = (k,v.sub) ∧ t.path = v.guardPath ∧ t.instances = v.owners ∧
    t.asGuard ∧ t.assertion = none ∧ t.ty = bool ∧ t.dependencies = [] ∧
    t.lex = {head := ⟨t.key,false,"odin",[],[]⟩,locals := []} ∧
    Forms.Placed (m.basis.sites t.instances) [] t.tree ∧
    ∃ tag port, t.tree = .node tag port [] [] ∧ tag.atUse.atSource = k ∧
      tag.syntaxData = .structural (.literal (.scalar (.flag bit)))

def origin (s : Raw.Universe) (m : Project) (v : Place) (job : Job) :=
  atSource s m v ∧
  (writtenJob s m.basis.names.answers v = some job ∨
   ∃ d ∈ m.program.source, ∃ h f x,
     Signatures.competing s m h d.key.1 ∧ v.owners = d.key::d.enclosing ∧
     x ∈ h.ins ∧ f ∈ d.header.inputs ∧ f.binder = x.pos ∧
     x.fill = some v.node ∧ f.param.supplied = none ∧
     (Raw.Types.inlineLiteral x.field).isNone ∧ job = .fallback f.param.type)

def sourceTask (s : Raw.Universe) (m : Project) (atom : LexicalAtom)
    (check : Written.Boundary) (t : Calculus.Task) :=
  (∃ v job, origin s m v job ∧ fromJob s m atom check v job t) ∨
  (∃ v rs k bit, atSource s m v ∧ rows s m v = some rs ∧
    (k,bit) ∈ rs ∧ flag m v k bit t)

-- Only active places can generate jobs. Absence of a complete static
-- ledger is not evidence of an error. Computed, earlier and Scheduled
-- still govern success, a partial prefix and static divergence.
structure Agenda (s : Raw.Universe) (m : Project) (atom : LexicalAtom)
    (check : Written.Boundary) : Prop where
  unique : (m.program.tasks.map Calculus.Task.key).Nodup
  faithful : ∀ t ∈ m.program.tasks, sourceTask s m atom check t
  required : ∀ v j, origin s m v j →
    ∃ t ∈ m.program.tasks, fromJob s m atom check v j t
  cases : ∀ v, atSource s m v → (switchShape v.node).isSome →
    ∃ rs, rows s m v = some rs ∧ ∀ z ∈ rs, ∃ t ∈ m.program.tasks, flag m v z.1 z.2 t

def inspect (s : Raw.Universe) (m : Project) (op : Signatures.Conversions)
    (target : String × String) (extra : Written.Boundary) (task : Bool) : Written.Boundary :=
  fun v tag port xs => atNode s m op target task v tag port xs ∧ extra v tag port xs

def bound (s : Raw.Universe) (m : Project) (p : Platform) (i : Origins.Prepared)
    (atom : LexicalAtom) (op : Signatures.Conversions) (target : String × String)
    (extra : Written.Boundary) :=
  m.basis.calls.phase.config = Source.Sequence.Fold.profile i.command ∧
    m.basis.calls.phase.context.host = p.host ∧
    ∃ img, Raw.config p i = some img ∧ target = (img.system,img.arch) ∧
      let check := inspect s m op target extra
      Signatures.table s m ∧ Written.bodies atom s m (check false) ∧ Agenda s m atom (check true)

end Production.Standard.Final.Phase
