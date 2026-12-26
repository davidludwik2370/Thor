import P3FinalExecution

/- Package bindings and captures. The package has one slot per binding,
   even when several procedures in different files use the same value.
   Static bindings have a value and never get a writable runtime slot. -/
namespace Production.Standard.Final.Storage
open PartC (Site Callee Value)
open General General.Source General.Spec General.Spec.Calculus Source.Sequence.Fold
open Scopes
set_option autoImplicit false

structure Memory where
  pointerBytes : Nat
  decode : Activation.Decode
  address : Slot → Ground → Value
  reserve : Slot → Ground → Code
  scratch : Code
  publish : List Ground → Value → List Value → Code
  close : Value → Code

abbrev Frame := List (String × Local)

def environment (mem : Memory) (xs : Frame) : Env :=
  xs.map fun (_,x) => (x.slot,mem.address x.slot x.ty)

def packageVar (s : Raw.Universe) (m : Final.Project) (v : Place) :=
  atSource s m v ∧ v.owners = [] ∧ v.frames = [] ∧
    Written.kind v.node = "Declaration" ∧ Raw.variableGroup v.node

def selected (m : Final.Project) (v : Place) (name : String) (key : Site) :=
  let n := m.basis.names
  ∃ x d, use v = some x ∧ x.root = name ∧ refers v ∧
    NameRules.selects n.project n.answers n.environment v.key x (.original d) ∧ d.site = key

def free (m : Final.Project) (vs : Frame) (v : Place)
    (x : String × Local) :=
  selected m v x.1 x.2.slot.declared.1 ∧
    (x ∈ vs ∨ ∃ t ∈ m.program.tasks, (t.instances = [] ∨ t.instances.IsSuffix v.owners) ∧
      Phase.constantLocal m t.key x)

def captures (s : Raw.Universe) (m : Final.Project) (vs : Frame)
    (applies : Place → Prop) (xs : Locals) :=
  (xs.flatten.map Prod.fst).Nodup ∧ ∀ x, x ∈ xs.flatten ↔
    ∃ v, atSource s m v ∧ applies v ∧ free m vs v x

-- One converted result per position, including blanks. Evaluate the
-- whole RHS before the first store. No extra evaluation for a tuple.
def assign (b : Basis) (mem : Memory) (ns : List Binder) (ts : List Ground)
    (vs : List Value) : Code :=
  if ts.length != vs.length || ns.length != ts.length then Choice.bad
  else Control.ordered ((ns.zip (ts.zip vs)).map fun (n,t,v) =>
    if n.name == "_" then Control.skip
    else b.machine.write n.site (mem.address (slot (n.site,[]) true 0) t) v)

structure Group where
  place : Place
  fields : Frame
  trees : List Calculus.Syntax
  code : Code
  log : List PartC.Effect

def initial (abi : Values.ABI) (mem : Memory) (s : Raw.Universe) (m : Final.Project)
    (check : Written.Boundary) (vs : Frame) (g : Group) :=
  let v := g.place
  let a := m.basis.names.answers
  let key : Callee := (v.key,[])
  let ty := Written.ascribed s a v
  packageVar s m v ∧
    ∃ ns ts, Written.binders v ty = some ns ∧ Raw.group v.node "values" = some ts ∧
      if ts.isEmpty then
        ∃ t, ty = some t ∧
          g.fields = ns.filterMap (fun n =>
            if n.name == "_" then none else
            some (n.name,⟨slot (n.site,[]) true 0,t,copiedAccess n clear,n.cleanup⟩)) ∧
          g.trees = [] ∧ g.code = Control.skip ∧ g.log = []
      else ∃ locals, ∃ xs : List Child, ∃ wants, captures s m vs (Phase.descendant v) locals ∧
        ts.length = xs.length ∧ g.trees.length = ts.length ∧
        Spec.parts (ns.map Binder.demand) (xs.map (fun x : Child => x.raw.length)) = some wants ∧
        (∀ (j : Nat) t x, ts[j]? = some t → xs[j]? = some x →
          ∃ tree want, g.trees[j]? = some tree ∧ wants[j]? = some want ∧
            Written.tree abi.atom s m check (v.down t []) [] tree ∧
            Calculus.meaning m.basis [] {head := ⟨key,false,"odin",[],[]⟩, locals := locals, constants := m.basis.constants} want tree x) ∧
        declaration m.basis.machine.types .package key 0 [[]] ns (xs.map Child.payload)
          (xs.map Child.edges) [g.fields] ∧
        g.log = xs.flatMap (·.meaning.compileTime) ∧
        g.code = Control.Term.bind
          (Control.ordered (args xs m.basis.machine (environment mem vs)))
          (assign m.basis mem ns (xs.flatMap Child.results))

def beforeGroup (s : Raw.Universe) (m : Final.Project) (order : List String)
    (g h : Group) :=
  let rank := fun x : Group => order.idxOf x.place.unit.file.dir
  rank g < rank h ∨ (rank g = rank h ∧
    ∃ v, atSource s m v ∧ Phase.descendant h.place v ∧
      ∃ x ∈ g.fields, selected m v x.1 x.2.slot.declared.1)

structure Bound (abi : Values.ABI) (mem : Memory) (s : Raw.Universe)
    (m : Final.Project) (check : Written.Boundary) (gs : List Group) : Prop where
  once : (gs.map (·.place.key)).Nodup
  complete : ∀ v, packageVar s m v → ∃ g ∈ gs, g.place = v
  fresh : ((gs.flatMap Group.fields).map (·.2.slot)).Nodup
  faithful : ∀ g ∈ gs, initial abi mem s m check (gs.flatMap Group.fields) g
  order : ∃ dirs, Raw.Startup.route (Raw.Body.dependencies s.project m.basis.names.answers)
      (s.project.units.map Catalog.Unit.path) = some dirs ∧
    ∀ g ∈ gs, ∀ h ∈ gs, beforeGroup s m dirs g h →
      (gs.map (·.place.key)).idxOf g.place.key < (gs.map (·.place.key)).idxOf h.place.key
  init : m.program.launch.globals =
    ((gs.flatMap Group.fields).map fun (_,x) => mem.reserve x.slot x.ty) ++ gs.map Group.code
  compileTime : m.program.launch.globalLog = gs.flatMap Group.log
  lexical : ∀ d ∈ m.program.source, captures s m (gs.flatMap Group.fields)
    (fun v => v.owners = d.key :: d.enclosing) d.captured
  ops : m.ops = ⟨fun _ => environment mem (gs.flatMap Group.fields),
    mem.scratch,mem.publish,mem.close⟩
  width : m.basis.calls.phase.context.project.pointerBytes = mem.pointerBytes
  contracts : m.data = Activation.data mem.decode m.basis.calls.phase.context
  labels : Execution.observed s m
  representation : ∀ store t v x, abi.layout.represents store t v x →
    mem.decode store t v = x

end Production.Standard.Final.Storage
