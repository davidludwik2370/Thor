import P3GeneralSpecSurface

/- Principal judgments on an abstract, lexically resolved program.
   Runtime occurrences use the closed sum below. A declaration, its
   attributes, generics, imports and promises are premises at their
   scopes, never instructions that an expression can choose to execute. -/
namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Sequence.Fold
set_option autoImplicit false

structure Basis where
  machine : Machine
  names : NamesAt
  calls : CallsAt
  -- Exactly the value entries of the completed static schedule.
  constants : Callee → Option (Ground × Value)
  scalars : Scalars
  tests : Tests
  text : Text
  containers : Containers
  installed : Installed
  builders : Occurrence → Option Builder
  -- Fixed Odin facts for strict, unextended syntax only.
  odin : String → List Supply → Option Primitive
  settings : Argv.Command
  file : String → Option Dialect.Source
  consistent : calls.phase.native = machine.types
  truth : calls.phase.context.truth = (machine.domain bool).read
  callbacks : ∀ k, (headAt calls k).isSome →
    calls.phase.context.layout.callback (some k) = calls.addressOf k

def Basis.sites (b : Basis) (instances : List Callee) : Forms.SiteContext :=
  ⟨b.file,instances,b.settings⟩

-- A conditional declaration or expression has a lexical path. The
-- guard schedule is shared with project selection. Only the selected
-- alternative becomes an operand, so its static log cannot be repeated
-- by a runtime loop or contributed by an excluded declaration.
inductive Form where
  | structural (op : Structural)
  | branch (op : Branch)
  | expression (op : Expression)
  | collection (op : CollectionForm)
  | application (op : ApplicationForm)
  | surface (op : Surface)
  | selected (conditions : Catalog.Path)

def lexical (n : NamesAt) (i : Input) : ApplicationForm → Prop
  | .call a | .query a => resolves n i a
  | .callback .. => True  -- target is a child, resolved in its own scope
  | .reference k => ∃ d, NameRules.selects n.project n.answers n.environment i.site
      (n.cursor i.here) (.original d) ∧ (k.1 = d.site ∨ k ∈ d.candidates)

def construct (b : Basis) : Clause Form
  | .structural op => StructureAt b.machine op
  | .branch op => BranchAt b.machine b.tests op
  | .expression op => ExpressionAt b.machine b.calls b.scalars op
  | .collection op => CollectionAt b.machine b.calls b.scalars b.containers b.settings b.builders op
  | .application op => fun i xs ts r =>
      lexical b.names i op ∧ ApplicationAt b.machine b.calls op i xs ts r
  | .surface op => SurfaceAt b.machine b.calls b.names b.installed b.text b.scalars b.odin op
  | .selected path => fun i xs ts r =>
      Catalog.active b.names.answers path = some true ∧
      i.here.rule = .extension "phase-switch" ∧
      ∃ x, xs = [x] ∧ x.frame = i.lex ∧ ts = x.raw ∧ r = x.meaning ∧
        i.groups = [⟨.active,1⟩]

-- The context comes from the parent, never from a synthetic source node.
-- Propagate through transparent result paths, not through arbitrary
-- descendants (in particular not through another call's return value).
def argumentAt (op : Form) (outer : Bool) (j : Nat) (p : Pattern) : Bool :=
  match op with
  | .application (.call _) | .surface (.service ..) | .surface (.sorted ..) => true
  | .application (.callback ..) => j != 0
  | .surface (.odin name) => name.startsWith "builtin:"
  | .structural .parens | .selected _ => outer
  | .structural (.ternary _) => outer && j != 0
  | .branch (.switchOn ..) => outer && (p matches .yielded _)
  | .branch (.unwrap _) => outer && j != 0
  | _ => false

def regionAt (op : Form) (p : Pattern) : Bool :=
  (p matches .statements) || (op matches .structural .test | .structural .loop)

def inRegion (x : Child) : Child :=
  {x with meaning := {x.meaning with produce := fun e => .expression (x.meaning.produce e)}}

def anonymous (op : Form) (argument : Bool) :=
  argument && (op matches .surface (.text false _))

def schedule (m : Machine) (i : Input) (op : Form) (argument : Bool) (r : Meaning) : Meaning :=
  let hold := anonymous op argument
  let run := fun e =>
    let term := r.produce e
    let held := if hold then Update.one term fun v =>
      sequence (.onFinish (m.release textType (some (m.allocator textType v)) v)) (values [v])
      else term
    if i.here.position.isEmpty then Term.expression held else held
  {r with argument, produce := run, effects := r.effects ++ (if hold then [(i.site,.dispose)] else [])}

def principal (b : Basis) : Clause Form := fun op i xs ts r =>
  let patterns := i.groups.flatMap fun g => List.replicate g.count g.pattern
  let pairs := xs.zip patterns
  patterns.length = xs.length ∧
  (i.here.position = [] → r.argument = false) ∧
  (∀ j (h : j < pairs.length),
    pairs[j].1.meaning.argument = argumentAt op r.argument j pairs[j].2) ∧
  (∃ raw, construct b op i
    (pairs.map fun (x,p) => if regionAt op p then inRegion x else x) ts raw ∧
    r = schedule b.machine i op r.argument raw) ∧
  ∀ x ∈ xs, staticSlots b.machine b.calls x

abbrev Syntax := Forms.Syntax Form

-- No equation dictionary, execution result or compiler-produced tree
-- is a parameter of the language. A clause consumes the very children
-- whose demands and conversions were checked by the structural rule.
def meaning (b : Basis) (instances : List Callee) (f : Lex) (w : Expected)
    (tree : Syntax) (child : Child) :=
  child.frame = f ∧ child.input.want = w ∧
  Derivation b.machine (b.sites instances) (principal b) [] tree child

def body (b : Basis) (instances : List Callee) (h : Linking.Head Ground)
    (outer : Locals) (tree : Syntax) (r : Meaning) :=
  instances.head? = some h.key ∧
  ∃ x, meaning b instances {head := h, locals := outer, tail := h.pureFn, constants := b.constants}
      (expected []) tree x ∧ r = x.meaning ∧ (h.outputs = [] ∨ r.stops)

end Production.Standard.General.Spec.Calculus
