import P3FinalLink

/- The source interpretation is a relation. Its inputs are the original
   request and the inherited native operations. A finite table of typed
   occurrences is evidence internal to the relation, never a premise
   demanded of a Thor user. -/
namespace Production.Standard.Final
open PartC (Platform Callee)
open General General.Spec General.Source Source.Sequence.Fold
set_option autoImplicit false

-- Only nominal layout and field information crosses into native type
-- operations. The question of which declarations are selected is Thor's.
structure Shapes where
  types : Layouts
  row : Callee → Option Raw.Types.Row

def shapes (s : Raw.Universe) (a : Catalog.Answers) : Shapes where
  types := Values.declared s a
  row k := (Raw.Types.rowOf (Raw.Types.definitions s a) (.declared k)).map Prod.snd

structure Semantics where
  abi : Values.ABI
  memory : Storage.Memory
  entry : Entry.Interface

abbrev Operations := Scope.Profile → (String × String) → Shapes → Semantics
abbrev Inherited := Provision.Kit → ThorInput.Bytes → Operations

namespace Interpretation

-- Either the typed project has a complete static schedule and link,
-- or a particular positive language rule interrupts them. No proof of
-- mandatory acceptance, totality or compiler agreement is used here.
def elaboration (m : Final.Project) :=
  let b := m.basis
  let p := m.program
  (∃ l logs rows stages,
    Calculus.Scheduled b m.ops p.tasks l logs ∧ Calculus.Linked b m.ops p rows stages) ∨
  ∃ why, Calculus.FailureOf b m.ops p m.data why

structure Bound (s : Raw.Universe) (p : Platform) (i : Origins.Prepared)
    (target : String × String) (op : Semantics) (m : Final.Project)
    (gs : List Storage.Group) : Prop where
  lexical : Scopes.Bound s m
  attributes : Scopes.Policies s m
  written : Phase.bound s m p i op.abi.atom op.abi.conversions target (Values.bufferAt op.abi s m)
  values : Values.Fixed op.abi s m
  frames : Storage.Bound op.abi op.memory s m
    (Phase.inspect s m op.abi.conversions target (Values.bufferAt op.abi s m) false) gs
  table : Link.Bound s m gs
  publicView : Entry.Bound op.entry s i m
  reports : Diagnostics.Bound m
  elaborated : elaboration m

def original (p : Platform) (x : PartC.Input) (i : Origins.Prepared)
    (fs : Raw.Files) (sdk : Raw.SDK.Bundle) (s : Raw.Universe) :=
  Files.selected p x i fs ∧ Raw.SDK.bundle p (Requests.key i) fs = some sdk ∧
    Raw.assembled fs sdk (Physical.effective x) = some s

def fromPages (ops : Operations) (p : Platform) (i : Origins.Prepared)
    (fs : Raw.Files) (sdk : Raw.SDK.Bundle) (s : Raw.Universe) : Reading → Prop
  | .early c cs => Diagnostics.preliminary s i = some (c,cs)
  | .elaborated m =>
    Diagnostics.preliminary s i = none ∧ Files.bound i fs m ∧
    m.basis.names.environment.context = sdk.context ∧
    ∃ target gs, Bound s p i target
      (ops (Scope.profile p i.command) target (shapes s m.basis.names.answers)) m gs

-- Discovery can fail before a complete list of files exists. A physical
-- fault takes precedence over checking whichever files happened to parse.
def read (ops : Operations) (p : Platform) (x : PartC.Input) (i : Origins.Prepared)
    (r : Reading) :=
  (∃ c, Diagnostics.primary (Diagnostics.physical p x i) c ∧ r = .early c []) ∨
  ((∀ c, ¬Diagnostics.physical p x i c) ∧
    ∃ fs sdk s, original p x i fs sdk s ∧ fromPages ops p i fs sdk s r)

end Interpretation

def reviewedSource (native : Inherited) : Final.Source :=
  fun p x i r => ∃ exe, Provision.binary p (Origins.tool p i.command) = some exe ∧
    Interpretation.read (native (Provision.kit p) exe) p x i r

end Production.Standard.Final
