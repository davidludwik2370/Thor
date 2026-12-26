import P3FinalStorage
import P3GeneralSourceInterface

namespace Production.Standard.Final.Entry
open PartC (Site Callee Value Shared)
open General General.Source General.Spec General.Spec.Calculus Source.Sequence.Fold
open Scopes
set_option autoImplicit false

-- Host-dependent data are local ABI operations. Entry selection and
-- actual argument checking below do not consult a compiled module.
structure Interface where
  display : Ground → String
  layout : Ground → PartC.Layout
  arguments : List String → Code
  testType : Ground
  testInput : Site → Code
  testClose : Site → List Value → Code

def marked (d : Raw.Decl) (name : String) :=
  (words d).any fun groups => groups.any fun xs => xs.length == 1 && xs.head?.any (·.text == name)

def linkName (d : Raw.Decl) :=
  ((words d).getD []).findSome? fun xs => do
    let [a,b,c] := xs | none
    guard (a.text == "link_name" && b.text == "=")
    Production.Literal.unquote c.text

def library (c : Argv.Command) :=
  let mode := (c.flags.reverse.find? (·.startsWith "-build-mode:")).map
    (fun x => (x.drop "-build-mode:".length).toString)
  c.flags.contains "-no-entry-point" || mode.any (fun mode => !["exe","test"].contains mode)

def testing (c : Argv.Command) :=
  c.action == .test || c.flags.contains "-build-mode:test"

def kind (c : Argv.Command) (main : Option Callee) (tests : List Callee) : Option EntryKind :=
  if library c then some .library
  else if testing c then some (.tests tests)
  else if main.isNone && [.check,.vet,.doc,.strip,.transpile].contains c.action then some .library
  else main.map EntryKind.process

def testHeader (api : Interface) (h : Linking.Head Ground) :=
  h.pureFn = false ∧ h.key.2 = [] ∧ h.outputs = [] ∧
    ∃ f, h.inputs = [f] ∧ f.param.type = api.testType ∧ f.param.variadic = false

def tests (s : Raw.Universe) (a : Catalog.Answers) (root : String) :=
  (Raw.Check.active s a).map fun keys => keys.filterMap fun k => do
    let d ← Raw.declared s a k
    guard (d.unit.file.dir == root && marked d "test")
    return (k,([] : Raw.Substitution))

def selected (i : Origins.Prepared) (s : Raw.Universe) (a : Catalog.Answers) := do
  let root := (← i.entries.head?).dir
  kind i.command (Raw.mainKey s a root) (← tests s a root)

def name (s : Raw.Universe) (d : Raw.Decl) : Option String :=
  if marked d "export" then some ((linkName d).getD d.binder.entry.name)
  else if d.binder.entry.visibility == .external then Raw.Process.symbolOf s d
  else none

-- Context.invoke names a logical observation, not necessarily a linker
-- symbol. Keep ordinary symbols unchanged. Separate concrete instances
-- of a public template by its full substitution, including value
-- arguments. Ignore discovery order just as Selection.sameKey does.
-- The leading NUL is outside the linker namespace.
private def fields (xs : List String) :=
  String.join (xs.map fun x => toString x.length ++ ":" ++ x)

def selector (symbol : String) : Raw.Substitution → String
  | [] => symbol
  | args =>
    let parts := args.map fun (name,v) =>
      fields [name,v.ty,toString v.bits,fields (v.references.map fun (slot,r) =>
        fields [toString slot,toString r.object,toString r.generation,toString r.offset])]
    String.singleton (Char.ofNat 0) ++ fields (symbol :: parts.mergeSort)

def publicTarget (s : Raw.Universe) (a : Catalog.Answers) (k : Callee) :
    Option (String × Callee) := do
  let decl ← Raw.declared s a k.1
  guard (!decl.binder.entry.name.isEmpty && !marked decl "test")
  return (selector (← name s decl) k.2,k)

def exported (s : Raw.Universe) (a : Catalog.Answers) (d : Procedure) :
    Option (String × Callee) := do
  guard (d.enclosing.isEmpty && d.hook == .ordinary)
  publicTarget s a d.key

-- A public name is necessary but not sufficient. The same Entry
-- relation checks conversion, arity, callbacks, storage and preconditions
-- for a caller and for the corresponding stand-alone proof obligation.
def admits (m : Final.Project) : PartC.Context → Prop
  | .start _ store => m.program.launch.kind ≠ .library ∧
      Scope.bytes store.external ∧ store = ⟨[],[],[],[],[],store.external⟩
  | .invoke symbol vs store =>
    let c := m.basis.calls.phase.context
    ∃ k h b, m.program.exports.lookup symbol = some k ∧
      c.program.head k = some h ∧ c.program.body k = some b ∧
      ∃ q, HEq q (Control.config c.project (Production.Authority.enter store vs)
        (.call k k.1 vs) [] 0) ∧ Incoming.Entry c.layout (c.clauses k) c.project c.program h b q

def signature (api : Interface) (sym : String) (h : Linking.Head Ground) : Raw.Process.Signature :=
  let convention := if h.convention == "odin" then "proc" else "proc \"" ++ h.convention ++ "\""
  let ins := h.inputs.map fun x =>
    match x.param.variadic,x.param.type with
    | true,.slice t => ".." ++ api.display t
    | _,t => api.display t
  (sym,convention,ins,h.outputs.map fun y => api.display y.type)

def describe (api : Interface) (s : Raw.Universe) (m : Final.Project) (k : Site) :
    Option Raw.Process.Exports := do
  let a := m.basis.names.answers
  let some d := Raw.declared s a k | return {}
  let some symbol := name s d | return {}
  if d.binder.entry.name.isEmpty || Raw.variableGroup d.binder.declaration then return {}
  if let some (sig,_) := d.routine then
    if Raw.Types.hasPoly sig then return {function := some (← Raw.Process.template symbol d)}
    let proc ← m.program.source.find? (·.key == (k,[]))
    let h := proc.header
    let callback := fun t => (arrow m.basis.machine.types t).isSome ||
      (Raw.Types.tableElement t).any fun e => (arrow m.basis.machine.types e).isSome
    if h.inputs.any (fun x => callback x.param.type) || h.outputs.any (fun y => callback y.type) then
      return {function := some (← Raw.Process.writtenSignature symbol d false)}
    return {function := some (signature api symbol h)}
  let link := fun key => do Raw.Process.symbolOf s (← Raw.declared s a key)
  match Raw.Types.definitions s a k with
  | some (.mixed gs) =>
    return {function := some (symbol,"proc group",← gs.mapM (link ∘ Raw.Types.memberSite),[])}
  | some (.family gs) =>
    return {function := some (symbol,"proc group",← gs.mapM (fun g => link g.head.key.1),[])}
  | some (.target h) => return {function := some (symbol,"proc alias",[← link h.head.key.1],[])}
  | some (.record key _) =>
    if key.1 == k then return {record := some {(api.layout (.declared key)) with identity := symbol}}
    return {aliasName := some (symbol,← link key.1)}
  | some (.type ty) => return {aliasName := some (symbol,api.display ty)}
  | _ => return {}

def publicView (api : Interface) (s : Raw.Universe) (m : Final.Project) : Option PartC.Public := do
  let keys ← Raw.Check.active s m.basis.names.answers
  let rows ← keys.mapM (describe api s m)
  return ⟨s.project.units.map Catalog.Unit.name,rows.filterMap (·.record),
    rows.filterMap (·.function),rows.filterMap (·.aliasName)⟩

structure Bound (api : Interface) (s : Raw.Universe) (i : Origins.Prepared) (m : Final.Project) : Prop where
  mode : selected i s m.basis.names.answers = some m.program.launch.kind
  tests : ∀ ks, m.program.launch.kind = .tests ks → ∀ k ∈ ks,
    ∃ d ∈ m.program.source, d.key = k ∧ testHeader api d.header
  args : m.program.launch.arguments = api.arguments
  setup : m.program.launch.testInput = api.testInput
  cleanup : m.program.launch.testClose = api.testClose
  inputs : m.program.launch.admitted = admits m
  symbols : m.program.exports = m.program.source.filterMap (exported s m.basis.names.answers)
  names : publicView api s m = some m.program.publicNames

end Production.Standard.Final.Entry
