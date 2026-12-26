import RustStaticSource

namespace Independent.RustStatic
open Cargo (Files)
open Cargo.Inputs (Env)
open CrateInputs (Switch)
set_option autoImplicit false

-- Only options with specified static effects. In particular, arbitrary
-- --extern flags cannot be treated as evidence for a usable library.
def features : List Switch → Option Names
  | [] => some []
  | .cfg value :: rest => do
    let ["feature",s] := value.splitOn "=" | none
    return (← feature s) :: (← features rest)
  | .codegen value :: rest => do
    guard (["opt-level=0","opt-level=1","opt-level=2","opt-level=3","codegen-units=1",
      "strip=debuginfo","strip=symbols","lto=thin","lto=fat"].contains value)
    features rest
  | .library .. :: _ => none

def options (flags : Words) : Option Names := do
  if ["2018","2021","2024"].any (fun ed => flags == ["--edition=" ++ ed]) then return []
  let job ← CrateInputs.decode flags
  guard (ident job.name)
  features job.options

structure Binding where
  owner : Names
  name : String
  deriving BEq, Repr, DecidableEq

inductive Error where
  | entry
  | duplicate (site : Binding)
  | invisible (atSite target : Binding)
  | missing (atSite target : Binding)
  | mismatch (site : Binding) (expected actual : Ty)
  deriving BEq, Repr, DecidableEq

inductive Value where
  | unit
  | truth (b : Bool)
  | number (v : Nat)
  | call (target : Binding)
  deriving BEq, Repr, DecidableEq

structure Typed where
  site : Binding
  result : Ty
  term : Value
  finish : End
  deriving BEq, Repr, DecidableEq

abbrev Program := List Typed
abbrev Result := Except Error Program

def signature (modules : List Module) (site : Binding) : Option Function := do
  let m ← modules.find? (·.path == site.owner)
  m.functions.find? (·.name == site.name)

-- Paths in this grammar start at the current module. The first child
-- is visible to its parent. Further hops and the member must be public.
def resolve (modules : List Module) (origin : Binding) (here : Names) :
    Names → Except Error (Binding × Ty)
  | [] => .error (.missing origin ⟨here,""⟩)
  | [name] => do
    let key := Binding.mk here name
    let some f := signature modules key | throw (.missing origin key)
    if origin.owner != here && !f.exported then throw (.invisible origin key)
    return (key,f.result)
  | part :: next :: more => do
    let key := Binding.mk here part
    let some m := modules.find? (·.path == here) | throw (.missing origin key)
    let some visible := m.children.lookup part | throw (.missing origin key)
    if origin.owner != here && !visible then throw (.invisible origin key)
    resolve modules origin (here ++ [part]) (next :: more)

-- External names are in scope in each module of the application.
-- A nearer module wins. Closed library units do not inherit the
-- application's extern prelude.
def target (external : Names) (modules : List Module) (site : Binding)
    (path : Names) : Except Error (Binding × Ty) := do
  if let first :: next :: rest := path then
    if external.contains first && !(site.owner.head?.any external.contains) then
      let some here := modules.find? (·.path == site.owner) | throw (.missing site site)
      if !(here.children.any (·.1 == first)) then
        return ← resolve modules site [first] (next :: rest)
  resolve modules site site.owner path

def infer (external : Names) (modules : List Module) (site : Binding) : Atom → Except Error (Value × Ty)
  | .unit => .ok (.unit,.unit)
  | .truth b => .ok (.truth b,.boolean)
  | .number n => .ok (.number n,.int32)
  | .call path => do
    let (target,t) ← target external modules site path
    return (.call target,t)

-- Calls use the complete signature table. Traversing the call graph
-- here would confuse recursive calls with nontermination at build time.
def bind (external : Names) (modules : List Module) (owner : Names) (f : Function) : Except Error Typed := do
  let site := Binding.mk owner f.name
  let (term,t) ← infer external modules site f.body.term
  let (required,actual) := match f.body.finish with
    | .value => (f.result,t)
    | .discard => (f.result,Ty.unit)
    | .exit => (Ty.int32,t)
  if required != actual then throw (.mismatch site required actual)
  return ⟨site,f.result,term,f.body.finish⟩

def check (external : Names) (modules : List Module) : Result := do
  for m in modules do
    for f in m.functions do
      if (m.functions.filter (·.name == f.name)).length != 1 then
        throw (.duplicate ⟨m.path,f.name⟩)
  let some main := signature modules ⟨[],"main"⟩ | throw .entry
  if main.result != .unit then throw .entry
  let code ← modules.mapM fun m => m.functions.mapM (bind external modules m.path)
  return code.flatten

-- Unsupported syntax, options and source layouts have no judgment. A
-- recognized error is distinct from an unsupported input.
def derive (files : Files) (root : String) (flags : Words) (env : Env) :
    Option Result := do
  let cfg ← options flags
  guard (BuildOps.validEnv env && Cargo.rustFile root)
  let sources ← RustItems.graph files root
  let ms ← sources.mapM (items cfg)
  return check [] ms

end Independent.RustStatic
