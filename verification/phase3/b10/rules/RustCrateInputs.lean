import CargoDirectives
import RustModuleGraph
import RustBuildOps

/- Read normalized Cargo inputs. Retain the order, dependencies, raw
   environment and complete file set for further Rust judgments. -/
namespace Independent.CrateInputs
open Cargo (Bytes Files)
open Cargo.Inputs (Plan Env Directives Support names compileEnv compileFlags)
open RustItems (Source graph)
set_option autoImplicit false

inductive Switch where
  | library (name artifact : String)
  | cfg (value : String)
  | codegen (value : String)
  deriving BEq, Repr

def Switch.arguments : Switch → List String
  | .library n file => ["--extern",n ++ "=" ++ file]
  | .cfg value => ["--cfg",value]
  | .codegen value => ["-C",value]

def externName (name : String) :=
  Cargo.nameOK name && !name.contains '-'

def option (key value : String) : Option Switch := do
  guard (!value.isEmpty && !value.contains '\x00')
  match key with
  | "--extern" =>
    let name :: paths := value.splitOn "=" | none
    let file := String.intercalate "=" paths
    guard (externName name && !file.isEmpty)
    return .library name file
  | "-C" => return .codegen value
  | "--cfg" => return .cfg value
  | _ => none

def parse : List String → Option (List Switch)
  | [] => some []
  | [_] => none
  | key :: value :: rest => do
    let flag ← option key value
    return flag :: (← parse rest)

def externs (xs : List Switch) : List (String × String) :=
  xs.filterMap fun x => match x with
    | .library name file => some (name,file)
    | _ => none

structure Job where
  name : String
  edition : String
  options : List Switch
  deriving BEq, Repr

def Job.arguments (job : Job) :=
  ["--crate-name",job.name,"--edition=" ++ job.edition,"--crate-type=bin"] ++
    job.options.flatMap Switch.arguments

def decode (argv : List String) : Option Job := do
  let "--crate-name" :: name :: edition :: "--crate-type=bin" :: rest := argv | none
  let some ed := ["2018","2021","2024"].find? (fun e => edition == "--edition=" ++ e) | none
  let flags ← parse rest
  let aliases := (externs flags).map Prod.fst
  guard (externName name && aliases.eraseDups.length == aliases.length)
  let job := Job.mk name ed flags
  guard (job.arguments == argv)
  return job

-- The local library remains a source obligation, like the binary.
-- A file supplied under its expected artifact name does not prove
-- it was compiled from this source or behaves as specified.
structure Request where
  program : Job
  files : Files
  environment : Env
  root : String
  code : List Source
  library : String
  supportCode : List Source
  registry : List (String × String)

def readJob (p : Plan) (d : Directives) (aux : Support) (fs : Files) : Option Request := do
  let job ← decode (compileFlags p d aux)
  let expected := (names p).map fun n => (n,aux.artifact n)
  guard (externs job.options == expected)
  let all := fs ++ aux.generated
  let keys := all.map Prod.fst
  let env := compileEnv d aux
  guard (keys.eraseDups.length == keys.length && BuildOps.validEnv env)
  let _ ← Cargo.read fs p.binary
  let _ ← Cargo.read fs p.library
  let code ← graph all p.binary
  let lib ← graph all p.library
  return ⟨job,all,env,p.binary,code,p.library,lib,expected.tail⟩

theorem lossless (args : List String) (j : Job) (ok : decode args = some j) :
    j.arguments = args := by
  simp only [decode] at ok
  split at ok
  · split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,_,_,_,_,eq,rfl⟩ := ok
      simp [guard,show (failure : Option Unit) = none from rfl] at eq
      exact eq
    · contradiction
  · contradiction

theorem retained {p d aux fs q} (hit : readJob p d aux fs = some q) :
    q.program.arguments = compileFlags p d aux ∧
    q.files = fs ++ aux.generated ∧ q.environment = compileEnv d aux ∧
    q.root = p.binary ∧ q.library = p.library ∧
    (Cargo.read fs p.binary).isSome ∧ (Cargo.read fs p.library).isSome ∧
    (q.files.map Prod.fst).eraseDups.length = (q.files.map Prod.fst).length ∧
    externs q.program.options = (p.packageInfo.library,aux.artifact p.packageInfo.library) :: q.registry ∧
    graph q.files q.root = some q.code ∧ graph q.files q.library = some q.supportCode := by
  simp only [readJob,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨job,parse,_,same,_,unique,_,found,_,foundLib,_,root,_,lib,rfl⟩ := hit
  simp [guard,show (failure : Option Unit) = none from rfl] at same unique
  exact ⟨lossless _ _ parse,rfl,rfl,rfl,rfl,Option.isSome_iff_exists.mpr ⟨_,found⟩,
    Option.isSome_iff_exists.mpr ⟨_,foundLib⟩,by simpa using unique.1,same,root,lib⟩

end Independent.CrateInputs
