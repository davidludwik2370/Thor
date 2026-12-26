import P3ExternalContracts

/- B9.4a. A host installation supplies physical facts before a project
   or attempt exists. The crate is an input to Rust, never an executable
   or the result of running the Thor driver. -/
namespace Production.Standard.Final.Boundary.Deployment
open Provision Production.Standard.Final.Boundary.Contracts
open PartC (Platform Tree)
open ThorInput (Bytes)
set_option autoImplicit false

-- Platform uses Odin host names. The installer also accepts host aliases.
-- These are build hosts. Do not apply this list to cross-compilation targets.
def supported (host : String × String) : Bool :=
  let x64 := ["amd64","x86_64"].contains host.2
  let arm := ["arm64","aarch64"].contains host.2
  match host.1 with
  | "windows" | "openbsd" => x64
  | "linux" | "macos" | "darwin" | "freebsd" | "netbsd" => x64 || arm
  | _ => false

-- The SDK, executable table and environment are in the kit. Preserve
-- installation-specific prerequisites for extra flags and finite work.
structure Backend where
  image : Bytes
  collections : List (String × String)
  profiles : Scope.Profile → Prop
  resources : Resources → Prop

abbrev Inventory := Kit → String → Option Backend

def lookup (installed : Inventory) (k : Kit) (name : String) : Option Backend := do
  guard (supported k.host)
  let b ← installed k name
  let bs ← External.bytesAt k.tools name
  guard (!bs.isEmpty && b.image == bs)
  return b

def equipment (installed : Inventory) : External.Equipment where
  executable k name bs := ∃ b, lookup installed k name = some b ∧ b.image = bs
  root k name r := ∃ b, lookup installed k name = some b ∧ r ∈ b.collections
  profile k q := ∃ b, lookup installed k q.tool = some b ∧ b.profiles q

def provision (installed : Inventory) : Provisioned :=
  fun k name r => ∃ b, lookup installed k name = some b ∧ b.resources r

-- This is an arbitrary provisioned deployment, including a baseline for
-- nonvacuity. No availability fact here mentions building a source file.
structure Installation where
  installed : Inventory
  baseline : Platform
  width : ["amd64","arm64","aarch64"].contains baseline.host.2
  present : Ready (External.registry (equipment installed)) baseline (defaultTool baseline)
  available : supplied (provision installed) baseline (defaultTool baseline)

def site (d : Installation) : External.Site :=
  ⟨equipment d.installed,d.baseline,d.width,d.present,provision d.installed,d.available⟩

-- The driver uses one logical build key. Resolve it to the actual command
-- before preparation or compilation. Paths in the tree are workspace relative.
inductive Recipe where
  | offline | source | bundle | development
  deriving DecidableEq

def arguments : Recipe → List String
  | .offline => ["build","--release","--locked","--offline","--manifest-path","rust/Cargo.toml"]
  | .source => ["build","--release","--locked","--manifest-path","rust/Cargo.toml","-j","2"]
  | .bundle => ["build","--release","--locked","--manifest-path","rust/Cargo.toml",
                "--bin","thor-rust","-j","2"]
  | .development => ["build","--locked","--manifest-path","rust/Cargo.toml",
                     "--bin","thor-rust","-j","2","--release"]

def issue {α : Type} (recipe : Recipe) (cargo : Kit → Tree → List String → Option α)
    (k : Kit) (files : Tree) (logical : List String) : Option α :=
  if logical == arguments .offline then cargo k files (arguments recipe) else none

-- Keep the original bytes, including all build scripts and embedded files.
structure Workspace where
  files : Tree
  invocation : List String
  manifest : Bytes
  lock : Bytes
  config : Bytes
  script : Bytes

def workspace (files : Tree) (args : List String) : Option Workspace := do
  guard ([Recipe.offline,.source,.bundle,.development].any (fun r => args == arguments r))
  guard ((files.map Prod.fst).eraseDups.length == files.length)
  return ⟨files,args,← External.bytesAt files "rust/Cargo.toml",← External.bytesAt files "rust/Cargo.lock",
    ← External.bytesAt files ".cargo/config.toml",← External.bytesAt files "rust/build.rs"⟩

-- Package preparation can contribute dependency and generated files.
-- It cannot replace the workspace, select user input or supply a binary
-- for the driver. The selected target must occur in the original sources.
structure Expansion where
  entry : String
  additional : Tree
  flags : List String
  environment : List (String × String)

abbrev Prepare := Kit → Workspace → Option Expansion

def resolve (prepare : Prepare) (k : Kit) (files : Tree) (args : List String) : Option Crate := do
  guard (supported k.host)
  let project ← workspace files args
  let unit ← prepare k project
  let _ ← External.bytesAt files unit.entry
  let allFiles := files ++ unit.additional
  guard ((allFiles.map Prod.fst).eraseDups.length == allFiles.length)
  return ⟨unit.entry,allFiles,unit.flags,unit.environment⟩

end Production.Standard.Final.Boundary.Deployment
