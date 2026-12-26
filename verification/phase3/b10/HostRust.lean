import P3RustOperations

/- External language judgments are inputs to the relative theorem, never
   selected by the compiler proof. This file knows neither Revision.sources
   nor the behavior the translation is supposed to have. -/
namespace Production.Standard.Final.Binding
open Boundary Boundary.Contracts Provision
open PartC (Platform Tree Attempt Input)
open ThorInput (Bytes)
set_option autoImplicit false

-- The manifest describes the selected name and actual tool image.
-- A lookup cannot substitute alternate bytes.
structure Capabilities where
  collections : List (String × String)
  extra : Scope.Profile → Prop
  supplied : Resources → Prop

abbrev Manifest := Kit → String → Bytes → Option Capabilities

def inventory (manifest : Manifest) (k : Kit) (word : String) :
    Option Deployment.Backend := do
  guard (Deployment.supported k.host)
  let image ← External.bytesAt k.tools word
  guard (!image.isEmpty)
  let info ← manifest k word image
  return ⟨image,info.collections,info.extra,info.supplied⟩

-- Only availability of the default tool on one provisioned baseline.
-- Live, building the review workspace and even one successful tool job
-- remain separate obligations.
structure Provisioning where
  manifest : Manifest
  baseline : Platform
  width : ["amd64","arm64","aarch64"].contains baseline.host.2
  present : Ready (External.registry (Deployment.equipment (inventory manifest)))
    baseline (defaultTool baseline)
  available : supplied (Deployment.provision (inventory manifest)) baseline (defaultTool baseline)

def deploy (p : Provisioning) : Deployment.Installation :=
  ⟨inventory p.manifest,p.baseline,p.width,p.present,p.available⟩

namespace Rust

-- The Rust operational interface exposes local transitions, never a
-- classification of a Thor request or a choice of a completed trace.
-- A single transition may perform an OS operation and update the view.
inductive Instruction (σ : Type) where
  | advance (next : σ)
  | perform (effect : Event) (next : σ)
  | exit (status : Int)
  | fault (reason : String)
  | undefined

def decode {σ : Type} : Instruction σ → RustOps.Step σ
  | .advance next => .next none next
  | .perform (.exit _) _ | .perform (.fault _) _ => .undefined
  | .perform op next => .next (some op) next
  | .exit n => .exit n
  | .fault why => .fault why
  | .undefined => .undefined

-- Independent primitive judgments of the selected toolchain. Static
-- acceptance gives a typed body. The dynamic inputs arrive only at
-- initialization. Cargo interprets the script's actual output, not
-- private Rust state or the application that will subsequently run.
structure Primitives where
  Body : Type
  Registers : Type
  typecheck : Kit → RustOps.Source → Option Body
  script : Body → Deployment.Workspace → Registers
  enter : Body → Crate → Tree → Attempt → Input → Registers
  snapshot : Registers → Snapshot
  instruction : Body → Registers → Instruction Registers → Prop
  obligatory : Body → (Nat → Option Registers) → Trace → Prop
  cargo : Kit → Deployment.Workspace → Snapshot → Option Deployment.Expansion

structure Typed (p : Primitives) where
  kit : Kit
  unit : RustOps.Source
  body : p.Body

def elaborate (p : Primitives) (k : Kit) (source : RustOps.Source) : Option (Typed p) := do
  return ⟨k,source,← p.typecheck k source⟩

def machine (p : Primitives) (obj : Typed p) : RustOps.Machine where
  State := p.Registers
  visible := p.snapshot
  step q op := ∃ instr, p.instruction obj.body q instr ∧ decode instr = op
  required _ := p.obligatory obj.body

def startState (p : Primitives) (obj : Typed p) (start : RustOps.Start) :
    Option p.Registers :=
  match obj.unit, start with
  | .script w, .script => some (p.script obj.body w)
  | .binary c, .application disk a x => some (p.enter obj.body c disk a x)
  | _, _ => none

def product (p : Primitives) (obj : Typed p) (q : p.Registers) :
    Option Deployment.Expansion :=
  match obj.unit with
  | .script w => p.cargo obj.kit w (p.snapshot q)
  | .binary _ => none

def language (p : Primitives) : RustOps.Language where
  Object := Typed p
  elaborate := elaborate p
  machine := machine p
  load := startState p
  expansion := product p

end Rust
end Production.Standard.Final.Binding
