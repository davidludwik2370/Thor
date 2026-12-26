import RustStaticLink
import RustCrateDispatch

namespace Production.Standard.Final.Binding.PackageOps.Static
open Boundary Boundary.Contracts Provision
open Independent.RustStatic (linked)
open Independent.Cargo.Inputs (Plan Directives Support compileFlags compileEnv)
open Independent.CrateInputs (Request readJob)
open Application (crate)
set_option autoImplicit false

-- The input catalog records dependency origins from the installation and
-- workspace. It has no access to the result of typechecking or execution.
abbrev Origins := Kit → Crate → Independent.RustStatic.Catalog

def derive (sources : Origins) (k : Kit) (c : Crate) : Option Independent.RustStatic.Result :=
  linked (sources k c) c.files c.root c.flags c.environment

-- The same projection must recover the independently resolved program
-- from every accepted body. Unrecognized inputs impose no new law.
def Rule (sources : Origins) (p : Rust.Primitives) (view : p.Body → Option Independent.RustStatic.Program) : Prop :=
  ∀ k c r, derive sources k c = some r → match r with
    | .error _ => p.typecheck k (.binary c) = none
    | .ok prog => ∃ b, p.typecheck k (.binary c) = some b ∧ view b = some prog

theorem decision (sources : Origins) (p : Rust.Primitives) (view : p.Body → Option Independent.RustStatic.Program)
    (law : Rule sources p view) (k : Kit) (c : Crate) (r : Independent.RustStatic.Result)
    (h : derive sources k c = some r) :
    RustOps.accepted (Rust.language p) k c = r.toOption.map (fun _ => c) := by
  have known := law k c r h
  cases r with
  | error e =>
    change p.typecheck k (.binary c) = none at known
    simp [RustOps.accepted,Rust.language,Rust.elaborate,known,Except.toOption]
  | ok program =>
    obtain ⟨body,ok,_⟩ := known
    simp [RustOps.accepted,Rust.language,Rust.elaborate,ok,Except.toOption]

-- Applies to the exact crate passed by Cargo. Neither preparation nor
-- a successful derivation is a premise of the production statement.
theorem resolution (sources : Origins) (ops : Operations)
    (view : ops.base.Body → Option Independent.RustStatic.Program) (law : Rule sources ops.base view)
    (k : Kit) (fs : PartC.Tree) (args : List String)
    (w : Deployment.Workspace) (host : Deployment.supported k.host)
    (opened : Deployment.workspace fs args = some w)
    (p : Plan) (d : Directives) (aux : Support)
    (built : RustOps.prepare (Rust.language (project ops)) k w =
      some ⟨p.binary,aux.generated,compileFlags p d aux,compileEnv d aux⟩)
    (q : Request) (found : readJob p d aux fs = some q)
    (r : Independent.RustStatic.Result) (derived : derive sources k (crate q) = some r) :
    RustOps.resolve (Rust.language (project ops)) k fs args =
      r.toOption.map (fun _ => crate q) := by
  rw [Application.dispatch ops k fs args w host opened p d aux built q found]
  rw [← decision sources ops.base view law k _ r derived]
  simp only [RustOps.accepted,Rust.language,Rust.elaborate]
  cases ops.base.typecheck k (.binary (crate q)) <;> rfl

-- Static consistency alone must not be mistaken for live Rust. This
-- witness delivers each derived body and has no dynamic behavior.
def staticOnly (sources : Origins) : Rust.Primitives where
  Body := Independent.RustStatic.Program
  Registers := Unit
  typecheck k unit := match unit with
    | .script _ => none
    | .binary c => (derive sources k c).bind Except.toOption
  script _ _ := ()
  enter _ _ _ _ _ := ()
  snapshot _ := ⟨[],[]⟩
  instruction _ _ _ := False
  obligatory _ _ _ := False
  cargo _ _ _ := none

theorem consistent (sources : Origins) : Rule sources (staticOnly sources) some := by
  intro k c r h
  cases r <;> simp [staticOnly,h,Except.toOption]

end Production.Standard.Final.Binding.PackageOps.Static
