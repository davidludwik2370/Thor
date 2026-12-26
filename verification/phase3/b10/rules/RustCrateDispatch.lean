import CargoOperations
import RustCrateInputs

namespace Production.Standard.Final.Binding.PackageOps.Application
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs (Plan Directives Support compileFlags compileEnv)
open Independent.CrateInputs (Request readJob retained)
set_option autoImplicit false

def crate (q : Request) : Crate :=
  ⟨q.root,q.files,q.program.arguments,q.environment⟩

-- The exact input reaches the existing Rust elaborator. Its decision
-- remains an obligation, independent of module discovery and Cargo.
theorem dispatch (ops : Operations) (k : Kit) (fs : PartC.Tree) (args : List String)
    (w : Deployment.Workspace) (host : Deployment.supported k.host)
    (opened : Deployment.workspace fs args = some w)
    (p : Plan) (d : Directives) (aux : Support)
    (built : RustOps.prepare (Rust.language (project ops)) k w =
      some ⟨p.binary,aux.generated,compileFlags p d aux,compileEnv d aux⟩)
    (q : Request) (found : readJob p d aux fs = some q) :
    RustOps.resolve (Rust.language (project ops)) k fs args =
      if (ops.base.typecheck k (.binary (crate q))).isSome then some (crate q) else none := by
  obtain ⟨flags,files,env,entry,_,root,_,unique,_⟩ := retained found
  rw [files] at unique
  simp only [List.map_append,List.length_append,List.length_map] at unique
  change (External.bytesAt fs p.binary).isSome = true at root
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp root
  have delivered : Deployment.resolve (RustOps.prepare (Rust.language (project ops))) k fs args =
      some (crate q) := by
    simp only [crate,files,entry,flags,env]
    simp [Deployment.resolve,host,opened,built,hit,unique,guard]
  unfold RustOps.resolve
  rw [delivered]
  change RustOps.accepted (Rust.language (project ops)) k (crate q) = _
  simp only [RustOps.accepted,Rust.language,Rust.elaborate,project]
  cases ops.base.typecheck k (.binary (crate q)) <;> rfl

end Production.Standard.Final.Binding.PackageOps.Application
