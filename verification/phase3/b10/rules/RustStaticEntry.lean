import RustStaticCoverage

namespace Independent.RustStatic
open Cargo (Files Bytes)
set_option autoImplicit false

private theorem first {fs path srcs cfg ms}
    (graph : RustItems.graph fs path = some srcs)
    (parsed : srcs.mapM (items cfg) = some ms) :
    ∃ bs, Cargo.read fs path = some bs ∧ (declarations bs).isSome := by
  obtain ⟨src,rest,rfl,_,_,read⟩ := RustItems.rootFile fs path srcs graph
  refine ⟨src.content,read,?_⟩
  cases h : declarations src.content with
  | some => rfl
  | none => simp [List.mapM_cons,items,h] at parsed

-- Root syntax is necessary even if every external dependency can be
-- supplied. No host, observer, library or configuration can waive it.
theorem entry {catalog fs path flags env result}
    (ok : linked catalog fs path flags env = some result) :
    ∃ bs, Cargo.read fs path = some bs ∧ (declarations bs).isSome := by
  unfold linked at ok
  split at ok
  · rename_i r plain
    simp only [derive,Option.bind_eq_bind,Option.bind_eq_some_iff] at plain
    obtain ⟨_,_,_,_,_,graph,_,parsed,_⟩ := plain
    exact first graph parsed
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,graph,_,parsed,_⟩ := ok
    exact first graph parsed

theorem retain {original added : Files} {path : String} {bs other : Bytes}
    (selected : Cargo.read original path = some bs)
    (more : Cargo.read (original ++ added) path = some other) : bs = other := by
  unfold Cargo.read at selected more
  split at selected
  · rename_i key bytes eq
    rw [List.filter_append,eq] at more
    cases hx : (added.filter (·.1 == path)) with
    | nil => rw [hx] at more; exact Option.some.inj (selected.symm.trans more)
    | cons => rw [hx] at more; cases more
  · cases selected

end Independent.RustStatic

namespace Production.Standard.Final.Binding.PackageOps.Static
open Boundary Boundary.Contracts Provision
open Independent.Cargo.Inputs (Plan)
set_option autoImplicit false

-- Check one necessary input directly, without simulating the script,
-- host environment or resolver. The actual main file must come from
-- the pinned revision even in the presence of generated additions.
theorem requiredSyntax (sources : Origins) (host : Provisioning) (ops : Operations)
    (odin : Odin.Primitives) (mode : Deployment.Recipe)
    (w : Deployment.Workspace) (p : Plan)
    (ws : Deployment.workspace (encode Revision.sources) (Deployment.arguments mode) = some w)
    (chosen : inputs (kit host.baseline) (ops.abi (kit host.baseline)) w = some p)
    (proofs : ∃ o, Duties ⟨host,project (ScriptRule.restrictTo ops (covered sources)),odin⟩ o) :
    ∃ bs, External.bytesAt (encode Revision.sources) "rust/src/main.rs" = some bs ∧
      (Independent.RustStatic.declarations bs).isSome := by
  obtain ⟨c,_,entry,hit,derived⟩ := requiredProgram sources host ops odin mode w p ws chosen proofs
  obtain ⟨bs,original,syntaxOK⟩ := Independent.RustStatic.entry derived
  simp only [RustOps.resolve,Deployment.resolve,RustOps.accepted,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨c',⟨_,_,_,_,u,_,first,read,_,_,rfl⟩,_,_,rfl⟩ := hit
  have same := Independent.RustStatic.retain (added := u.additional)
    (original := encode Revision.sources) (path := u.entry) (bs := first) read original
  change u.entry = "rust/src/main.rs" at entry
  exact ⟨bs,by rw [← entry,← same]; exact read,syntaxOK⟩

end Production.Standard.Final.Binding.PackageOps.Static
