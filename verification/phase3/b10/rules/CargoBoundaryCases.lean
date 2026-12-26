import CargoModel
import HandoffCases
namespace Production.Standard.Final.Binding.CargoPilot.Tests
open Boundary Boundary.Contracts Provision
open Independent.Cargo
set_option autoImplicit false

private def kit : Kit := ⟨("linux","amd64"),[],[],[]⟩
private def files (body : String) : Files :=
  [("rust/Cargo.toml",manifest "example" "2021" "src/main.rs"),
   ("rust/Cargo.lock",lock "example"),(".cargo/config.toml",[]),
   ("rust/build.rs",ascii "fn main() {}"),("rust/src/main.rs",ascii body)]
private def project (body : String) : Deployment.Workspace :=
  ⟨files body,Deployment.arguments .offline,manifest "example" "2021" "src/main.rs",
    lock "example",[],ascii "fn main() {}"⟩
private def product : Deployment.Expansion := ⟨"rust/src/main.rs",[],["--edition=2021"],[]⟩
private def nested : Crate := ⟨product.entry,files "fn main() {}",product.flags,[]⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

-- These use the production workspace loader and the two-phase resolver.
example (p : Rust.Primitives) (law : Rule p) :
    RustOps.resolve (Rust.language p) kit (files "fn main() {}") (Deployment.arguments .offline) =
      some nested :=
  resolve law kit _ _ (project "fn main() {}") product rfl rfl rfl rfl rfl .returnsUnit rfl

example (p : Rust.Primitives) (law : Rule p) :
    RustOps.resolve (Rust.language p) kit (files "fn main(){true}") (Deployment.arguments .offline) =
      none :=
  resolve law kit _ _ (project "fn main(){true}") product rfl rfl rfl rfl rfl .invalid rfl

example (p : Rust.Primitives) (law : Rule p) : normal p kit nested :=
  (law.unit kit nested rfl).2

-- Reload changes through the workspace reader so no failure is due
-- to a stale cached field remaining alongside the new file bytes.
private def prepared (fs : Files) (mode := Deployment.Recipe.offline) :=
  (Deployment.workspace fs (Deployment.arguments mode)).bind simple
private def replace (name : String) (value : Bytes) : Files :=
  (files "fn main() {}").map fun f => if f.1 == name then (name,value) else f

#guard (prepared (files "fn main() {}") .development).isNone
#guard (prepared (files "fn main() {}") .source).isSome
#guard (prepared (replace ".cargo/config.toml" (ascii "[build]"))).isNone
#guard (prepared (replace "rust/build.rs" (ascii "fn main(){true}"))).isNone
#guard (prepared (replace "rust/build.rs" (ascii "fn main(){return;}"))).isSome
#guard (prepared (replace "rust/Cargo.lock" (lock "other"))).isNone
#guard (prepared (replace "rust/Cargo.toml" (manifest "example" "2021" "missing.rs"))).isNone
#guard (prepared (("docs/guide.md",[]) :: files "fn main() {}")).isSome
#guard (prepared (("rust/src/lib.rs",[]) :: files "fn main() {}")).isNone
#guard (prepared (("rust/src/main.rs",[]) :: files "fn main() {}")).isNone
#guard (judgment {nested with flags := ["--edition=1999"]}).isNone
#guard (judgment {nested with root := "src/main.rs"}).isNone
#guard (judgment {nested with environment := [("FLAGS","ignored")]}).isNone

theorem notFlat (e : Imports) : ¬ Rule (Cases.flat e).rust := by
  intro r
  have bad := (r.unit kit nested rfl).1
  have slash : nested.root.contains '/' = true := by rw [String.contains_char_eq]; rfl
  simp [RustOps.accepted,Rust.language,Rust.elaborate,Cases.flat,slash] at bad

-- Additional input count and ordering are irrelevant. A partial rule
-- for neutral configurations still leaves other configurations uncovered.
private theorem onlyNeutral (k : Kit) (fs : Files) (args : List String) (cfg : Bytes)
    (found : (".cargo/config.toml",cfg) ∈ fs) (nonempty : cfg ≠ []) :
    RustOps.resolve (Rust.language model) k fs args = none := by
  have no (w : Deployment.Workspace) (hit : Deployment.workspace fs args = some w) :
      RustOps.prepare (Rust.language model) k w = none := by
    have loaded : External.bytesAt fs ".cargo/config.toml" = some w.config := by
      simp only [Deployment.workspace,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,_,_,_,_,_,_,_,config,_,_,rfl⟩ := hit
      exact config
    have different : w.config ≠ [] := by
      intro empty
      rw [empty] at loaded
      have member : (".cargo/config.toml",cfg) ∈ fs.filter (·.1 == ".cargo/config.toml") :=
        List.mem_filter.mpr ⟨found,rfl⟩
      unfold External.bytesAt at loaded
      split at loaded
      · rename_i eq
        rw [eq] at member
        simp only [List.mem_singleton,Prod.mk.injEq] at member
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at loaded
        exact nonempty (member.2.trans loaded.choose_spec.2)
      · contradiction
    rw [prepareModel]
    by_cases good : classify w.script = some .returnsUnit <;>
      simp [simple,good,different,guard,show (failure : Option Unit) = none from rfl]
  unfold RustOps.resolve Deployment.resolve
  cases h : Deployment.workspace fs args with
  | none => simp
  | some w => simp [no w h]

theorem pilotInsufficient (e : Imports) :
    ¬ ProductionStatement (documented {e with rust := model}) := by
  rintro ⟨_,all⟩
  obtain ⟨live,rest⟩ := all .offline
  obtain ⟨w,laws⟩ := live.consistent
  obtain ⟨u,_,res,_⟩ := (rest w laws).1.built _ (.inl rfl)
  have hit := res.1
  have cfg : (".cargo/config.toml",Revision.unit0.toUTF8.data.toList.map UInt8.toNat) ∈
      encode Revision.sources := .head _
  have nonempty : Revision.unit0.toUTF8.data.toList.map UInt8.toNat ≠ [] := by decide
  change Deployment.issue .offline (specifications (documented {e with rust := model}) .offline).resolve
    _ (encode Revision.sources) Native.buildArgs = some u at hit
  simp only [Deployment.issue,specifications,documented] at hit
  split at hit
  · split at hit
    · rw [onlyNeutral _ _ _ _ cfg nonempty] at hit
      contradiction
    · contradiction
  · contradiction

-- Exactly the proposed nonempty/universal handoff, even if independent
-- restrictions on the host and Odin are added later. They cannot supply a
-- missing Rust law. No inhabitant of the other two interfaces is presumed.
theorem moreRustNeeded (other : Provisioning → Odin.Primitives → Prop) :
    ¬ ((∃ e : Imports, other e.host e.odin ∧ Rule e.rust) ∧
        ∀ e : Imports, other e.host e.odin → Rule e.rust →
          ProductionStatement (documented e)) := by
  rintro ⟨⟨e,ok,_⟩,all⟩
  exact pilotInsufficient e (all {e with rust := model} ok consistent)

end Production.Standard.Final.Binding.CargoPilot.Tests
