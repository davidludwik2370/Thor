import RustStaticBoundary
import RustBuildReview
import HandoffCases

namespace Production.Standard.Final.Binding.PackageOps.Static
open Boundary Boundary.Contracts Provision
set_option autoImplicit false

private def sample : Crate :=
  ⟨"a/b.rs",[("a/b.rs",Independent.Cargo.ascii "fn main(){}")],
    ["--crate-name","b","--edition=2021","--crate-type=bin","-C","opt-level=3"],[]⟩

private def code : Independent.RustStatic.Program := [⟨⟨[],"main"⟩,.unit,.unit,.value⟩]

private theorem key {r : Option Independent.RustStatic.Result} {p : Independent.RustStatic.Program} (h : r.bind Except.toOption = some p) : r = some (.ok p) := by
  rcases r with _|(_|_) <;> simp [Except.toOption] at h ⊢
  exact h

private theorem required (sources : Origins) (k : Kit) (p : Rust.Primitives)
    (view : p.Body → Option Independent.RustStatic.Program) (law : Rule sources p view) :
    ∃ b, p.typecheck k (.binary sample) = some b ∧ view b = some code := by
  have yes : derive sources k sample = some (.ok code) := by
    unfold derive
    apply Independent.RustStatic.plain
    have cfg : Independent.RustStatic.options sample.flags = some [] := by
      simp only [sample,Independent.RustStatic.options,Independent.CrateInputs.decode,
        Independent.CrateInputs.parse,Independent.CrateInputs.option,
        Independent.CrateInputs.externName,String.contains_char_eq]
      rfl
    unfold Independent.RustStatic.derive
    rw [cfg]
    apply key
    decide +kernel
  exact law k sample _ yes

-- Both tests use the actual countermodels from the preceding audits.
-- The input path, flags and body matter even when the catalog is empty.
theorem noFlat (sources : Origins) (k : Kit) (e : Imports)
    (view : (Cases.flat e).rust.Body → Option Independent.RustStatic.Program) :
    ¬ Rule sources (Cases.flat e).rust view := by
  intro law
  obtain ⟨_,hit,_⟩ := required sources k _ view law
  simp [Cases.flat,show sample.root.contains '/' = true by rw [String.contains_char_eq]; rfl] at hit

theorem noRefusal (sources : Origins) (k : Kit) (ops : Operations)
    (view : (project (ScriptRule.changeApplication ops)).Body → Option Independent.RustStatic.Program) :
    ¬ Rule sources (project (ScriptRule.changeApplication ops)) view := by
  intro law
  obtain ⟨_,hit,_⟩ := required sources k _ view law
  simp [project,ScriptRule.changeApplication,ScriptRule.restrictTo,show sample.flags.length > 1 by decide] at hit

-- A correct static answer need not imply a single instruction.
theorem noStep (sources : Origins) (k : Kit) (u : Crate) (fs a x) :
    RustOps.execution (Rust.language (staticOnly sources)) k u fs a x = none := by
  have bad (obj : Rust.Typed (staticOnly sources)) (s : Unit) :
      ¬ (Rust.machine (staticOnly sources) obj).Defined s := by
    intro defined
    obtain ⟨_,_,no,_⟩ := (defined s .initial).1
    exact no
  unfold RustOps.execution
  cases h : (Rust.language (staticOnly sources)).elaborate k (.binary u) with
  | none => rfl
  | some obj =>
    cases l : (Rust.language (staticOnly sources)).load obj (.application fs a x) with
    | none => simp [l]
    | some s =>
      have impossible := bad obj s
      simp only [l,Option.bind_eq_bind,Option.bind_some]
      exact dite_eq_right (fun hx => impossible hx.1)

theorem insufficient (sources : Origins) (host : Provisioning) (odin : Odin.Primitives) :
    ¬ ∃ o, Duties ⟨host,staticOnly sources,odin⟩ o := by
  intro h
  obtain ⟨_,all⟩ := (exactSlots _).mp h
  obtain ⟨a,fs,args,u,x,t,_,_,ran⟩ := (all .source).1.rust
  change RustOps.execution (Rust.language (staticOnly sources)) _ u fs a x = some t at ran
  rw [noStep] at ran
  cases ran

end Production.Standard.Final.Binding.PackageOps.Static
