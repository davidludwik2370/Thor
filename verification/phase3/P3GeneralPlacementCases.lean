import P3GeneralPlacement
import P3GeneralFoldCases

namespace Production.Standard.General.Source.Sequence.Fold.Placement.Tests
open PartC Staging.Publication.Tests
set_option autoImplicit false

-- A nested slice stays a logical input. A direct slice constant remains
-- forbidden, and a runtime result still requires fresh caller storage.
theorem child :
    Deliver (useAt (descend {} [.binding true,.argument true]) .forced ("darwin","arm64"))
      .backing reply empty empty (.operand image) :=
  .operand (by decide) rfl rfl actual (by intro bad; contradiction)

theorem placement (machine : Machine) :
    (useAt (descend {} [.binding true,.argument false]) .ordinary machine).need = .constant ∧
    (useAt (descend {} [.binding true,.argument false]) .ordinary machine).constant = false ∧
    (useAt (descend {} [.binding false,.argument true]) .ordinary machine).intermediate ∧
    (useAt (descend {} [.binding true]) .forced machine).constant ∧
    (useAt (descend {} [.binding false]) .forced machine).runtime ∧
    (useAt (descend {} [.binding false]) .ordinary machine).need = .optional :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem possible :
    (descend {} (arm [.maybe,.no] (some .yes))).reach = .maybe ∧
    (descend {} (arm [.no,.maybe,.yes] none)).reach = .no ∧
    (descend {} (arm [.no,.no] none)).reach = .yes ∧
    (descend {} [.branch .maybe true,.branch .no true,.marker]).reach = .no ∧
    (descend {} [.branch .yes false]).reach = .no := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {α : Type}

theorem query (decode cmd c r s) (off keep : Steps α) (next) :
    compile decode cmd c [.binding true,.unevaluated,.argument true] .forced r s off keep next =
      some off :=
  skipped decode cmd c [.binding true] [.argument true] .forced r s off keep next

theorem guarded (cmd : Argv.Command) (native : cmd.flags = []) (decode c r s)
    (off keep : Steps α) (next) :
    compile decode cmd c [.branch .maybe false] .ordinary r s off keep next = some keep ∧
    compile decode cmd c [.branch .maybe false] .forced r s off keep next =
      Static.compile (site c (profile cmd)
        {r with demand := ⟨.forced false,false,c.host⟩} s) true off keep (resume next) := by
  have yes : destination decode c.host cmd = some c.host := by simp [destination,native]
  unfold compile
  rw [yes]
  exact ⟨rfl,rfl⟩

theorem targets (cmd : Argv.Command) (decode : String → Option Machine) (host : Machine) :
    destination decode host {cmd with flags := ["-debug"]} = some host ∧
    destination decode host {cmd with flags := ["-target:linux_arm64"]} = decode "linux_arm64" ∧
    destination decode host {cmd with flags := ["-target:a","-target:b"]} = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem nativeFlags (cmd : Argv.Command) (decode : String → Option Machine) (host : Machine) :
    let atFlags := fun fs => destination decode host {cmd with flags := fs}
    atFlags ["--target:LiNuX_i386"] = decode "linux_i386" ∧
    atFlags ["-target=linux_i386"] = decode "linux_i386" ∧
    atFlags ["--target=linux_i386"] = decode "linux_i386" ∧
    atFlags ["-target:linux_i386", "--target=linux_i386"] = none ∧
    atFlags ["--target"] = none ∧ atFlags ["-target:"] = none ∧
    atFlags ["-target-features:abc", "-define:x=-target:foo"] = some host :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem marked (t : Machine) :
    (useAt (descend {} [.marker,.argument false]) .forced t).inside ⟨.required,false⟩ ∧
    (useAt (descend {} [.marker,.argument false]) .ordinary t).inside ⟨.normal,false⟩ = false ∧
    (useAt (descend {} [.marker,.argument false]) .ordinary t).inside ⟨.override,true⟩ :=
  ⟨rfl,rfl,rfl⟩

end Production.Standard.General.Source.Sequence.Fold.Placement.Tests


