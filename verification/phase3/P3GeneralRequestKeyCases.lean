import P3GeneralRequestKey

namespace Production.Standard.General.Requests.Tests
open PartC Source.Sequence.Fold
set_option autoImplicit false

def flags := ["-debug","-define:WIDTH=32","-no-bounds-check","-disable-assert","-target:linux_i386"]
def build : Argv.Command :=
  ⟨.build,".",[⟨"--comptime",some "required"⟩],flags,[]⟩
def run : Argv.Command :=
  {build with
    action := .run, arguments := ["--apply","-define:WIDTH=17"],
    options := ⟨"--no-cache",none⟩ :: build.options}
def vet : Argv.Command :=
  {build with action := .vet, options := build.options ++ [⟨"--unverified=error",none⟩]}

theorem parse :
    Argv.parse (["run","--no-cache","--comptime=required"] ++ flags ++
      ["--","--apply","-define:WIDTH=17"]) = some run ∧
    Argv.parse (["vet","--comptime","required"] ++ flags ++ ["--unverified=error"]) = some vet := by
  decide +kernel

theorem agree (i : Origins.Prepared) :
    Same {i with command := run} {i with command := build} ∧
    Same {i with command := build} {i with command := vet} := by
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem retained :
    (project run).comptime = "required" ∧ (profile (project vet)).debug = true ∧
    (project run).flags = flags ∧
    (project vet).flags.filterMap Placement.targetName = ["linux_i386"] ∧
    (project {run with options := [⟨"--cache-dir",some "--apply"⟩]}).options = [] := by
  decide

theorem different :
    project {vet with flags := flags.reverse} ≠ project run ∧
    project {vet with flags := flags.drop 1} ≠ project run ∧
    project {vet with flags := flags ++ ["-define:WIDTH=64"]} ≠ project run ∧
    project {vet with options := [⟨"--comptime",some "normal"⟩]} ≠ project run ∧
    project {vet with options := [⟨"--fn-safety",some "off"⟩]} ≠ project run ∧
    project {vet with entry := "other"} ≠ project run := by decide

theorem separate :
    executable {vet with options := [⟨"--apply",none⟩]} = false ∧
    executable {vet with options := [⟨"--ask",none⟩]} = false ∧
    executable {build with action := .test} = false ∧
    executable {build with flags := ["-build-mode:test"]} = false ∧
    executable {run with flags := ["--build-mode=dll"]} = false ∧
    executable {run with options := [⟨"--cache-dir",some "--apply"⟩]} = true := by decide

theorem snapshots (i j : Origins.Prepared) (h : i.entries ≠ j.entries) : ¬Same i j := by
  intro eq
  have kept := congrArg Origins.Prepared.entries eq.2.2
  exact h kept

end Production.Standard.General.Requests.Tests
