import OdinInstallation

namespace Production.Standard.Final.Binding.OdinReview.Tests
open Boundary Boundary.Contracts Boundary.OdinOps Provision Provision.Process
set_option autoImplicit false

#guard requested ["build","pkg"] == some .image
#guard requested ["build","a.odin","-file","-out:a path","-build-mode:exe"] == some .image
#guard requested ["build","pkg","-collection:lib:dir","-define:FOO=42"] == some .image
#guard requested ["build","pkg","-build-mode:obj","-o:speed","-disable-assert",
  "-no-bounds-check"] == some .object
#guard requested ["build","pkg","-use-separate-modules","-build-mode:object"] == some .object
#guard requested ["build","pkg","-build-mode:obj","-use-single-module"] == some .object
#guard requested ["build","pkg","-out:-build-mode:obj"] == some .image
#guard requested ["build","pkg","-build-mode:exe","-build-mode:obj"] == none
#guard requested ["build","pkg","-build-mode:obj","-build-mode:obj"] == none
#guard requested ["build","pkg","-build-mode:test"] == none
#guard requested ["build","pkg","-build-mode:dll"] == none
#guard requested ["build","pkg","-no-entry-point"] == none
#guard requested ["build","pkg","-target:other"] == none
#guard requested ["build","pkg","-out:"] == none
#guard requested ["build","pkg","--","-build-mode:exe"] == none
#guard requested ["build","-file"] == none
#guard requested ["build",""] == none
#guard requested ["build"] == none
#guard requested ["check","pkg"] == none
#guard requested ["doc","pkg"] == none
#guard requested ["run","pkg"] == none

#guard permits (some "build") (.executable "out")
#guard permits (some "build") (.otherFile "out")
#guard !permits (some "build") (.otherFile "")
#guard !permits (some "doc") (.executable "out")
#guard conforms .image (.executable "out.o")
#guard !conforms .image (.otherFile "out")
#guard !conforms .object (.executable "out")
#guard conforms .object (.otherFile "out")
#guard !conforms .image .checkOnly
#guard !conforms .object .checkOnly
#guard conforms .image .linkError
#guard conforms .object .linkError

private def good : Driver.Return :=
  {status := .exit 0, output := some ⟨"out",⟨1,[2]⟩⟩}
#guard observed good == some (some "out")
#guard observed {good with status := .exit 1} == none
#guard observed {good with output := none} == some none
#guard responds .unavailable none
#guard !responds .normal none
#guard responds .normal (some good)
#guard !responds .interrupted (some good)
#guard responds .normal (some {good with status := .exit 1,output := none})
#guard responds .interrupted (some {good with timedOut := true,output := none})
#guard !responds .normal (some {good with timedOut := true,output := none})
#guard !responds .interrupted (some {good with oversized := true})
#guard responds .interrupted (some {good with oversized := true,output := none})

theorem indistinguishable (code : Program) :
    receipt (.accepted code (.otherFile "out")) = receipt (.accepted code (.executable "out")) ∧
      conforms .image (.otherFile "out") ≠ conforms .image (.executable "out") := by
  exact ⟨rfl,Bool.false_ne_true⟩

theorem unaffected (j : Job) (choose : Job → Bool) (skip : choose j = false)
    (o : Odin.Primitives) (disk) :
    ThorShipReads.run disk (request (change o choose) j) =
      ThorShipReads.run disk (request o j) := by
  rw [requestMap]
  cases ThorShipReads.run disk (request o j) with
  | none => rfl
  | some r =>
    obtain ⟨d,s,rpt⟩ := r
    cases d with
    | rejected => rfl
    | accepted code out => cases out <;> simp [reviseRequest,revise,rename,skip]

end Production.Standard.Final.Binding.OdinReview.Tests
