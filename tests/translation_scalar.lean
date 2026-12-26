import ThorScalarDriver

open ThorScalar ThorScalarExecution ThorScalarDelivery
namespace ScalarRegression

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def raw := ascii "package main\nquad :: fn(x: int) -> int {\n    result :> 4 * x\n    result\n}\nmain :: proc() {}\n"
def result := ascii "package main\nquad :: proc(x: int) -> int {\n    result := 4 * x\n    return result\n}\nmain :: proc() {}\n"
def f : File := ⟨ascii "main",ascii "quad",ascii "x",[⟨ascii "result",ascii "4",42⟩]⟩
def request : Request := ⟨false,[.noAssert,.speed],7,⟨fun _ => some [255],[7,2,7,7],[[0]]⟩⟩
def never : Fallback := fun _ _ => none

-- Concrete strings are independent of the shared printer.
example : build never request raw = some result := by decide +kernel
example : read .odin false result = some f := by decide +kernel
example : targetRun f (.invoke (BitVec.ofNat 32 1073741823)) = some (some (-4)) := by decide +kernel
example : targetRun f (.invoke (BitVec.ofNat 64 4611686018427387904)) = some (some 0) := by decide +kernel
example : targetRun f (.entry (w := 64)) = some none := by decide +kernel
example : run (w := 64) [] f.param f.steps = none := by decide +kernel

def lib := ascii "package calc\n@(export)\nrev :: fn(x: int) -> int {\n    a :> 2 - x\n    b :> 3 * a\n    b\n}\n"
def libF : File := ⟨ascii "calc",ascii "rev",ascii "x",
  [⟨ascii "a",ascii "2",45⟩,⟨ascii "b",ascii "3",42⟩]⟩
example : read .thor true lib = some libF := by decide +kernel
example : ThorScalarRust.execute false lib = none := by decide +kernel
example : targetRun libF (.invoke (BitVec.ofNat 64 7)) = some (some (-15)) := by decide +kernel
example : ThorScalarRust.execute true lib = some (ascii "package calc\n@(export)\nrev :: proc(x: int) -> int {\n    a := 2 - x\n    b := 3 * a\n    return b\n}\n") := by decide +kernel

-- These edits retain plausible capture offsets or typecheck in Odin, but
-- would give the wrong declaration, ABI, evaluation count or return value.
def rejects (body : String) :=
  read .odin false (ascii ("package main\nquad :: proc(x: int) -> int {\n" ++ body ++ "\n}\nmain :: proc() {}\n")) != some f
example : rejects "    result := 4 * x\n    return x" := by decide +kernel
example : rejects "    result := 4 + x\n    return result" := by decide +kernel
example : rejects "    result := 4 * x\n    other := 4 * result\n    return other" := by decide +kernel
example : rejects "    return x" := by decide +kernel
example : read .odin false raw = none := by decide +kernel
example : ThorScalarRust.execute false (raw ++ [0]) = none := by decide +kernel
example : ThorScalarRust.execute false (ascii "package main\nquad :: fn(x: int) -> int {\n    result := 4 * x\n    result\n}\nmain :: proc() {}\n") = none := by decide +kernel
example : ThorScalarRust.execute false (ascii "package main\nquad :: fn(x: int) -> int {\n    result :> 4 * a\n    result\n}\nmain :: proc() {}\n") = none := by decide +kernel

example : build never {request with flags := [.other]} raw = none := by decide +kernel
example : build never {request with object := true,flags := [.object]} lib = none := by decide +kernel
example : build never {request with flags := [.noEntry]} raw = none := by decide +kernel
def files := publish request.history request.file result
example : files 7 = some result := by decide +kernel
example : files 2 = none := by decide +kernel
example : files 4 = some [255] := by decide +kernel
example : consume request [.build,.path 7,.option .noAssert,.option .speed,.backend] files = none := by decide +kernel
example : consume request [.build,.path 7,.file,.option .speed,.option .noAssert,.backend] files = none := by decide +kernel
example : consume request [.build,.path 2,.file,.option .noAssert,.option .speed,.backend] files = none := by decide +kernel

-- No hypothesis concerning success of a frontend, cache or fallback.
example {w} (hw : 32 ≤ w) (W : Type) (fallback : Fallback) :
    ThorBoundary.Correct (source w W) (target w W) (build fallback) :=
  ordinary_build hw W fallback

open ThorScalarDriver
example : recognize ["-build-mode:obj","-out:example.o","-no-entry-point"] = some true := by decide +kernel
example : recognize ["-o:speed","-disable-assert","-no-bounds-check","-no-type-assert"] = some false := by decide +kernel
example : recognize ["-vet"] = none := by decide +kernel
example : recognize ["-out","-no-entry-point"] = none := by decide +kernel
example : recognize ["-build-mode:obj"] = none := by decide +kernel
example : start never request raw = some result := by decide +kernel
example {w} (hw : 32 ≤ w) (W : Type) (fallback : Fallback) :
    ThorBoundary.Correct (source w W) (target w W) (start fallback) :=
  production hw W fallback

end ScalarRegression
