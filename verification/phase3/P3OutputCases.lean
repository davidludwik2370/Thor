import P3OutputAccount
import P3PatchCases

namespace Production.Delivery.Child.Output.Tests
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
open PatchTests
open Routing.Tests
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

def result (text : String) (ok := false) (flags := false) :=
  decode (spelling text) ok flags
def info (doc : Json) := (doc.field "information").text
def read (text : String) := rows (result text)
def fatal (msg : String) : Row := ⟨"error",none,none,[msg]⟩
def clash := "duplicate symbol x::y:proc()"
def conflict := r#"{"errors":[{"type":"error","msgs":["duplicate symbol x::y:proc()"]}]}"#
def source := r#"{"errors":[{"type":"error","pos":{"file":"src.odin"}}]}"#
def progress := "compiling\n" ++ conflict ++ source ++ "done\n"
def warning := r#"{"type":"warning","pos":{"file":"log"},"msgs":["old"]}"#

theorem ordinary : rows (result "   \t hello\n" true false) =
    [⟨"warning",none,none,["hello"]⟩] := by decide +kernel
example : info (result "" true true) = none := by decide +kernel
example : rows (result "verbose" true true) = [] := by decide +kernel
example : info (result "verbose \n" true true) = some "verbose \n" := by decide +kernel
example : read "  oops　" = [fatal "oops"] := by decide +kernel
example : read " \n" = [fatal ""] := by decide +kernel
example : read r#"{"errors":{}}"# = [fatal r#"{"errors":{}}"#] := by decide +kernel
example : read r#"{"errors":[]}"# = [] := by decide +kernel
example : read ("link" ++ r#"{"errors":[]}"#) = [fatal "link"] := by decide +kernel
example : info (result r#" {"errors":[],"information":"note"} "#) = some "note" := by decide +kernel
example : info (result r#"x{"errors":[],"information":"note"} "# true) = some "x " := by decide +kernel
example : info (result r#"{"outer":{"errors":[]}}"# true) = some r#"{"outer":}"# := by decide +kernel
example : info (result (r#"{{{"errors":[]}"# ++ "  !") true) = some "{{  !" := by decide +kernel
example : info (result progress) = some "compiling\ndone\n" := by decide +kernel

theorem locatedCollision : read progress = [fatal clash,⟨"error",some "src.odin",none,[]⟩] ∧
    collision (read progress) = false := by decide +kernel
example : collision (read (conflict ++ r#"{"errors":["# ++ warning ++ "]}")) := by decide +kernel
example : collision (read (conflict ++ r#"{"errors":[{"type":"error","pos":{"file":""}}]}"#)) =
    false := by decide +kernel
example : collision (read r#"{"errors":[{"msgs":[42,"duplicate symbol x::y:proc()"]}]}"#) :=
  by decide +kernel
example : read r#"{"errors":[{"type":"warning","type":"error","msgs":["}\n{\""]}]}"# =
    [fatal "}\n{\""] := by decide +kernel
example : read r#"{"errors":[0],"errors":[false,{"type":"error"}]}"# =
    [⟨"",none,none,[]⟩,⟨"error",none,none,[]⟩] := by decide +kernel

theorem unicode : read r#"{"errors":[{"type":"error","msgs":["λ\uD83D\uDD39\/\t"]}]}"# =
    [fatal "λ🔹/\t"] := by decide +kernel
example : info (result (r#"{"errors":["\uDC00"]}"# ++ conflict)) =
    some r#"{"errors":["\uDC00"]}"# := by decide +kernel

def broken := spelling r#"{"errors":[""# ++ [240,141,140,128] ++ spelling r#""]}"#
theorem recovered : info (decode (broken ++ spelling source) false false) =
    some r#"{"errors":["����"]}"# ∧
    rows (decode (broken ++ spelling source) false false) = read source := by decide +kernel
example : rows (decode [240,159,148] false false) = [fatal "�"] := by decide +kernel

def unusedRow (offset messages : String) :=
  r#"{"errors":[{"type":"error","pos":{"file":"out","offset":"# ++ offset ++
  r#"},"msgs":["# ++ messages ++ "]}]}"
def x := r#""'x' declared but not used""#
def rewrite (text : String) := applyTo (fromText plain 10) localX (read text)

theorem correct : read (unusedRow "10" x) = [diagnostic 10] ∧
    (rewrite (unusedRow "10" x)).isSome := by decide +kernel
example : rewrite (unusedRow "10" ("false," ++ x)) = none := by decide +kernel
example : rewrite (unusedRow "10" x ++ source) = none := by decide +kernel
example : rewrite (unusedRow "1e1" x) = none := by decide +kernel
example : rewrite (unusedRow "10.0" x) = none := by decide +kernel
example : rewrite (unusedRow "\"10\"" x) = none := by decide +kernel
example : (read (unusedRow "-0" x)).head?.bind Row.offset = none := by decide +kernel
example : (read (unusedRow "18446744073709551615" x)).head?.bind Row.offset =
    some (2^64-1) := by decide +kernel
example : (read (unusedRow "18446744073709551616" x)).head?.bind Row.offset = none := by decide +kernel

theorem retry : choose false (command "build" []) {status := .exit 1, stderr := spelling conflict}
    (read conflict) = .modules := by decide +kernel
example : Child.rows (command "build" ["-show-timings"]) {status := .exit 0, stderr := [65]} = [] :=
  by decide +kernel

end Production.Delivery.Child.Output.Tests
