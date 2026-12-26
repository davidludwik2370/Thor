import P3ZipProofs
import P3PackageCases
import P3OwnerTests
import P3Stops

namespace Production.Standard.Packages.Columns
open PartC Flow
open Calibration (visit trial refusal)
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 95000000

def lines (values : List String) : List Effect :=
  values.map fun s => .io "stdout" (ThorFrontResolve.spelling s ++ [10])

def raw := include_str "fixtures/columns/main.thor"
def output := lines ["2","7","31","0","[0, 31, 42, 0]","99","0"]

theorem fresh : trial raw 240 720 = some output := by decide +kernel

def program (body : String) :=
  "package main\nimport * \"thor:basic\"\nmain :: proc() { " ++ body ++ " }\n"

def overlap := program ("a ~:= make([]int, 4); z := zip(x=a, y=a[1:]); " ++
  "z.x[1], z.y[0] = 11, 22; print(z.x[1]); print(z.y[0]); " ++
  "single := zip(x=a); print(len(single))")

theorem shared : trial overlap 200 400 = some (lines ["22","22","4"]) := by decide +kernel

def edit (lhs : String) := Tests.substitute raw "z.left[0] =" (lhs ++ " =")
def issue : Cause := ⟨"check","binding-slice",("/p/main.thor",235,245),[("/p/main.thor",101,102)]⟩
def errors (s : String) := (visit s).map fun g => g.code.flatMap fun f => f.2.errors

theorem columnDenied : errors (edit "z.right[0]") = some [issue] := by decide +kernel
theorem rowDenied : errors (edit "z[0].right") = some [issue] := by decide +kernel

-- The first column could supply a third element in its own right,
-- but the zip's length is two. Neither indexing form may use that row.
example : Stops.trap (Tests.substitute raw "z[0].left" "z[2].left") 240 720 =
    some (lines ["2"],("/p/main.thor",220,229),2) := by decide +kernel
example : Stops.trap (Tests.substitute raw "z.left[1]" "z.left[2]") 240 720 =
    some (output.take 5,("/p/main.thor",374,383),2) := by decide +kernel

def stale := program "x := make([]int, 2); z := zip(col=x); delete(x); print(z.col[0])"
def sites : List Site := [(43,118),(57,71),(52,53),(82,85),(73,74),(90,99),(107,115)].map
  (fun (a,b) => ("/p/main.thor",a,b))
theorem firstRead : Owned.path stale 140 330 = some sites := by decide +kernel

-- The pointer projection has no independent slice length. Rejecting a
-- malformed or unsupported shape here only delegates the source rule.
def outside := ["zip()", "zip(x)", "zip(a=x,a=x)", "zip(a=true)", "zip(a=x[0])"]
example : outside.all (fun call =>
    (visit (program ("x ~:= make([]int,1); z := " ++ call ++ "; print(len(z))"))).isNone) :=
  by decide +kernel
example : (visit (program "x ~:= make([]int,1); z := zip(a=x); print(len(z.a))")).isNone :=
  by decide +kernel
example : (visit (program "x ~:= make([]int,1); z := zip(a=x); print(z[0].b)")).isNone :=
  by decide +kernel

end Production.Standard.Packages.Columns
