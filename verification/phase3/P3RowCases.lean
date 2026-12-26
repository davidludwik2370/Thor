import P3RowTests
import P3RowEffects
import P3ContainerTests

namespace Production.Standard.Packages.RowExample
open PartC Authority Contracts Rows Containers
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def examine (text : String) : Option Page := do
  let i := Calibration.single text
  let [e] := i.entries | none
  page (context RequestTests.host i) e

def check (text : String) := examine text >>= review

def atName (name : String) : Option Procedure := do
  let ps ← procedures (← examine raw)
  ps.lookup name

def observe (name : String) : Option (List Cause × List (Option Bool × Nat)) := do
  let p ← atName name
  let paths ← exits p
  return (← audit p, paths.map fun (s : Rows.Path) => (s.value,s.log.length))

theorem writes : observe "put" = some ([],[(some false,0),(some true,1)]) :=
  by decide +kernel
theorem attempts : observe "push" = some ([],[(some false,1),(some true,1)]) :=
  by decide +kernel
theorem visits : observe "clear_rows" = some ([],[(none,1)]) := by decide +kernel

-- On any exit from a concrete procedure above, the actual actions
-- implement the transfer. No caller premise says the contract holds.
theorem put {p : Procedure} {d s h w} {dst : Destination}
    (found : atName "put" = some p) (declared : d ∈ p.obligations)
    (path : ∃ paths, exits p = some paths ∧ s ∈ paths)
    (take : d.clause.kind = .take) (target : d.destination = some dst.path)
    (whole : CanEnd h w) (room : dst.room)
    (separate : ∀ row ∈ dst.items, ¬sameAllocation row.base w.base) :
    ∃ k after, applyInsert h w dst (s.actions d.input.binder) = some (k,after) ∧
      Insert d (outcome s) h w dst k after := by
  have fact := writes
  simp [observe,found,Option.bind_eq_some_iff] at fact
  have clean : audit p = some [] := by
    obtain ⟨_,_,_,proof,eq,_⟩ := fact
    rw [proof,eq]
  exact Rows.insert (p := p) ⟨clean,declared,path⟩ take target whole (fun _ => room) separate

-- Both fixtures have the same annotated procedures. One main is
-- empty, the other uses all three helpers and a dynamic list.
example : check raw = some [] := by decide +kernel
example : check Containers.Tests.raw = some [] := by decide +kernel
example : refusal raw = none := by decide +kernel
example : refusal (substitute raw "dst^ = data" "") =
    some ⟨"check","contract-owns",("/p/main.thor",15,80),[]⟩ := by decide +kernel
example : refusal (substitute raw "return false" "return true") =
    some ⟨"check","contract-guard",("/p/main.thor",152,176),[]⟩ := by decide +kernel

def push (expr : String) := check (substitute raw "append(list, data) == 1" expr)
example : push "1 == append(list, data)" = some [] := by decide +kernel
example : push "!(0 == append(list, data))" = some [] := by decide +kernel
example : push "append(list, data) != 0" = some [] := by decide +kernel
-- A retry may follow a failed append but never a successful one.
example : push "append(list, data) == 1 || append(list, data) == 1" = some [] := by decide +kernel
example : push "append(list, data) == 1 && append(list, data) == 1" =
    some [transfer] := by decide +kernel
example : push "false && append(list, data) == 1" = some [] := by decide +kernel
example : push "true || append(list, data) == 1" = some [transfer] := by decide +kernel
example : push "append(list, data) == 2" = none := by decide +kernel
example : push "append(list, list) == 1" = none := by decide +kernel
example : push "append(data, list) == 1" = none := by decide +kernel

def branch (text : String) := check (substitute raw
  "if !keep { return false }\n    dst^ = data\n    return true" text)
example : branch "saved := !keep; if keep { dst^ = data }; return !saved" = some [] :=
  by decide +kernel
example : branch "if keep { dst^ = data } else { return false }; return keep" =
    some [] := by decide +kernel
example : branch "if keep { return false }; return false; dst^ = data" = some [] :=
  by decide +kernel
example : branch "if keep { dst^ = data; return true }" = none := by decide +kernel
example : branch "if keep { saved := keep }; return saved" = none := by decide +kernel
example : branch "dst^ = data; dst^ = data; return true" =
    some [⟨"check","contract-owns",("/p/main.thor",15,80),[]⟩] := by decide +kernel

def loop := "for row in rows { delete(row) }"
def tableCode (body : String) := substitute raw loop body
def consumeCode (body : String) := check (substitute (tableCode body) ".drain(rows)" ".consume(rows)")
example : check (tableCode "for r in rows { defer delete(r) }") = some [] := by decide +kernel
example : check (tableCode "for r in rows { delete(r); break }") = none := by decide +kernel
example : check (tableCode "for r in rows { delete(rows) }") = none := by decide +kernel
example : check (tableCode (loop ++ "; " ++ loop)) = some [missing] := by decide +kernel
example : check (tableCode (loop ++ "; delete(rows)")) = some [missing] := by decide +kernel
example : consumeCode ("defer delete(rows); " ++ loop) = some [] := by decide +kernel
example : consumeCode (loop ++ "; delete(rows)") = some [] := by decide +kernel
example : (consumeCode ("delete(rows); " ++ loop)).map List.length = some 1 := by decide +kernel
example : (consumeCode ("if true { defer delete(rows) }; " ++ loop)).map List.length =
    some 1 := by decide +kernel
example : (consumeCode loop).map List.length = some 1 := by decide +kernel
example : refusal (tableCode "for row in rows { break }") = none := by decide +kernel
example : refusal (substitute missed "main :: proc() {}" "main :: proc() { other() }") = none :=
  by decide +kernel

end Production.Standard.Packages.RowExample
