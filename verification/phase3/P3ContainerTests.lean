import P3Containers
import P3CalibrationCases
import P3PackageCases

namespace Production.Standard.Contracts.Containers.Tests
open PartC Authority Packages
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

def raw := include_str "fixtures/contract_rows/main.thor"

def select (text name : String) : Option Demand := do
  let input := Calibration.single text
  let [e] := input.entries | none
  let index ← page (context RequestTests.host input) e
  let decl ← index.declarations.lookup name
  let summary ← signature decl
  let [d] := summary.demands | none
  return d

structure Formals where
  name : String
  input : Shape
  kind : Kind
  target : Option (String × Shape)
  test : Option Condition
  deriving DecidableEq

def shape (text name : String) : Option Formals := (select text name).map fun d =>
  ⟨d.input.name,d.input.shape,d.clause.kind,
   d.destination.map (fun dst => (dst.name,dst.shape)),d.clause.test⟩

theorem slot : shape raw "put" = some ⟨"data",.flat,.take,
    some ("dst",.emptySlot),some ⟨"ok",true⟩⟩ := by decide +kernel
example : shape (substitute raw ".write(dst), " "") "put" = shape raw "put" := by decide +kernel
example : shape (substitute raw ".write(dst)" ".read(dst)") "put" = none := by decide +kernel
example : shape (substitute raw ".write(dst)" ".write(dst), .write(dst)") "put" = none := by decide +kernel
example : shape (substitute raw ".owns(dst, data) if ok" ".owns(dst, data) if !ok") "put" = none :=
  by decide +kernel
example : shape (substitute raw ".owns(dst, data)" ".owns(data, dst)") "put" = none := by decide +kernel
example : shape (substitute raw ".take(data) if ok" ".consume(data) if ok") "put" = none := by decide +kernel
example : shape (substitute raw ".owns(dst, data)" ".owns(dst, missing)") "put" = none := by decide +kernel
example : shape raw "push" = some ⟨"data",.flat,.take,
    some ("list",.list),some ⟨"ok",true⟩⟩ := by decide +kernel
example : shape raw "clear_rows" = some ⟨"rows",.rows,.drain,none,none⟩ := by decide +kernel
example : shape (substitute raw "[][]int" "[]int") "clear_rows" = none := by decide +kernel

-- The tested source spelling supplies the polarity, not a caller
-- hypothesis. No conclusion about the implementation of put is used.
theorem polarity {d} (selected : select raw "put" = some d) (b) : d.active b = b := by
  have h := slot
  rw [shape,selected] at h
  have eq : d.clause.test = some ⟨"ok",true⟩ := by simpa only [Option.map_some,
    Option.some.injEq] using
    (congrArg (fun x => x.map Formals.test) h)
  cases b <;> simp [Demand.active,eq]

theorem unsuccessful {d h w dst k after} (selected : select raw "put" = some d)
    (done : Insert d false h w dst k after) : h = k ∧ dst = after ∧ w.owns k.shared :=
  retained done (polarity selected false)

theorem successful {d h w dst k after} (selected : select raw "put" = some d)
    (done : Insert d true h w dst k after) :
    ¬w.owns k.shared ∧ ∃ row, after.items = dst.items ++ [row] ∧
      row.base = w.base ∧ row.owns k.shared :=
  (relayed done (polarity selected true)).2.2

theorem noSecondRelease {h w k rows} (contains : w ∈ rows) :
    ¬ Releases h (w::rows) k := by
  intro yes
  exact (List.pairwise_cons.mp (independent yes).2).1 w contains ⟨rfl,rfl⟩

theorem full {d b h w dst k after cap} (on : d.active b = true)
    (list : dst.path.shape = .list) (bound : dst.limit = some cap)
    (size : dst.items.length ≥ cap) : ¬Insert d b h w dst k after := by
  intro done
  have space := (relayed done on).1
  rw [Destination.room,list] at space
  exact (Nat.not_lt_of_ge size) (space cap bound)

end Production.Standard.Contracts.Containers.Tests
