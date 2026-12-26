import P3GeneralPackCases

namespace Production.Standard.General.Reference.Surface
open PartC
open Resolved.Core (Expr)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 70000000

theorem afterUse (p : Site) (key : Callee) (value action : Expr) :
    textLifetime p key value action true =
      .local [key] value (.ensure action (.primitive p .release [.name key])) ∧
    textLifetime p key value action false = .local [key] value action := ⟨rfl,rfl⟩

namespace Tests
open Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)

def call_field : Files := [("main.thor",include_str "fixtures/call-field/main.thor")]
def field_order : Files := [("main.thor",include_str "fixtures/field-order/main.thor")]
def field_owned : Files := [("main.thor",include_str "fixtures/field-owned/main.thor")]
def field_type : Files := [("main.thor",include_str "fixtures/field-type/main.thor")]
def field_lazy : Files := [("main.thor",include_str "fixtures/field-lazy/main.thor")]
def field_alias : Files := [("main.thor",include_str "fixtures/field-alias/main.thor")]
def field_exit : Files := [("main.thor",include_str "fixtures/field-exit/main.thor")]
def field_double : Files := [("main.thor",include_str "fixtures/field-double/main.thor")]
def field_native : Files := [("main.thor",include_str "fixtures/field-native/main.thor")]

theorem fieldCommands :
    Obligations call_field (printed ["total: 6"]) ∧
    Obligations field_order (printed ["11","4","20","{0011} 0x14 true!","5","6","5-6"]) ∧
    Obligations field_owned (printed ["3","n=1","3","n=2","result=9","twice 14"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem fieldLifetime :
    Obligations field_type (printed ["\"Liv\" 4C 69 76 bool +0035 1,000","{Liv}",""]) ∧
    Obligations field_lazy (printed ["7","9","0007 9"]) ∧
    Obligations field_alias (printed ["2","input \"42\"","true","42"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

theorem fieldComposition :
    Obligations field_exit (printed ["i = 1","i = 2","2","i = 1","i = 2","i = 3","0"]) ∧
    Obligations field_double (printed ["0008","9"]) ∧
    Obligations field_native (printed ["line\nλ |--λa---| 0x20"]) := by
  refine ⟨fromFiles (n := 1200) ?_ ?_ ?_,fromFiles (n := 1200) ?_ ?_ ?_,
    fromFiles (n := 1200) ?_ ?_ ?_⟩ <;> decide +kernel

-- All checks below use the independent flow machine. The invalid read
-- has no native execution. Preserve the exact sites of allocation,
-- release and use for the memory verdict.
def aliasBody := "y := f\"{21*2}\"; a := y; delete(y); "
def afterDrop := withBody (aliasBody ++ "fmt.println(a)")
-- The trace includes both local slots. delete(y) loads the header
-- before releasing its payload, and printing reads a before its bytes.
def locations : List Site := [
  ("/p/main.thor",57,66), ("/p/main.thor",52,53), ("/p/main.thor",73,74),
  ("/p/main.thor",68,69), ("/p/main.thor",76,85), ("/p/main.thor",76,85),
  ("/p/main.thor",99,100), ("/p/main.thor",87,101)]

theorem aliasRead :
    ∃ m : Main, openMain afterDrop = some m ∧
      Vetting.Failure (Flow.memory m.project.machine) locations ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine) := by
  have bad : (openMain afterDrop).bind (fun m => Flow.violation 1000 (start m) []) =
      some locations := by decide +kernel
  obtain ⟨m,built,path⟩ := Option.bind_eq_some_iff.mp bad
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered path
  exact ⟨m,built,failAt,fun ok => Vetting.incompatible ok failAt⟩

theorem headerRead :
    Obligations (withBody (aliasBody ++ "fmt.println(len(a))")) (printed ["2"]) := by
  apply fromFiles (n := 1200) <;> decide +kernel

theorem wrongField :
    (openMain (withBody "fmt.println(f\"{true:x}\")")).isSome = false ∧
    (openMain (withBody "fmt.println(f\"{6:{false}}\")")).isSome = false ∧
    (openMain (withBody "fmt.println(f\"{3:^05d}\")")).isSome = false ∧
    execution field_order ≠ some (printed ["4","11","20","{0011} 0x14 true!","5","6","5-6"]) ∧
    execution field_exit ≠ some (printed ["i = 1","2","i = 1","i = 2","i = 3","0"]) := by
  decide +kernel

end Tests
end Production.Standard.General.Reference.Surface
