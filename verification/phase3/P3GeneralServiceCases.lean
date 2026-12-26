import P3GeneralStage
import P3GeneralFormat
import P3GeneralExitCases

namespace Production.Standard.General.Services.Tests
open PartC Control Control.Cases Staging
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 30000000

def parsed (s : String) := Exact.text 999 .rational s.toList
def expanded (s : String) := Exact.literal 4 .rational s.toList

theorem numbers :
    parsed "-1.2(34)e2" = (.fraction (Rat.divInt (-12220) 99),true) ∧
    parsed ".(03)" = (.fraction (Rat.divInt 1 33),true) ∧
    parsed "+0za/-0B10" = (.fraction (-5),true) ∧
    parsed "0xF_F" = (.fraction 255,true) ∧
    parsed "0x_F" = (.fraction 0,false) ∧
    parsed "1.2()" = (.fraction 0,false) ∧
    parsed "1__5" = (.fraction 0,false) ∧
    parsed "2/0" = (.fraction 0,false) ∧
    expanded "001.2000e-2" = some (.fraction (Rat.divInt 3 250)) ∧
    expanded "1e-4" = none ∧ expanded "1e-300000000" = none ∧
    expanded "0e300000000" = some (.fraction 0) := by decide +kernel

def rendered (verb : Char) (prec : Option Nat) (num den : Int) :=
  (Formatting.exact {verb,precision := prec} 0 (.fraction (Rat.divInt num den))).map String.ofList

theorem decimals :
    rendered 'f' (some 2) (-1) 1000 = some "-0.00" ∧
    rendered 'f' (some 2) 125 1000 = some "0.12" ∧
    rendered 'f' (some 2) 135 1000 = some "0.14" ∧
    rendered '%' (some 2) 1 3 = some "33.33%" ∧
    rendered 'g' (some 6) 1 3 = some "0.333333" ∧
    rendered 'g' (some 2) 999 10 = some "1e+02" ∧
    rendered 'g' none 1 3 = none ∧
    rendered 'x' none 1 3 = none ∧ Formatting.width 255 (-1) = none ∧
    Formatting.width 255 256 = none ∧ Formatting.width 255 255 = some 255 := by decide +kernel

def textUse (mode : Formatting.LifetimeMode) : Code :=
  localCell 0 fun w =>
    let field : Formatting.Hole W := {
      value := get w mark
      snapshot := fun xs => one xs (fun x => sequence (emit 1) (values [x]))
      minWidth := sequence (set w 7) (mark 2)
      format := fun xs ys => one xs (fun x => one ys (fun y => emit (x+y)))
      cleanup := fun _ => emit 3 }
    sequence (set w 4)
      (Formatting.interpolate [Formatting.evaluate field,get w emit] (mark 8) mode
        (fun vs => one vs (fun v => emit (v+1))) (fun _ => emit 10))

theorem order :
    ok (textUse .transient) [4,1,2,6,3,7,8,9,10] ∧
    ¬ok (textUse .transient) [4,1,2,9,3,7,8,9,10] ∧
    ok (textUse .manual) [4,1,2,6,3,7,8,9] ∧
    ok (textUse .named) [4,1,2,6,3,7,8,9] ∧
    ok (Exact.replaceAll (Control.ordered [mark 1,mark 2]) (emit 4)
      (fun vs => one vs emit) (fun _ => mark 3)) [1,2,3,4,3] := by decide +kernel

def declared : Staging.Call := ⟨true,true,true,true,1,true,false,[.allocation]⟩
def ordinary : Staging.Call := {declared with pureFn := false,selfContained := true,effects := []}

theorem modes :
    schedule .required false true .optional declared = .retain ∧
    schedule .required true true .constant declared = .execute .value ∧
    schedule .normal true true .optional declared = .retain ∧
    schedule .normal false true .optional declared = .execute .value ∧
    schedule .normal false true .constant ordinary = .reject ∧
    schedule .aggressive true true .optional ordinary = .execute .value ∧
    schedule .aggressive false true .optional {ordinary with effects := [.allocation]} = .retain ∧
    schedule .aggressive false true .explicitValue {ordinary with effects := [.barrier]} = .reject ∧
    schedule .override true true .optional {ordinary with effects := [.barrier]} = .execute .value ∧
    schedule .override true true .explicitValue {declared with effects := [.io]} = .reject ∧
    schedule .normal false false .explicitValue {ordinary with inputsKnown := false} = .omit ∧
    schedule .normal false true .statement {ordinary with results := 0} = .execute .statement ∧
    (Staging.deliver .value .timeout).isNone ∧
    (Staging.deliver .value (.stopped (.returned []))).isNone ∧
    arms true [.maybe,.no,.yes,.maybe] = ([true,false,true,false],false) ∧
    Staging.select 0 [(.no,1),(.yes,2),(.maybe,3)] = some 2 ∧
    Staging.select 0 [(.maybe,1),(.yes,2)] = none := by decide +kernel

end Production.Standard.General.Services.Tests
