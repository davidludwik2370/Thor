import P3GeneralApplication
import P3GeneralExitCases

namespace Production.Standard.General.Application.Tests
open PartC Control Control.Cases Names Linking
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def group : Entry := ⟨"functions",site 0,.external,[key 0,key 1]⟩
def counter : Entry := ⟨"var",site 2,.external,[key 2]⟩
def lib : Package :=
  ⟨"lib",site 3,[group,counter,⟨"secret",site 4,.fileOnly,[key 4]⟩]⟩

theorem opened :
    file [] [(lib,.all)] = some [("lib",.namespaceAt (site 3)),
      ("functions",.original group),("var",.original counter)] ∧
    file [] [(lib,.selected (some "_") "functions" ["var"])] =
      some [("functions",.original group),("var",.original counter)] ∧
    file [] [(lib,.selected none "secret" [])] = none ∧
    file [] [(lib,.selected none "absent" [])] = none ∧
    file [] [(lib,.selected none "var" ["var"])] = none ∧
    file [("var",.original group)] [(lib,.all)] = none ∧
    ¬enable .odin none false true ∧ ¬enable .thor (some false) true true ∧
    enable .migrated none false true := by decide +kernel

def oneOf (i n : Nat) : Eligible Nat := ⟨key i,i,n⟩
theorem overload :
    (Names.resolve [oneOf 1 4,oneOf 2 1]).map Eligible.data = some 2 ∧
    (Names.resolve [oneOf 2 1,oneOf 1 4]).map Eligible.data = some 2 ∧
    (Names.resolve [oneOf 1 1,oneOf 2 1]).isNone := by decide +kernel

def head : Head Ground :=
  ⟨key 7,false,"odin",[],[⟨.native "int",some ("sum",site 8)⟩,⟨.native "bool",none⟩]⟩

def recordType := Ground.aggregate "struct" [("sum",.native "int"),("v1",.native "bool")]

theorem naming :
    checkedQuery head.signature [] head.outputs recordType ∧
    ¬checkedQuery head.signature [.native "int"] head.outputs recordType ∧
    supply [.procedure head] none (.resultOf 0 []) = some recordType ∧
    complete [.procedure head] [(none,.resultOf 0 []),(none,.sliceOf (.parameter 1))] =
      some [.procedure head,.plain recordType,.plain (.slice recordType)] ∧
    complete [] [(none,.parameter 1),(some (.native "int"),.parameter 1)] = none ∧
    supply [] (some (.native "int")) (.resultOf 99 []) = some (.native "int") :=
  by
    refine ⟨⟨rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
    intro h
    have eq := h.1
    change ([] : List Ground) = [.native "int"] at eq
    cases eq

def inlineDefault : Inline := ⟨site 12,[site 3],[site 3],[]⟩

theorem defaults :
    callback none true inlineDefault some = some (site 12) ∧
    callback none false inlineDefault some = none ∧
    callback none true {inlineDefault with inputBinders := []} some = none ∧
    callback none true {inlineDefault with capturesRuntime := [site 9]} some = none ∧
    callback (some (none : Option Site)) true inlineDefault (fun x => some (some x)) =
      some none := by decide +kernel

def origin : Origin :=
  ⟨site 9,"f(y = tick(2), x = tick(1))",[(1,"tick(2)"),(0,"tick(1)")]⟩

theorem metadata :
    capture origin 2 (.argument 0) = some (.expression "tick(1)") ∧
    capture origin 2 (.argument 1) = some (.expression "tick(2)") ∧
    capture origin 3 (.argument 2) = some (.expression "") ∧
    capture origin 2 (.argument 2) = none ∧
    capture origin 2 .call = some (.expression origin.canonical) ∧
    capture origin 2 .location = some (.location (site 9)) ∧
    allowed 2 true false [("xtext",.argument 0),("at",.location)] [1,0] ∧
    ¬allowed 2 true false [("xtext",.argument 0)] [0,1,2] ∧
    ¬allowed 2 true false [("xtext",.argument 2)] [0,1] ∧
    ¬allowed 2 true true [("xtext",.call)] [0,1] ∧
    ¬allowed 2 false false [("xtext",.call)] [0,1] := by decide +kernel

def swapped : Code :=
  applyTo [([1],mark 2),([0],mark 1)] 3 [(2,7)] (fun args => Control.ordered (args.map emit))
theorem placement :
    ok swapped [2,1,1,2,7] ∧ ¬ok swapped [1,2,1,2,7] ∧
    reorder [[2,0],[1]] [[11,12],[13]] 3 [] = some [12,13,11] ∧
    reorder [[0],[0]] [[11],[12]] 2 [] = none ∧
    reorder [[0],[2]] [[11],[12]] 2 [] = none ∧
    reorder [[0,1]] [[11]] 2 [] = none := by decide +kernel

end Production.Standard.General.Application.Tests

