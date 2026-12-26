import ThorLink
import ThorParallel
open ThorSemantics ThorLibrary

namespace LibraryExamples
open ThorParallel
example : workers 0 (-1) 4 true false true = none := by decide +kernel
example : workers 0 4 4 true false true = some 0 := by decide +kernel
example : workers 9 0 (-1) true false true = some 1 := by decide +kernel
example : workers 9 0 8 true false true = some 8 := by decide +kernel
example : workers 9 12 4 true false true = some 9 := by decide +kernel
example : workers 9 4 4 true true true = some 1 := by decide +kernel
example : workers 9 4 4 false false true = some 1 := by decide +kernel
example : workers 9 4 4 true false false = some 1 := by decide +kernel
example : [0,1,2,3].map (cut 11 3) = [0,4,8,11] := by decide +kernel
example : [0,1,2].map (localRun true (· == 1)) = [true,false,true] := by decide +kernel
example : [0,1,2].map (joined false (fun _ => true)) = [false,false,false] := by decide +kernel
def deps : List Dep :=
  [⟨"core:fmt","",14,[("print",15)]⟩,
   ⟨"core:os","",0,[]⟩,⟨"core:strings","*",0,[]⟩]
example : resolves deps 1 "has_prefix" "core:strings" := by decide +kernel
example : resolves deps 0 "has_prefix" "core:strings" = false := by decide +kernel
example : resolves deps 0 "println" "core:fmt" = false := by decide +kernel
example : resolves (deps ++ deps) 0 "print" "core:fmt" = false := by decide +kernel

def logValue (n : Nat) (x : α) : Action α := ThorSemantics.bind (mark n) fun _ => done x
def fall : Fallback :=
  ⟨5,["a",",","_",",","b"],":>",["probe","(",")"],[some ["left"],none,some ["right"]],false⟩
def value (xs : Words) : Action Int :=
  if xs == ["left"] then logValue 2 5 else if xs == ["right"] then logValue 3 8 else stop .invalid
def useValues (lhs : Words) (xs : List Int) : Cmd :=
  if lhs == ["a",",","_",",","b",":="] then mark (if xs == [5,8] then 4 else 9)
  else stop .rejected
example : fall.run (fun _ => logValue 1 (some [5,6,8])) value useValues true {} =
    (.ok (),{trace:=[1,4]}) := by rfl
example : fall.run (fun _ => logValue 1 none) value useValues true {} =
    (.ok (),{trace:=[1,2,3,4]}) := by rfl
example : fall.run (fun _ => stop .trap) value useValues true {} =
    (.error .trap,{}) := by rfl

def highOp : High := ⟨0,6,"a","n",[],[],[]⟩
def highAt (n : Int) : Action Unit :=
  seq (allocate 7 [9,8,7]) (highOp.run (fun _ => 7) (fun _ => logValue 11 n)
    (fun _ v _ => mark v.size) true)
example : (highAt (-1) {}).2.trace = [11,2] := by rfl
example : (highAt 3 {}).2.trace = [11,3] := by rfl
example : (highAt 4 {}).1 = .error .trap := by rfl
example : (highAt (-4) {}).1 = .error .trap := by rfl

def row : RangeMap := ⟨0,0,"q",2,5,"*","q",[],[]⟩
def square (xs : Words) : Action Int :=
  match xs with
  | ["2","*","2"] => logValue 2 4
  | ["3","*","3"] => logValue 3 9
  | ["4","*","4"] => logValue 4 16
  | _ => stop .invalid
example : (row.run true 1 square {}).2.trace = [2,3,4] := by decide +kernel
example : (row.run true 1 square {}).2.cells = [(0,[4,9,16])] := by decide +kernel
example : (({row with hi:=2}).run true 1 square {}).2.cells = [(0,[])] := by decide +kernel

def fmt : Format := ⟨1,2,"s",[⟨"a","left",false,some 0⟩,⟨"b","right",false,some 1⟩],"c"⟩
example : fmt.valid := by decide +kernel
example : ({fmt with fields:=fmt.fields.reverse}).valid = false := by decide +kernel
def formatResult := fmt.run value (fun literals values =>
  if literals == ["a","b","c"] then logValue 4 values else stop .invalid) 2 true {}
example : formatResult.2.trace = [2,3,4] := by decide +kernel
example : formatResult.2.cells = [(0,[5,8])] := by decide +kernel
end LibraryExamples

namespace LibraryExamples
def selected : List Piece := [.native ["("],.member 1 "core:strings" "has_prefix",.native [")"]]
example : selected.map (Piece.resolve deps true) =
    [some ["("],some ["core:strings",".","has_prefix"],some [")"]] := by decide +kernel
example : selected.map (Piece.resolve deps false) =
    selected.map (Piece.resolve deps true) := by decide +kernel
example : (ThorFlow.Guard.both (.atom ["true"])
    (.imported [.member 0 "core:strings" "has_prefix"])).importsValid deps none = false :=
  by decide +kernel
example : (Piece.sorted 0 2 ["xs"]).valid [⟨"thor:basic","*",0,[]⟩] (some 3) = false :=
  by decide +kernel
end LibraryExamples

namespace Qualified
def explicitPkg : List Dep := [⟨"thor:basic","ops",0,[]⟩]
def call : Piece := .qualifiedSorted "ops" 1 ["data"]
example : call.valid explicitPkg (some 1) := by decide +kernel
example : call.resolve explicitPkg true = some call.key := by decide +kernel
example : call.valid (explicitPkg ++ explicitPkg) (some 1) = false := by decide +kernel
example : call.valid [⟨"core:fmt","ops",0,[]⟩] (some 1) = false := by decide +kernel
example : call.valid explicitPkg (some 2) = false := by decide +kernel
example : (Piece.qualifiedSorted "basic" 1 []).valid [⟨"thor:basic","_",5,[("sorted",7)]⟩] (some 1)
    = false := by decide +kernel
end Qualified
