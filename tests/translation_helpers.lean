import ThorHelperProgram

/- 8.10. Deliberate changes to individual operations must be observable.
   Distinguish activation, exit and nontermination in the effect trace. -/
namespace HelperTests
open ThorHelperEffects ThorHelperText ThorHelperFormat
open ThorHelperCollect (Loop)
open ThorHelperWorkers (Request dispatch bank)
open ThorHelperCode (Runtime localSchedule)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

abbrev Trace := List Nat
def field : Hole Trace Nat Nat :=
  ⟨fun w => .ok (w++[1]) 42,
   fun a w => .ok (w++[2]) (a+w.length),
   fun w => .ok (w++[3]) 4,100,91,
   fun v w => .ok (w++[4]) ⟨[],(toString v).toList,[]⟩,
   {align:=.center,fill:='.'},fun _ w => w++[5]⟩
def fieldRun (f : Hole Trace Nat Nat) :=
  push (([Part.literal "A".toList,.field f,.field field].map emit).map run) [] []

example : fieldRun field = .ok [1,2,3,4,5,1,2,3,4,5] "A.43..48.".toList := by decide +kernel
example : fieldRun {field with width := fun w => .ok (w++[3]) (-1)} =
    .leave 91 [1,2,3,5] := by decide +kernel
example : fieldRun {field with capture := fun _ w => .leave 7 w} =
    .leave 7 [1] := by decide +kernel
example : fieldRun {field with render := fun _ w => .diverge w} =
    .diverge [1,2,3] := by decide +kernel
example : fieldRun {field with width := fun w => .leave 99 (w++[3])} =
    .leave 99 [1,2,3,5] := by decide +kernel
example : fieldRun {field with capture := fun a w => .ok (w++[2]) a} ≠ fieldRun field := by decide +kernel
example : fieldRun {field with release := fun _ w => w} ≠ fieldRun field := by decide +kernel
example : fieldRun {field with value := fun w => .ok (w++[1,1]) 42} ≠ fieldRun field := by decide +kernel
example : fieldRun {field with value := fun w => .ok (w++[3,1]) 42, width := fun w => .ok w 4} ≠ fieldRun field := by decide +kernel

def signed : Field := ⟨"-0x".toList,"fa".toList,[]⟩
example : write {numericZero:=true} 8 signed = "-0x000fa".toList := by decide +kernel
example : write {numericZero:=true,integerPrecision:=true} 8 signed ≠ "-0x000fa".toList := by decide +kernel
example : write {fill:='0'} 8 signed = "000-0xfa".toList := by decide +kernel
example : appendView [1,2,3] 1 2 true false = none := by decide +kernel
example : appendView [1,2,3] 1 2 true true = some [1,2,3,2,3] := by decide +kernel
example : publish .copy 80 8 ⟨0,false⟩ [1,2] = (none,[.release]) := by decide +kernel
example : publish .move 80 8 ⟨0,true⟩ [1,2] = (some [1,2],[.deliver]) := by decide +kernel
example : publish .copy 16 8 ⟨2,false⟩ [1,2] =
    (some [1,2],[.acquire,.release,.deliver]) := by decide +kernel

def loop : Loop Trace Nat Nat :=
  ⟨fun w => .ok (w++[0]) [fun u => .ok u 1, fun u => .ok u 2, fun u => .ok u u.length],
   fun x w => .ok (w++[x]) (x != 2),fun x w => .ok (w++[9]) [x,x+10],some 2,92⟩
example : ThorHelperCollect.execute loop =
    ThorHelperCollect.spec loop := ThorHelperCollect.comprehension _
example : ThorHelperCollect.execute loop [] = .ok [0,1,9,2,4,9] [1,11,4,14] := by decide +kernel
example : ThorHelperCollect.execute {loop with top:=some 1} [] = .leave 92 [0] := by decide +kernel
example : ThorHelperCollect.execute {loop with guard:=fun _ w => .leave 83 w} [] =
    .leave 83 [0] := by decide +kernel
example : ThorHelperCollect.execute {loop with produce:=fun _ w => (.diverge w : Step Trace (List Nat))} [] =
    .diverge [0,1] := by decide +kernel
def entry (k v : Nat) := ThorHelperCollect.pair (fun (w : Trace) => .ok (w++[k]) k)
    (fun w => .ok (w++[v]) v)
example : push [entry 1 8,entry 1 9] [] [] = .ok [1,8,1,9] [(1,8),(1,9)] := by decide +kernel
example : ThorHelperCollect.lookup 1 [(1,8),(1,9)] ≠ some 8 := by decide +kernel
example : ThorHelperCollect.fill [] [(0,true),(1,false),(2,true)] =
    .failed 1 [0] := by decide +kernel

def request : Request := ⟨3,2,2,true,false,128,some ⟨8,⟨3,false⟩⟩,
    ⟨16,⟨2,false⟩⟩,⟨16,⟨1,false⟩⟩,fun _ => true⟩
def rt : Runtime := ⟨99,fun _ => 98,localSchedule⟩
def mapTest (r : Request) :=
  ThorHelperCode.execute rt (.spawn r (fun i => [⟨.atom "int", [2*i]⟩])) ([] : Trace)
example : mapTest request = .ok [] (.jobs
    [some [⟨.atom "int",[0]⟩],some [⟨.atom "int",[2]⟩],some [⟨.atom "int",[4]⟩]]) := by decide +kernel
example : mapTest {request with work:=⟨16,⟨0,false⟩⟩} = mapTest request := by decide +kernel
example : mapTest {request with tasks:=⟨16,⟨0,false⟩⟩} = mapTest request := by decide +kernel
example : mapTest {request with created:=fun _ => false} = mapTest request := by decide +kernel
example : mapTest {request with result:=some ⟨8,⟨0,false⟩⟩} = .leave 99 [] := by decide +kernel
def events := (bank request 2).flatten
def valid (log : List ThorSchedule.Entry) :=
  ThorSchedule.replay (bank request 2) (log.map fun e => (e.1,e))
example : valid events := by decide +kernel
example : valid (events.drop 1) = false := by decide +kernel
example : valid (events ++ events) = false := by decide +kernel
example : valid events.reverse = false := by decide +kernel
example : valid (events.filter (fun e => e.1 == 0)) = false := by decide +kernel

def intResult (op a b) := (ThorHelperInteger.binary op a b).toOption
def rational (a b : Int) := Rat.divInt a b
def ratioResult (op a b) := (ThorHelperRatio.binary op a b).toOption

example : intResult .div 1 0 = none := by decide +kernel
example : intResult .pow 0 0 = some 1 := by decide +kernel
example : intResult .pow (-3) (-1) = none := by decide +kernel
example : intResult .shr 2 (-1) = none := by decide +kernel
example : intResult .shr (-17) 3 ≠ some (-2) := by decide +kernel
example : intResult .mod 7 (-3) ≠ intResult .rem 7 (-3) := by decide +kernel
example : ratioResult .pow 0 (-1) = none := by decide +kernel
example : ratioResult .pow 3 (rational 1 2) = none := by decide +kernel
example : ratioResult .pow (rational (-2) 3) (-3) = some (rational (-27) 8) := by decide +kernel
example : ratioResult .div 1 0 = none := by decide +kernel
example : ThorHelperRatio.round 5 2 ≠ 3 := by decide +kernel

