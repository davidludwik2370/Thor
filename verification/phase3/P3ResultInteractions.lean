import P3ResultCases

namespace Production.Standard.Packages.Optional
open PartC Flow
open Calibration (trial diagnoses)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 65000000

def script (defs line : String) := "package main\nimport \"core:fmt\"\n" ++ defs ++ "\nmain :: proc() { " ++ line ++ " }\n"
def grouped := script "pair :: proc() -> (x,y: int, ok: bool) { x = 1; y = 2; ok = true; return }\nf :: proc() -> (int,int,bool) { return pair() }" "x,y := f() or_panic; fmt.println(x*10+y)"
def hit := "p :: proc(b: bool) -> (int,bool) { return 7,b }"
def boolOnly := script (hit ++ "\nhit :: proc(b: bool) -> bool { v := p(b) or_return; return v == 7 }") "if hit(true) && !hit(false) { fmt.println(3) }"
def flagTest := script hit "r := p(false) or_else 8+1; s := p(true) or_panic + 5; fmt.println(r); fmt.println(s)"
def nested := script hit "v := p(false) or_else p(true) or_panic; fmt.println(v)"
def pending := script (pair ++ "\nf :: proc() -> (a,b: int,ready: bool) { a = 6; b = 5; row ~:= make([]int,2); row[0],row[1] = pair() or_return; return }") "x,y,z := f(); if !z { fmt.println(x*10+y) }"
def blank := sample pair "_,_ = pair() or_else (_,_)"
def off := sample hit "if false && (p(false) or_panic) == 1 { x := 0 }"
def badOp := sample (hit ++ "\nf :: proc()->bool { v := 1 + p(true) or_return; return true }") "_ = f()"
def badLeft := sample (hit ++ "\nf :: proc()->bool { v := p(true) or_return + 1; return true }") "_ = f()"
def unnamed := sample (hit ++ "\nf :: proc()->(int,bool) { v := p(true) or_return; return v,true }") "x,y := f()"
def badElse := sample hit "x := 4 + p(true) or_else 8"
def posted := script "p :: proc() -> (int, int, bool) { return 3,4,true }\nf :: proc() -> (int,int) { return p() or_else (8,9) }" "x,y := f(); fmt.println(x*10+y)"
def field := script "Pair :: struct { x,y:int }\np :: proc(ok: bool) -> (Pair, bool) { return Pair{2,3},ok }" "a := p(false) or_else Pair{4,5}; b := p(true) or_panic; fmt.println(a.x+b.y)"
def generic := script "f :: proc(x: $T, y: T) -> (a,b: T, ok: bool) { a = y; b = x; ok = true; return }" "x,y := f(2,4) or_panic; u,v := f(true,false) or_panic; if v && !u { fmt.println(x*10+y) }"
def after := script "p :: proc(b: bool) -> (int,bool) { return 7,b }\nf :: proc() -> (a: int,ok: bool) { a = 12; ok = true; if true { a := 5; v := p(false) or_return; fmt.println(a+v) }; return }" "x,y := f(); if !y { fmt.println(x) }"
def whenCalled := script "read :: proc(k: bool) -> (int,bool) { return 5,k }\ncombine :: proc(a,b: int) -> int { fmt.println(99); return a+b }\nfirst :: proc() -> int { fmt.println(1); return 4 }\nf :: proc() -> (x: int,ok: bool) { x = 8; x = combine(first(),read(false) or_return); return }" "x,y := f(); if !y { fmt.println(x) }"

def output (values : List (BitVec 64)) := some (values.map Blocks.newline)

example : trial grouped 120 270 = output [12] := by decide +kernel
example : trial boolOnly 120 270 = output [3] := by decide +kernel
example : trial flagTest 120 270 = output [9,12] := by decide +kernel
example : trial nested 120 270 = output [7] := by decide +kernel
example : trial posted 120 270 = output [34] := by decide +kernel
example : trial generic 120 270 = output [42] := by decide +kernel
example : trial field 120 270 = output [7] := by decide +kernel
example : trial blank 120 270 = output [] := by decide +kernel
example : trial off 120 270 = output [] := by decide +kernel

-- Two saved addresses, a shadowed result name and a partly evaluated
-- argument list must all be abandoned on the unsuccessful edge.
example : trial pending 120 270 = output [65] := by decide +kernel
example : trial after 120 270 = output [12] := by decide +kernel
example : trial whenCalled 120 270 = output [1,8] := by decide +kernel

example : diagnoses badOp = some [cause "optional-return" (90,107)] := by decide +kernel
example : diagnoses badLeft = some [cause "optional-return" (86,103)] := by decide +kernel
example : diagnoses unnamed = some [cause "optional-return" (92,109)] := by decide +kernel
-- Do not turn an ill-typed binary left operand into a valid fallback
-- by silently grouping it with its last term. This form is deferred.
example : (Calibration.visit badElse).isNone := by decide +kernel

end Production.Standard.Packages.Optional
