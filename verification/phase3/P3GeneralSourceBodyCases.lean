import P3GeneralSourceBodies
import P3GeneralSourceLayoutCases

namespace Production.Standard.General.Source.Raw.Tests
open Equations Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def requirements (src : String) (name := "f") := do
  let s ← exampleOf src
  let a := Question.answers (← Question.solve s)
  let p ← lookup (some s) "/p/s.thor" name none a
  let r ← Body.routine s a cmd p
  return (r.proc.head.key,r.calls)

#guard (requirements "f :: proc() {}").isSome
#guard (requirements "f :: proc(x:int) -> int { return x }").isSome
#guard (requirements "f :: fn(x:int) -> int { x }").isSome
#guard (requirements "f :: fn(x:int) -> bool { x }").isNone
#guard (requirements "f :: proc() -> int { return 0 }").isSome
#guard (requirements "f :: proc() -> int { return true }").isNone
#guard (requirements "f :: proc() -> int { return }").isNone
#guard (requirements "f :: proc() -> int {}").isNone
#guard (requirements "f :: proc() -> int { return 1, 2 }").isNone
#guard (requirements "f :: proc() -> (int,bool) { return 1,true }").isSome
#guard (requirements "f :: proc() -> (x:int) { return 1 }").isSome
#guard (requirements "f :: proc(x:bool) -> int { if x { return 1 } else { return 2 } }").isSome
#guard (requirements "f :: proc(x:bool) -> int { if x { return 1 } }").isNone
#guard (requirements "f :: proc(x:int) -> int { if x { return 1 } else { return 2 } }").isNone
#guard (requirements "f :: proc() -> int { if true { return 1 } else { return false } }").isNone
#guard (requirements "f :: proc() -> int { when true { return 1 } else { return false } }").isSome
#guard (requirements "f :: proc() -> int { when false { return 1 } }").isNone
#guard (requirements "f :: proc() -> int { a :: 2; { b :: a + 1; return b } }").isSome
#guard (requirements "f :: proc() -> int { missing :: nope; return 1 }").isNone
#guard (requirements "f :: proc() -> int { return 1; missing() }").isNone
#guard (requirements "f :: proc() { defer missing() }").isNone
#guard (requirements "f :: proc(x:int) -> int { return f(x) }").any fun (k,xs) => xs == [k]
#guard (requirements "g :: proc(a:int) {}
f :: proc(x:int) -> int { defer g(x); return x }").any fun (_,xs) => xs.length == 1
#guard (requirements "g :: proc(a:int) -> (int,bool) { return a,false }
f :: proc(x:int) -> (int,bool) { return g(x) }").any fun (_,xs) => xs.length == 1
#guard (requirements "g :: proc(a:bool) {}
f :: proc(x:int) -> int { defer g(x); return x }").isNone
#guard (requirements "g :: proc(a:int) {}
f :: proc() { g(g(0)) }").isNone

end Production.Standard.General.Source.Raw.Tests
