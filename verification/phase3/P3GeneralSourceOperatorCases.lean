import P3GeneralSourceGraphCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def formula (expr : String) (result := "int") :=
  requirements ("value :: proc(x:int) -> int { return x }
flag :: proc() -> bool { return true }
f :: fn(a:int,b:bool) -> " ++ result ++ " { " ++ expr ++ " }")

#guard (formula "a + 1").isSome
#guard (formula "-a * (a + 3)").isSome
#guard (formula "a < 2 * a" "bool").isSome
#guard (formula "a < 2 * a").isNone
#guard (formula "a + true").isNone
#guard (formula "b < true" "bool").isNone
#guard (formula "b != false" "bool").isSome
#guard (formula "a && b" "bool").isNone
#guard (formula "b && !b" "bool").isSome
#guard (formula "b || a == 2" "bool").isSome
#guard (formula "a + 9223372036854775808").isNone
#guard (formula "a + (9223372036854775808 - 1)").isSome
#guard (formula "a + (1.0 + 0.5)").isNone
#guard (formula "b ? a : a * 2").isSome
#guard (formula "b ? a : true").isNone
#guard (formula "a ? a : a").isNone
#guard (formula "a when true else missing").isSome

def factorial := exampleOf "fact :: proc(n:int) -> int {
  if n < 2 { return 1 }
  return n * fact(n - 1)
}
main :: proc() { fact(6) }"
#guard linkSize factorial == some (2,2)
#guard linkSize (exampleOf "ok :: proc() -> bool { return false }
f :: proc(b:bool) -> bool { return b && ok() }
main :: proc() { f(false) }") == some (3,2)
#guard (linkSize (exampleOf "bad :: proc() -> bool { return 2 }
f :: proc(b:bool) -> bool { return b && bad() }
main :: proc() { f(false) }")).isNone

end Production.Standard.General.Source.Raw.Tests
