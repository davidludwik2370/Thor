import P3GeneralSourceOperands
import P3GeneralSourceDirectCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxRecDepth 20000

-- No argument widths or declaration identities are supplied.
def inferCall (written : String) := do
  let src := "N :: 1 + 1
single :: proc() -> int { return 1 }
pair :: proc(x:int) -> (int, int) { return x, x }
sink :: proc(a,b:int) {}
main :: proc() { " ++ written ++ " }"
  let s ← exampleOf src
  let .call c args ← Operand.atPath s ordinary "/p/s.thor" [4,1,1,0,0] | none
  return (c.slots,args.map Operand.width)

#guard inferCall "sink(b=N,a=single())" == some ([[1],[0]],[1,1])
#guard inferCall "sink(pair(single()))" == some ([[0,1]],[2])
#guard inferCall "sink(pair(2 * (N + 3)))" == some ([[0,1]],[2])
#guard (inferCall "sink(pair())").isNone
#guard (inferCall "sink(single())").isNone
#guard (inferCall "sink(1,pair(2))").isNone
#guard (inferCall "sink(a=pair(1))").isNone
#guard (inferCall "sink(sink(1,2),3)").isNone
#guard (inferCall "sink(pair(missing))").isNone
#guard (inferCall "sink(pair(bad()))").isNone

def shadowConstant := do
  let s ← exampleOf "value :: 5\nf :: proc(x:int) {}\nmain :: proc() { value := 1; f(value) }"
  let d ← identify s ordinary "/p/s.thor" [2,1,1,1,0,1]
  return (d.site.2.1,(Operand.atPath s ordinary "/p/s.thor" [2,1,1,1,0]).isNone)
#guard shadowConstant == some (61,true)

open Raw.Operand in
#guard (materialize (.literal (.flag true)) [(.native "int",.value)]).isNone &&
    (materialize (.literal (.whole (2^63))) [(.native "int",.value)]).isNone &&
    (materialize (.literal (.whole (-(2^63)))) [(.native "int",.value)]).isSome &&
    (materialize (.literal (.whole 1)) [(.native "int",.place true true)]).isNone

theorem sizes {α : Type} {fs : List (Wiring.Pack → Option α)} {ps}
    (extra : fs.length ≠ ps.length) : Operand.applyPacks fs ps = none := by
  cases h : Operand.applyPacks fs ps with
  | none => rfl
  | some _ => exact (extra (Operand.partition h).1).elim

end Production.Standard.General.Source.Raw.Tests
