import ThorParsedPayload
namespace PayloadCheck
open ThorParsedLibrary ThorParsedHelpers
open ThorFrontResolve (spelling)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def config (n : Nat) : Resources :=
  ⟨4096,4,true,false,⟨n,false⟩,⟨16,⟨2,false⟩⟩,⟨8,⟨1,false⟩⟩,8,[true,true,true]⟩
def file (s : String) := spelling ("package main\nmain :: proc(){x := " ++ s ++ "}\n")
def mapFile (s := "x+x") (alias := "b") (pkg := "thor:basic") :=
  spelling ("package main\nimport " ++ alias ++ " \"" ++ pkg ++ "\"\ntwice :: proc(x:int)->int{return " ++
    s ++ "}\nmain ::proc(){x:=b.pmap([]int{1,2},twice,workers=2)}")

open ThorParsedPayload

def read (j : Job) : Bool := decide (decode (emit j) = some j)
def test (raw : List Nat) (i : Nat) (n : Nat) : Option (Trace × List Int) := do
  let bs ← publish raw i
  let .ok xs v ← execute (config n) bs [(true,91)] | none
  return (xs,v.data)

#guard test (file "Integer(9007199254740993) + Integer(1)") 9 1 == some ([(true,91)],[9007199254740994])
#guard test (file "Integer(-7) % Integer(3)") 9 1 == some ([(true,91)],[-1])
#guard test (file "Rational(2,3) * Rational(3,4)") 9 2 == some ([(true,91)],[1,2])
#guard test (file "f\"α{4}\"") 9 3 == some ([(true,91),(true,4),(false,4)],[206,177,52])
#guard test (file "[x+1 for x in 0..<3 if x>0]") 9 2 == some ([(true,91)],[2,3])
#guard test mapFile 26 2 == some ([(true,91)],[2,4])
#guard test mapFile 26 1 == none
#guard test (file "Integer(1) / Integer(0)") 9 1 == none
#guard read (.text [.text [],.text ['"',':',',','λ'],.decimal (-12) 99 ⟨.center,' ',true,false,true⟩])
#guard read (.map (-2) [])
#guard read (.build [none,some 0,some (-4),none])
#guard read (.integer .pow 0 100)
#guard read (.rational .mod (-4/3) 0)
def bad (s : String) := (decode (spelling s)).isNone
#guard bad "[]string{\"integer\",\"+\",\"3\",\"4\"} xx"
#guard bad "[]string{\"integer\",\"?\",\"3\",\"4\"}"
#guard bad "[]string{\"integer\",\"+\",\"03\",\"4\"}"
#guard bad "[]string{\"integer\",\"+\",\"3\"}"
#guard bad "[]string{\"rational\",\"*\",\"1\",\"0\",\"1\",\"3\"}"
#guard bad "[]string{\"rational\",\"*\",\"2\",\"4\",\"1\",\"3\"}"
#guard bad "[]string{\"text\",\"t:1114112\"}"
#guard bad "[]string{\"text\",\"d:1:2:missing\"}"
#guard bad "[]string{\"build\",\"2\",\"oops\"}"
#guard bad "[]string{\"map\"}"
#guard bad "[2]string{\"map\",\"3\"}"
end PayloadCheck
