import ThorParsedHelpers
namespace HelperCheck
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

def answer (r : Resources) (raw : List Nat) (i : Nat) : Option (Trace × List Int) := do
  let .ok xs v ← run true r raw i | none
  let .ok ys u ← run false r raw i | none
  guard (xs == ys && v == u)
  return (xs,v.data)
def check (s : String) (n : Nat) := answer (config n) (file s) 9
def codes (s : String) := (String.toUTF8 s).data.toList.map (Int.ofNat ∘ UInt8.toNat)

#guard check "Integer(22) ** 5" 1 == some ([],[5153632])
#guard check "Integer(9007199254740993) + Integer(1)" 1 == some ([],[9007199254740994])
#guard check "Integer(-7) %% Integer(3)" 1 == some ([],[2])
#guard check "Integer(-7) % Integer(3)" 1 == some ([],[-1])
#guard check "Integer(1) / Integer(0)" 1 == none
#guard check "Rational(2,3) * Rational(3,4)" 2 == some ([],[1,2])
#guard check "Rational(1,2) ** -2" 2 == some ([],[4,1])
#guard check "Rational(1,0) * Rational(3,4)" 2 == none
#guard check "f\"n={12:06d} !\"" 10 == some ([(true,12),(false,12)],codes "n=000012 !")
#guard check "f\"{12345:,d}\"" 6 == some ([(true,12345),(false,12345)],codes "12,345")
#guard check "f\"α{4}\"" 3 == some ([(true,4),(false,4)],codes "α4")
#guard check "f\"{-3:05d}\"" 5 == some ([(true,-3),(false,-3)],codes "-0003")
#guard check "f\"{1} {2}\"" 3 == some ([(true,1),(false,1),(true,2),(false,2)],codes "1 2")
#guard check "f\"{12:06d}\"" 5 == none
#guard check "f\"{12:typo}\"" 2 == none
#guard (run true {config 5 with limit := 5} (file "f\"{123:06d}\"") 9).any fun
  | .leave k trace => k != 4 && trace == [(true,123),(false,123)]
  | _ => false
#guard check "[x+1 for x in 0..<3 if x>0]" 2 == some ([],[2,3])
#guard check "[x*x for x in 1..<4]" 3 == some ([],[1,4,9])
#guard check "[x*x for x in 1..<4 if false]" 0 == some ([],[])
#guard check "[x+y for x in 1..<4]" 3 == none
#guard check "[x for x in 0..<4]" 3 == none
#guard answer (config 2) (mapFile) 26 == some ([],[2,4])
#guard answer {config 2 with created := [false,false]} (mapFile) 26 == some ([],[2,4])
#guard answer {config 2 with nested := true} (mapFile) 26 == some ([],[2,4])
#guard answer {config 2 with enabled := false} (mapFile) 26 == some ([],[2,4])
#guard answer {config 2 with work := ⟨16,⟨0,false⟩⟩} (mapFile) 26 == some ([],[2,4])
#guard answer {config 2 with tasks := ⟨8,⟨0,true⟩⟩} (mapFile) 26 == some ([],[2,4])
#guard answer (config 1) (mapFile) 26 == none
#guard answer {config 2 with limit := 15} (mapFile) 26 == none
#guard answer {config 2 with result := ⟨2,true⟩} (mapFile) 26 == none
#guard answer {config 2 with word := 0} (mapFile) 26 == none
#guard answer (config 2) (mapFile "x+y") 26 == none
#guard answer (config 2) (mapFile "x+x" "b" "local:basic") 26 == none
#guard answer (config 2) (mapFile "x+x" "c") 26 == none
#guard answer (config 2) (mapFile) 27 == none
end HelperCheck
