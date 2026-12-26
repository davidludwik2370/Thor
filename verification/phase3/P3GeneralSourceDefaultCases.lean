import P3GeneralSourceReviewCases
import P3GeneralSourceStorageCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def defaults (args : String) :=
  exampleOf ("K :: 5
mix :: proc(x:int, y:=K*2, z:int = 3) -> int { return x + 10*y + 100*z }
f :: proc() -> int { K := 99; return mix(" ++ args ++ ") }")

#guard observeCall (defaults "2") "f" [] == words [402]
#guard observeCall (defaults "2,4") "f" [] == words [342]
#guard observeCall (defaults "2,4,6") "f" [] == words [642]
#guard observeCall (defaults "2,z=5") "f" [] == words [602]
#guard observeCall (defaults "z=5,x=1") "f" [] == words [601]
#guard observeCall (defaults "y=K,x=1") "f" [] == words [1291]
#guard (observeCall (defaults "") "f" []).isNone
#guard (observeCall (defaults "y=5") "f" []).isNone
#guard (observeCall (defaults "2, y=1, y=2") "f" []).isNone
#guard (observeCall (defaults "2, z=false") "f" []).isNone

def argsFromPack := exampleOf "pair :: proc() -> (int,int) { return 3,5 }
add :: proc(a,b:int, c:=8) -> int { return a+b+c }
f :: proc() -> int { return add(pair()) }"
#guard observeCall argsFromPack "f" [] == words [16]
def recursiveDefault := exampleOf "sum :: proc(n:int, total:=0) -> int {
  if n == 0 { return total }
  return sum(n-1,total+n)
}
f :: proc() -> int { return sum(4) }"
#guard observeCall recursiveDefault "f" [] == words [10]
def boolDefault := exampleOf "pick :: fn(flag:=true) -> int { if flag { return 3 }; return 4 }
f :: proc() -> (int,int) { return pick(), pick(false) }"
#guard observeCall boolDefault "f" [] == words [3,4]

def importedDefault := indexOf [
  ⟨"/p","a.thor",ThorFrontResolve.spelling "package main
import c \"calc\"
K :: 19
f :: proc() -> (int,int) { return c.pick(),c.pick(K) }
main :: proc() {}"⟩,
  ⟨"/p/calc","b.thor",ThorFrontResolve.spelling "package calc
@(private=\"file\") K :: 7
pick :: proc(n:int=K) -> int { return n }"⟩]
#guard observeCall importedDefault "f" [] "/p/a.thor" == words [7,19]
#guard inspect importedDefault == .next
#guard (headerOf "f :: proc(x:int = 1.25) {}").isNone
#guard (headerOf "f :: proc(x:int = 9223372036854775808) {}").isNone
#guard (headerOf "f :: proc(x:=missing) {}").isNone
#guard (headerOf "f :: proc(x:Invalid = 1) {}").isNone
#guard (headerOf "f :: proc(x:bool = 3) {}").isNone
#guard (headerOf "f :: proc(x: f64 = 0.5) {}").isSome

end Production.Standard.General.Source.Raw.Tests
