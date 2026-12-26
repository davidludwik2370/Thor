import P3GeneralSourceExecutionCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 26000

def localResult (body : String) (arg := 10) :=
  observeCall (exampleOf ("f :: proc(n:int) -> int { " ++ body ++ " }")) "f" [intArg arg]

#guard localResult "x := n + 1; return x" == words [11]
#guard localResult "x :> n + 1; return x" == words [11]
#guard localResult "x : int = n + 1; return x" == words [11]
#guard localResult "x : int > n + 1; return x" == words [11]
#guard localResult "a,b := n,2; return a-b" == words [8]
#guard localResult "a := n; b := 2*a; return a + b" == words [30]
#guard localResult "a := n; { a := a+2; return a }" == words [12]
#guard localResult "a := n; { a := a+2 }; return a" == words [10]
#guard localResult "a := n; { a,b := a+2,a; return a-b }" == words [2]
#guard localResult "a := n > 1; if a { return 4 }; return 8" == words [4]
#guard localResult "a := n > 1; if a { return 4 }; return 8" 0 == words [8]
#guard localResult "a :> n; when true { b := a+1 }; return b" == words [11]
#guard (localResult "a := n; when false { b := a+1 }; return b").isNone
#guard (localResult "a,b := n,a; return b").isNone
#guard (localResult "a := a; return a").isNone
#guard (localResult "a : bool = n; return n").isNone
#guard (localResult "a := n > 0; return a").isNone
#guard (localResult "a,b := n; return a").isNone
#guard (localResult "x ~:= n; return x").isNone
#guard (localResult "a :> n; a = 3; return a").isNone
#guard (localResult "{ a := n }; return a").isNone

def recursiveLocals := exampleOf "sum :: proc(x:int) -> int {
  n :> x
  if n == 0 { return 0 }
  smaller := sum(n-1)
  return n + smaller
}"
#guard observeCall recursiveLocals "sum" [intArg 5] == words [15]

def split := exampleOf "pair :: proc(a:int) -> (int,int) { return a,2*a }
f :: proc() -> int { a,b := pair(3); return a+b }"
#guard observeCall split "f" [] == words [9]

end Production.Standard.General.Source.Raw.Tests
