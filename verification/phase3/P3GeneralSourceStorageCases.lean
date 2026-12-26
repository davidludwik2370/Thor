import P3GeneralSourceBindingCases

namespace Production.Standard.General.Source.Raw.Tests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

#guard localResult "x := n; x = x + 2; return x" == words [12]
#guard localResult "x : int; x += 3; return x" == words [3]
#guard localResult "x := n; x -= 4; x *= 2; return x" == words [12]
#guard localResult "a,b := n,1; a,b = b,a; return b-a" == words [9]
#guard localResult "a := n; { a = 3 }; return a" == words [3]
#guard localResult "a := n; { a := 2; a += 1 }; return a" == words [10]
#guard (localResult "x := n; x = true; return n").isNone
#guard (localResult "x := n; { x :> 0; x = 1 }; return x").isNone
#guard (localResult "n = 2; return n").isNone
#guard (localResult "x :> n; x += 1; return x").isNone
#guard (localResult "x := n; x = 1,2; return x").isNone
#guard localResult "a := n; for a > 2 { a -= 1 }; return a" == words [2]
#guard localResult "a := n; for { a -= 1; if a == 4 { break } }; return a" == words [4]
#guard localResult "a := n; for a > 0 { a -= 1; if a > 3 { continue }; break }; return a" == words [3]
#guard (localResult "break; return n").isNone
#guard (localResult "defer { if false { return n } }; return n").isNone
#guard (localResult "for n > 1 { defer { break }; break }; return n").isNone

-- Initializers get their own lexical region. The post statement
-- uses that same region on fallthrough and continue.
#guard localResult "if x := n; x > 1 { return x } else { return 0 }" == words [10]
#guard localResult "if x := n; x < 1 { return 0 } else { return x + 1 }" == words [11]
#guard localResult "x := n; if x := x+1; x > 1 { x = 3 }; return x" == words [10]
#guard localResult "x := 0; if x = n; false { return 0 }; return x" == words [10]
#guard (localResult "if x := n; x > 1 { return 0 }; return x").isNone
#guard (localResult "if x := x; true { return x }; return n").isNone
#guard localResult "s := 0; for i := 0; i < 4; i += 1 { if i == 2 { continue }; s += i }; return s" == words [4]
#guard localResult "i := 2; for i = 3; i > 0; i -= 1 { if i == 2 { break } }; return i" == words [2]
#guard localResult "i := 10; for i := 0; i < 2; i += 1 { }; return i" == words [10]
#guard (localResult "for i := 0; i < 2; i += 1 { }; return i").isNone
#guard (localResult "for i :> 0; i < 2; i += 1 { }; return n").isNone

-- Repeated names are invalid independently of a later lookup.
#guard (localResult "x := 1; x := 2; return 0").isNone
#guard (localResult "x,x := 1,2; return 0").isNone
#guard (localResult "x :: 1; x := 2; return 0").isNone
#guard (localResult "if x,x := 1,2; false { }; return 0").isNone
#guard localResult "x := 1; when false { x := 2 }; return x" == words [1]
#guard localResult "x := 1; { x := 2 }; return 0" == words [0]

def namedResult (body : String) (rs := "x:int") :=
  observeCall (exampleOf ("spin :: proc() { spin() }
f :: proc() -> (" ++ rs ++ ") { " ++ body ++ " }")) "f" []

#guard namedResult "return" == words [0]
#guard namedResult "x = 7; return" == words [7]
#guard namedResult "x = 3; return x + 4" == words [7]
#guard namedResult "x = 1; defer x = 0; return" == words [1]
#guard namedResult "defer x = 0; return 9" == words [9]
#guard namedResult "x,y = 1,2; return y,x" "x,y:int" == words [2,1]
#guard namedResult "x,y = 1,2; return" "x,y:int" == words [1,2]
-- The first defer sees the saved store and the second defer's update.
-- A wrong order or an early release cannot produce these finite results.
#guard namedResult "defer { if x != 8 { spin() } }; defer x += 1; return 7" == words [7]
#guard namedResult "x = 1; { defer x += 2; x = 4 }; return" == words [6]
#guard namedResult "defer { if x != 9 { spin() } }; a := 8; defer x = a+1; return 1" == words [1]
#guard (namedResult "x = false; return").isNone
#guard (namedResult "return 1" "x,y:int").isNone

end Production.Standard.General.Source.Raw.Tests
