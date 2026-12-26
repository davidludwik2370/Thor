import P3GeneralSourceMemberCases

namespace Production.Standard.General.Source.Raw.Tests.UsingCases
open RequestTests MemberCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 17000000

def more := "Z::struct{z:int}\n"

-- Open only after the initializer, including for parallel declarations.
-- The first inferred binder is the sole receiver. Other names remain
-- ordinary locals. A later declaration can open its own nonconflicting set.
#guard returning "using p:=P{x=n};return x+1" == words [42]
#guard returning "using p:P;x=n+1;return p.x" == words [42]
#guard returning "using p:P=P{x=n};return x+1" == words [42]
#guard returning "using p:>P{x=n};return x+1" == words [42]
#guard returning "using p:=P{};p=P{x=n};return x+1" == words [42]
#guard returning "using p:=P{};q=Q{n,true};return x+1" == words [42]
#guard returning "using p:=P{};ref:=&x;ref^=n+1;return p.q.x" == words [42]
#guard returning "x:=n;{using p:=P{x=x};return x+1}" == words [42]
#guard returning "using p:=P{x=n};{x:=2;x+=1};return x+1" == words [42]
#guard returning "using p,other:=P{},P{x=n};x=1;return p.x+other.x" == words [42]
#guard returning "using p,z:=P{x=n},Z{1};return x+z.z" more == words [42]
#guard returning "using p,_:=P{x=n},1;return x+1" == words [42]
#guard returning "using p:=P{x=n};using v:=Z{1};return x+z" more == words [42]
#guard returning "p:=P{};using ptr:>&p;x=n+1;return p.x" == words [42]
#guard returning "p:=P{};{using ptr:=&p;defer x=n+1};return p.x" == words [42]
#guard returning "when true {using p:=P{x=n}};return x+1" == words [42]
#guard returning "using p:=P{x=n};when false{using other:=P{}};return x+1" == words [42]

-- An added modifier must not swallow other field or parameter flags,
-- nor move the spans of unrelated syntax in the same file.
def decl := "using p:=P{x=41};if x+1!=42{spin()}"
#guard works decl
#guard works decl "" "run"
#guard works decl "" "vet"
#guard works "using p:=P{x=41};if get(p)+1!=42{spin()}" getter
#guard works "using p:=Alias{x=41};if x+1!=42{spin()}" aliasP
#guard works "using p:=P{x=41};if read(p)+1!=42{spin()}"
  "@private read::proc(v:$T)->int{using a:=v;return x}\n"
#guard Jobs.out (program "answer:=#run add(41);if answer!=42{spin()}"
  "add::proc(n:int)->int{using p:=P{x=n};return x+1}\n" "run") == Jobs.expected [42]
#guard Jobs.out (tagged "!using-stmt" "using p:=P{};x=42") == Jobs.expected []
#guard (Jobs.error (tagged "!using-stmt" "using p:=P{};using p")).isSome
#guard inspect (variants [("m.odin","package main\n" ++ records ++ "main::proc(){using p:=P{};x=42}\n")]) == .next

-- A disabled or absent ordinary rule does not create a false success.
#guard MemberCases.immutable "using p:>P{};x=1"
#guard MemberCases.unresolved "using p:=P{x=x}"
#guard MemberCases.unresolved "{using p:=P{}};_=x"
#guard MemberCases.unresolved "using p,b:=P{},Z{};_=z" more
-- A bare compound between a control keyword and its block still
-- has no grammar reading. The parenthesized case reaches checking.
#guard MemberCases.unresolved "if using p:=P{};x==0{}"
#guard rejected "if using p:=(P{});x==0{}"

-- Distinguish an identified error from a missing rule.
#guard rejected "using q:=P{}"
#guard rejected "using p,flag:=P{},3"
#guard rejected "using p,another:P"
#guard rejected "using _,p:=P{},P{}"
#guard rejected "using p:=42"
#guard rejected "using p::1"
#guard rejected "using p:=P{};using p"
#guard rejected "using p:=P{};using other:=P{}"
#guard rejected "p:=P{};using p;using other:=P{}"
#guard rejected "using p:=P{};x::1"
#guard rejected "when true{using p:=42}"
#guard rejected "if true{using p:=P{};x:=3}"
#guard rejected "for i in 0..<2{using p:=P{};x:=i}"
#guard rejected "a:=[1,2];for i in a{using p:=P{};x:=i}"
#guard rejected "switch 1{case 1:using p:=42}"
#guard rejected "" "using p:P\n"
#guard rejected "" "using a::42\n"
#guard rejected "" "bad::proc(using p:int){}\n"
#guard rejected "" "bad::proc(using p:[2]int){}\n"

-- Use the location of the opening for earlier clashes, the later
-- declaration for a redeclaration. These byte offsets include the
-- original modifier, semicolons and the UTF-8 prologue.
def headerText := "package main\n// π\n" ++ records ++ "main::proc(){"
def pointsAt (before culprit after : String) : Bool :=
  let off := (headerText ++ before).utf8ByteSize
  match inspect (variants [("test.thor",headerText ++ before ++ culprit ++ after ++ "}\n")]) with
  | .issue cause => cause.rule == "program-odin" && cause.location ==
      ("/p/test.thor",off,off+culprit.utf8ByteSize)
  | _ => false

#guard pointsAt "if " "using" " p:=(P{});true{}"
#guard pointsAt "for " "using" " p:=(P{});false;{}"
#guard pointsAt "switch " "using" " p:=(P{});x{case:}"
#guard pointsAt "when false{if " "using" " p:=(P{});true{}}"
#guard pointsAt "x:=1;using " "p" ":=P{}"
#guard pointsAt "using p:=P{};" "x" ":=2"
#guard pointsAt "using " "q" ":=P{}"
#guard pointsAt "using p:=P{};using " "next" ":=P{}"
#guard pointsAt "p:=P{};using p;" "using p" ""
#guard pointsAt "p:=P{};using p;" "x" ":=1"
#guard pointsAt "{using p:=P{};" "y" ":=1}"
#guard pointsAt "for i in 0..<2{using " "item" ":=42}"
#guard pointsAt "using " "first" ",second:P"

end Production.Standard.General.Source.Raw.Tests.UsingCases
