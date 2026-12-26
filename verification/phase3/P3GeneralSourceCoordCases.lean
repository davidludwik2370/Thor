import P3GeneralSourceMemberCases

namespace Production.Standard.General.Source.Raw.Tests.CoordCases
open RequestTests MemberCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 17000000

def vec := "S::struct{using v:[2]int}\n"
def link := "T::struct{using v:^[2]int}\n"

-- Each pair of spellings shares one slot, including after rebinding.
#guard returning "t:=[2]int{};t.x=n;t.g=1;return t.r+t.y" == words [42]
#guard returning "t:=[2]int{0,1};p:=&t;p.x=n;return t[0]+p.g" == words [42]
#guard returning "t:=[2][2]int{};t.r.y=n;return t.x[1]+1" == words [42]
#guard returning "p:=S{};p.x=n;p.g=1;return p.r+p.y" vec == words [42]
#guard returning "using p:=S{};x=n;g=1;return r+y" vec == words [42]
#guard returning "p:=S{r=n,g=1};using p;return v.x+y" vec == words [42]
#guard returning "p:=S{v={n,1}};using p;return r+v[1]" vec == words [42]
#guard returning "p:=S{n,1};return p.x+p.y" vec == none
#guard returning "p:=S{[2]int{n,1}};return p.v[0]+p.g" vec == words [42]
#guard returning "using p:=S{};p=S{x=n};y=1;return v[0]+v[1]" vec == words [42]
#guard returning "using p:=S{};ref:=&x;ref^=n;v.y=1;return p.v.r+g" vec == words [42]
#guard returning "p:=S{};q:=&p.v;q.x=n;q.g=1;return p.v[0]+p.y" vec == words [42]
#guard returning "using p:=S{};a:=v[:];a[0]=n;g=1;return r+a[1]" vec == words [42]
#guard returning "t:=[2]int{n,1};using p:=S{t};t.x=0;return r+y" vec == words [42]
#guard returning "t:=[2]int{n,1};using p:=T{&t};x+=1;return t.r" link == words [42]
#guard returning "p:=S{r=1,x=n};return p.r+1" vec == words [42]
#guard returning "p:=S{x=1,v={n,1}};return p.x+p.g" vec == words [42]
#guard returning "using p:=U{};z=n;a=1;return p.b+w"
  "U::struct{using v:[4]int}\n" == words [42]
#guard returning "using p:=U{};r=true;if x{return n+1};return 0"
  "U::struct{using v:[1]bool}\n" == words [42]

def demo := "using p:=S{r=41,g=1};if x+y!=42{spin()}"
#guard works demo vec
#guard works demo vec "run"
#guard works demo vec "vet"
#guard works "p:=S{x=41,y=1};if get(p)!=42{spin()}"
  (vec ++ "get::proc(using s:S)->int{return r+y}\n")

#guard MemberCases.rejected "using p:=S{};r:=1" vec
#guard MemberCases.rejected "y:=1;using p:=S{}" vec
#guard MemberCases.unresolved "p:=S{};_=p.z" vec
#guard MemberCases.unresolved "p:=S{};_=p.a" vec
#guard MemberCases.immutable "using p:>S{};r=1" vec
#guard MemberCases.unresolved "p:=S{};p.x=false" vec
#guard MemberCases.unresolved "p:=S{x=1,x=2}" vec
#guard MemberCases.unresolved "t:=[5]int{};_=t.x"
#guard MemberCases.unresolved "t:=T{x=41}" link
#guard MemberCases.unresolved "" (vec ++ "bad::proc()->[]int{p:=S{};return p.v[:]}\n")
#guard MemberCases.unresolved "" (vec ++ "bad::proc()->^int{using p:=S{};return &x}\n")
#guard MemberCases.unresolved "" (vec ++ "bad::proc()->^int{p:=S{};return &p.v[1]}\n")
#guard MemberCases.rejected "" "Bad::struct{using v:[2]int,r:int}\n"

-- A blank field has identity and storage, but no spelling of its own.
def pair := "Left::struct{x:int}\nRight::struct{y:int}\n" ++
  "Both::struct{using _:Left,using _:Right}\n"
#guard returning "p:=Both{Left{n},Right{1}};return p.x+p.y" pair == words [42]
#guard returning "p:=Both{x=n,y=1};return p.x+p.y" pair == words [42]
#guard returning "using p:=Both{};x=n;y=1;return p.x+p.y" pair == words [42]
#guard returning "using p:=Both{};ref:=&y;x=n;ref^=1;return p.x+p.y" pair == words [42]
#guard returning "p:=Both{};p.x=n;p.y=1;return p.x+p.y" pair == words [42]
#guard MemberCases.unresolved "p:=Both{};_=p._" pair
#guard MemberCases.unresolved "p:=Both{_=Left{1}}" pair
#guard MemberCases.rejected "" "Bad::struct{using v:[5]int}\n"
#guard MemberCases.rejected "" "Bad::struct{using v:[]int}\n"
#guard MemberCases.rejected "" "Bad::struct{using v:^^Q}\n"
#guard MemberCases.rejected "" "Bad::struct{using _:Q,using _:Q}\n"
#guard works "" "when false {Bad::struct{using v:[5]int}}\n"

def anchor (before name after : String) : Bool :=
  let start := "package main\n// π\n" ++ before
  let code := start ++ name ++ after ++ "\nmain::proc(){}\n"
  match inspect (variants [("test.thor",code)]) with
  | .issue cause => cause.rule == "program-odin" && cause.location ==
      ("/p/test.thor",start.utf8ByteSize,start.utf8ByteSize + name.utf8ByteSize)
  | _ => false

#guard anchor "Bad::struct{using " "coord" ":[5]int}"
#guard anchor "Bad::struct{using v:[2]int," "r" ":int}"
#guard anchor "Bad::struct{" "x" ":int,using v:[2]int}"
#guard anchor "Bad::struct{using " "x" ":[2]int}"
#guard anchor "Bad::struct{z:int," "z" ":int}"
#guard anchor "A::struct{" "v" ":int}\nB::struct{using a:A,using b:A}"

end Production.Standard.General.Source.Raw.Tests.CoordCases
