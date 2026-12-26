import P3GeneralSourceJobCases
import P3GeneralSourceStorageCases
import P3GeneralSourceProbeCases

namespace Production.Standard.General.Source.Raw.Tests.MemberCases
open PartC RequestTests Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def records := "Q :: struct {x:int,flag:bool}
P :: struct {using q:Q,y:int}
"

def program (code : String) (extra := "") (action := "build") :=
  files (records ++ extra ++ "spin::proc(){spin()}\nmain :: proc() {" ++ code ++ "}") action

def works (code : String) (extra := "") (action := "build") :=
  Jobs.out (program code extra action) == Jobs.expected []

def unresolved (code : String) (extra := "") :=
  (Jobs.sample (program code extra)).isNone

def immutable (code : String) (extra := "") :=
  (Jobs.error (program code extra)).any (·.rule == "binding-immutable")

def rejected (code : String) (extra := "") :=
  (Jobs.error (program code extra)).any (·.rule == "program-odin")

def returning (body : String) (extra := "") :=
  observeCall (exampleOf (records ++ extra ++ "f::proc(n:int)->int{" ++ body ++ "}")) "f" [intArg 41]

def getter := "get::proc(using p:P)->int{return x+y}\n"
def aliasP := "Alias :: P\n"
def accept := "read::proc(p:P)->int{return p.q.x}\n"

-- A nominal ABI describes the direct fields exactly once. Neither
-- embedded names nor aliases contribute new storage.
def layout := api (program "" (getter ++ aliasP))
#guard layout.any fun a => a.types ==
  [⟨"Q",16,8,[("x",0,"int"),("flag",8,"bool")]⟩,
    ⟨"P",24,8,[("q",0,"Q"),("y",16,"int")]⟩] &&
  a.reflection == [("Alias","P")] && a.signatures.contains ("get","proc",["P"],["int"])
#guard works "a:=Alias{x=42}; if a.x!=42{spin()}" aliasP
#guard works "if get(P{x=41,y=1})!=42{spin()}" getter
#guard works "p:=P{x=41}; if read(p)+1!=42{spin()}" accept
#guard works "p:=P{Q{41,true},1};using p; if !flag || x+y!=42{spin()}" "" "run"
#guard works "p:P;using p; x=42;if p.q.x!=42{spin()}" "" "vet"

-- Offsets from every level matter, including padding at the front.
def nested := "R::struct{first:bool,using p:P,last:int}\n"
#guard works "r:=R{first=true,x=40,y=2};if !r.first || r.p.q.x+r.y!=42{spin()}" nested
#guard works "r:=R{last=7};using r;x=42;if r.x!=42 || r.last!=7{spin()}" nested
#guard works "p:=P{};using p.q;x=42;if p.x!=42{spin()}"
#guard works "p:=P{};using p;flag=true;if !p.flag{spin()}"
#guard works "p:=P{};using p; q=Q{x=42}; if x!=42{spin()}"
#guard works "a:=P{x=1,y=41}; using a; x,y=y,x;if a.q.x!=41 || a.y!=1{spin()}"
#guard works "if makeP().x!=42{spin()}" "makeP::proc()->P{return P{x=42}}\n"
#guard works "if answer(P{x=42})!=42{spin()}" "@private answer::proc(using p:$T)->int{return x}\n"
#guard works "if answer(P{x=42})!=42{spin()}" "@private answer::proc(p:$T)->int{return p.x}\n"

-- Compare the computed result, not just successful termination. A
-- receiver replacement changes what an already opened name reads.
#guard returning "p:=P{};return p.x" == words [0]
#guard returning "p:=P{x=n}; return p.q.x+1" == words [42]
#guard returning "p:=P{x=1,q=Q{n,false}};return p.x+1" == words [42]
#guard returning "p:=P{q=Q{2,false},x=n};return p.x+1" == words [42]
#guard returning "p:>P{x=n};using p;return x+1" == words [42]
#guard returning "p:=P{x=2};using p;p=P{x=n};x+=1;return p.x" == words [42]
#guard returning "p:=P{};using p;{defer x=n};return p.x+1" == words [42]
#guard returning "p:=P{x=n};b:=p;b.x=8;return p.x+1" == words [42]
#guard returning "p:=P{x=n};r:=P{};using p;{using r; x=1};return x+r.x" == words [42]
#guard returning "p:=P{x=n};using p;{x:=3;x+=1};return x+1" == words [42]
#guard returning "p:=P{};using p;when false{x:=n};x=42;return p.q.x" == words [42]

-- The statement opens the entire frame. Collisions are errors even
-- when no reference selects the ambiguous spelling.
#guard rejected "p:=P{};using p; x:=42"
#guard rejected "p:=P{};x:=42;using p"
#guard rejected "p:=P{};using p;using p"
#guard rejected "p:=P{};r:=P{};using p,r"
#guard unresolved "p:=P{};{using p};_=x"
#guard unresolved "p:=P{};_=x;using p"
#guard unresolved "p:=P{};using p;_=z"
#guard unresolved "p:=P{};using p;x=true"
#guard immutable "p:>P{};using p;x=42"
#guard immutable "p:>P{};p.q.x=42"
#guard unresolved "p:=P{x=true}"
#guard unresolved "p:=P{x=2,1}"
#guard unresolved "p:=P{x=2,x=1}"
#guard unresolved "p:=P{Q{}}"
#guard unresolved "" "bad::proc(using p:P){x=42}\n"
#guard rejected "" "bad::proc(using p:P){x:=42}\n"
#guard rejected "" "bad::proc(using p:P,using other:P){}\n"
#guard rejected "" "bad::proc(using p:P,x:int){}\n"
#guard rejected "" "Bad::struct{using a:Q,using b:Q}\n"
#guard rejected "" "Bad::struct{using a:Q,x:int}\n"
#guard rejected "" "Bad::struct{using number:int}\n"

-- File policy governs the opening itself, independently of embedding.
def tagged (policy body : String) : Input :=
  ⟨"/p",["build"],[],[],Packages.Tests.disk ("#+feature " ++ policy ++
    "\npackage main\n" ++ records ++ "main::proc(){" ++ body ++ "}\n") "" ""⟩
#guard Jobs.out (tagged "using-stmt" "p:=P{};using p;x=42") == Jobs.expected []
#guard (Jobs.error (tagged "!using-stmt" "p:=P{};using p;x=42")).any (·.rule == "program-odin")
#guard Jobs.out (tagged "!using-stmt" "p:=P{};p.x=42") == Jobs.expected []

-- Projection is also available in a type-only query. A pointer may
-- be followed for a type without claiming its runtime value is valid.
#guard ProbeCases.result (records ++ ProbeCases.one) "one(P{x=2}.x)" == ProbeCases.number
#guard ProbeCases.result (records ++ ProbeCases.one) "one(P{x=false}.x)" == none
#guard ProbeCases.result (records ++ ProbeCases.one ++ "R::struct{using p:^P}\n") "one(R{}.x)" == ProbeCases.number
#guard ProbeCases.result (records ++ "pair::proc(a:Q,b:int)->int{return b}\n") "pair(**P{})" == ProbeCases.number
#guard ProbeCases.result (records ++ "bad::proc(a:int,b:bool,c:int)->int{return c}\n") "bad(**P{})" == none
#guard works "" "More::struct{using p:^P}\n"
#guard unresolved "" "Packed::struct #packed {x:int,y:bool}\n"

-- Constant inputs can be constructed and projected using the same
-- field route. A selection from a runtime local is still a runtime read.
#guard Jobs.out (program "z:=#run get(P{x=41,y=1});if z!=42{spin()}" getter) == Jobs.expected [42]
def plus := "inc::proc(n:int)->int{return n+1}\n"
#guard Jobs.out (program "z:=#run inc(P{x=41}.x);if z!=42{spin()}" plus) == Jobs.expected [42]
#guard (Jobs.error (program "p:=P{x=41};z:=#run inc(p.x)" plus)).any (·.rule == "phase-run")

end Production.Standard.General.Source.Raw.Tests.MemberCases
