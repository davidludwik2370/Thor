import P3GeneralSourceHeaderCases
import P3GeneralSourceInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.QueryInstanceCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask forbidden)
open InstanceCases (tally compiled)
open DependentCases (idT invoke)
open DependentRequestCases (mainCalls client library)
open PortCases (loss)
open HeaderCases (src consult)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

-- Distinguish discovering the type, checking the specialized body and
-- actually running it. The recursive body would never produce a value.
def localId := "x:" ++ ask "id(42)" ++ "=1"
def loop := idT.replace "return x" "return id(x)"
def bad := idT.replace "return x" "return false"
def globalId := "R::" ++ ask "id(42)" ++ "\n"
def inner := "R::" ++ ask "id(42)" ++ ";v:R=1"
#guard mainCalls (input loop localId) == some 0
#guard compiled (input loop localId) == some (1,[1],[[[0]]])
#guard succeeds loop localId "run"
#guard succeeds (loop ++ globalId) "v:R=1"
#guard succeeds loop inner "vet"
#guard tally bad localId == none
#guard tally bad inner == none
#guard tally (bad ++ globalId) "" == none
#guard tally (bad ++ "f::proc(x:" ++ ask "id(1)" ++ "){}") "" == none
#guard tally (bad ++ "f::proc()->" ++ ask "id(1)" ++ "{return 42}") "" == none
#guard tally (bad ++ "R::" ++ ask "id(1)" ++ " when false else int") "" == some 0
#guard tally (bad ++ "R::" ++ ask "id(1)" ++ " when true else int") "" == none
#guard tally (idT ++ globalId) (inner ++ ";y:=id(1)") == some 1
#guard tally (idT ++ globalId) "v:ti.result_type_of(id(true))=true" == some 2
#guard tally (idT ++ globalId) "a:ti.result_type_of(id(id(0)))=1" == some 1

-- Erasing a call-site type operand must preserve its body requirement
-- independently at each occurrence, even on a repeated specialization.
def typed := "f::proc($U:typeid,x:U,other:int=0)->U{return x}\n"
def erased := "v:=f(" ++ ask "id(0)" ++ ",42)"
-- Reorder the value arguments, keeping the required type positional.
def reorder := "v:=f(" ++ ask "id(0)" ++ ",other=3,x=42)"
def namedType := "v:=f(x=42,U=" ++ ask "id(0)" ++ ")"
#guard tally (idT ++ typed) namedType == none
#guard tally (idT ++ typed) ("w:=f(int,1);" ++ namedType) == none
#guard tally (idT ++ typed) erased == some 2
#guard tally (idT ++ typed) reorder == some 2
#guard mainCalls (input (idT ++ typed) reorder) == some 1
#guard succeeds (loop ++ typed) erased "run"
#guard tally (bad ++ typed) erased == none
#guard tally (bad ++ typed) ("w:=f(int,1);" ++ reorder) == none
#guard tally (bad ++ typed) (reorder ++ ";w:=f(int,1)") == none
#guard forbidden ("@(unused) " ++ idT ++ typed) reorder

-- The header of a selected instance can itself need other instances.
-- Supplying R displaces the application inside the type default.
def dependent := invoke.replace "f(x))" "f(id(x)))"
def natural := "v:=apply(41,plus)"
def overrideR := "v:=apply(R=int,f=plus,x=41)"
#guard tally (idT ++ dependent) natural == some 2
#guard tally (idT ++ dependent) overrideR == some 1
#guard tally (bad ++ dependent) natural == none
#guard tally (bad ++ dependent) overrideR == some 1
#guard tally (bad ++ dependent) (overrideR ++ ";w:=apply(42,plus)") == none
#guard tally (bad ++ dependent) (natural ++ ";w:=apply(42,plus,int)") == none
#guard tally (idT ++ dependent) "R::ti.result_type_of(apply(41,plus))" == some 2
#guard tally (idT ++ dependent) "v:=apply(41,plus,R=bool)" == none
#guard succeeds (loop ++ dependent) natural "run"
#guard tally (loop ++ dependent) "x:=apply(41,plus,R=int);y:=apply(42,plus)" == some 2

-- Written references still obey declaration policy. Only value
-- positions count. A named argument label is not a reference.
def off := "@(unused) " ++ idT
#guard forbidden (off ++ globalId) ""
#guard forbidden off inner
#guard forbidden off localId
#guard forbidden (off ++ dependent) ""
#guard forbidden (off ++ dependent) natural
#guard forbidden (off ++ dependent) overrideR
#guard forbidden (off ++ dependent.replace "id(x)" "id(x) when true else x") overrideR
#guard !forbidden (off ++ dependent.replace "id(x)" "id(x) when false else x") overrideR
#guard !forbidden (off ++ dependent.replace "id(x)" "id=x") overrideR
#guard !forbidden ("@(unused) f::proc(x:int)->int{return x}\n" ++ invoke) overrideR
#guard forbidden ("@(unused) cb::proc(x:int)->int{return x}\n" ++ invoke ++
  "A::ti.result_type_of(apply(f=cb,x=1))") ""
#guard forbidden ("@(unused) cb::proc(x:int)->int{return x}\n" ++ invoke)
  "A::ti.result_type_of(apply(f=cb,x=1))"

-- A type-only callback adapter may require a body proof of read-only
-- access. Keep the source position inside the generic declaration.
def param (p : String) := src ++ "k::proc(x:$T,y:" ++ consult p ++ ")->T{return x}\n"
def result (p : String) := src ++ "k::proc(x:$T)->" ++ consult p ++ "{return 42}\n"
def via (p : String) := src ++ invoke.replace "f(x))" ("f(use(read=" ++ p ++ ",a=empty())))")
def test := "v:=k(y=42,x=true)"
def one := "v:=k(42)"
def viaAlias := "A::ti.result_type_of(apply(1,plus))\n"
#guard succeeds (param "peek") test
#guard loss (param "put") test == some ("put","a")
#guard succeeds (result "peek") one "run"
#guard loss (result "put") one == some ("put","a")
#guard succeeds (via "peek") natural "run"
#guard loss (via "put") natural == some ("put","a")
#guard loss (via "put") natural "vet" == some ("put","a")
-- An independently resolved read-only conversion is mandatory even
-- for a displaced operand, just like an explicit unused binding.
#guard loss (via "put") overrideR == some ("put","a")
#guard loss (via "put") "" == some ("put","a")
#guard loss (param "put") "" == some ("put","a")
#guard loss (result "put") "" == some ("put","a")
#guard loss ((via "put").replace "a=empty()" "a=x") overrideR == some ("put","a")
#guard succeeds (via "peek") overrideR
#guard succeeds ((via "put").replace "read=put,a=empty()" "read=peek,a=empty()") overrideR
#guard succeeds (via "peek" ++ viaAlias) "v:A=42"
#guard loss (via "put" ++ viaAlias) "" == some ("put","a")
#guard loss (via "put") "v:ti.result_type_of(apply(1,plus))=42" == some ("put","a")
#guard loss (via "put") (overrideR ++ ";w:=apply(42,plus)") == some ("put","a")
#guard loss (via "put") (natural ++ ";w:=apply(42,plus,int)") == some ("put","a")

-- A generic result list continues its ordered parameter frame.
def pair := "pair::proc(x:$T)->(v:int,w:ti.result_type_of(plus(v))){return 41,42}\n"
def both := "a,b:=pair(true);if a!=41||b!=42{spin()}"
#guard succeeds pair both
#guard succeeds ("v::false\n" ++ pair) both "run"
#guard tally (pair.replace "v:int" "v:bool") both == none
#guard tally (pair.replace "v:int,w:" "v,w:") both == none
#guard (Jobs.error (client "1,c.helper" (library.replace "work::" "@(unused) work::"))).any
  (·.rule == "attr-unused")
#guard (Jobs.error (client "f=c.helper,x=1" (library.replace "helper::" "@(unused) helper::"))).any
  (·.rule == "attr-unused")
-- A displaced query cannot cause a conversion on a different binding
-- with the same spelling or on a field label. The earlier parameter is
-- the one in scope at this default, even with reversed named arguments.
def masked := (via "put").replace "f:$F" "put:$F" |>.replace "of(f(" "of(put("
  |>.replace "return f(x)" "return put(x)"
#guard succeeds masked "v:=apply(put=plus,R=int,x=41)"
#guard succeeds ((via "peek").replace "read=peek,a=empty()" "peek=put,a=empty()") overrideR
#guard loss ((via "put").replace "read=put,a=empty()" "a=empty(),read=put") overrideR ==
  some ("put","a")
#guard loss ((via "put").replace "read=put,a=empty()" "a=empty(),read=put") overrideR "run" ==
  some ("put","a")


-- A compile-time choice forms only its selected arm. Reading the
-- other arm for permissions would reject an absent conversion.
def branch (condition : String) :=
  (via "put").replace "use(read=put,a=empty())" ("use(empty(),put) when " ++ condition ++ " else 1")
#guard succeeds (branch "false") natural
#guard succeeds (branch "false") overrideR
#guard loss (branch "true") natural == some ("put","a")
#guard loss (branch "true") overrideR == some ("put","a")


end Production.Standard.General.Source.Raw.Tests.QueryInstanceCases
