import P3GeneralSourceDataCases

namespace Production.Standard.General.Source.Raw.Tests.StartupCases
open PartC Startup RequestTests Request InitialData
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def counter := "counter:int
mark::proc \"contextless\"(v:int)->int{counter=counter*10+v;return counter}
"
def reading := "read::proc \"contextless\"()->int{return x}
"
def via (extra test : String) (cmd := "run") :=
  check (counter ++ extra) ("if " ++ test ++ "{spin()}") cmd

-- Referencing a counter does not make every writer live.
def pair := "x:=mark(1)\ny:=mark(2)"
#guard via pair "counter!=0"
#guard via pair "counter!=1||x!=1"
#guard via pair "counter!=2||y!=2"
#guard via pair "counter!=12||x!=1||y!=12"
#guard via pair "counter!=12||x!=1||y!=12" "build"
#guard via pair "counter!=12||x!=1||y!=12" "vet"
#guard via (pair ++ "\nunused::proc(){_ = x}") "counter!=2||y!=2"
#guard via (pair ++ "\nother::proc(x:int){y=x}") "counter!=2||y!=2"
#guard via (pair ++ "\nq:=x") "counter!=1||q!=1"
#guard via (pair ++ "\nq:=x+y") "counter!=12||q!=13"
#guard via "x,y:=mark(1),mark(2)" "counter!=2||y!=2"
#guard via "x,y:=mark(1),mark(2)" "counter!=12||x!=1||y!=12"
#guard via "_,x:=mark(1),mark(2)" "counter!=2||x!=2"
#guard via "x,_:=mark(1),mark(2)" "counter!=1||x!=1"
#guard via "_ := mark(1)" "counter!=0"

-- Both sides are mutable. Reading the earlier initializer's original
-- bits without following the slot would get these copies wrong.
#guard via "x:=mark(1)\nq:=counter" "counter!=1||x!=1||q!=1"
#guard via "q:=counter\nx:=mark(1)" "counter!=1||x!=1||q!=0"
#guard via "q:=counter\nx:=mark(1)\nr:=counter\ny:=mark(2)\ns:=counter"
  "q!=0||x!=1||r!=1||y!=12||s!=12"
#guard via "x:=mark(1)\nq:>counter" "counter!=1||x!=1||q!=1"
#guard via "x:=mark(1)\nq:>[counter,x+1]" "q[0]!=1||q[1]!=2"
#guard via "x:=mark(1)\nq:=counter==x" "!q||counter!=1"
#guard via "x:=mark(1)\nq:=true when true else x==1" "!q||counter!=0"
#guard via "x:>mark(1)\nq:=x" "counter!=1||q!=1"
#guard via "q:=mark(1)+mark(2)" "q!=13||counter!=12"

-- A newly ready earlier site must run before an unrelated later site.
def chain := reading ++ "k:=mark(read()+2)\nx:=mark(1)\ny:=mark(4)"
#guard via chain "counter!=134||k!=13||x!=1||y!=134"
#guard via chain "counter!=13||k!=13"
#guard via chain "counter!=14||x!=1||y!=14"
#guard via chain "counter!=4||y!=4"
#guard via (reading ++ "k:=read()\nx:=mark(1)\ny:=mark(4)") "counter!=14||k!=1||y!=14"
#guard via (reading ++ "k:=mark(read()+2)\nx:=mark(1)\ny:=mark(4)\nz:=mark(read())")
  "counter!=1341||k!=13||x!=1||y!=134||z!=1341"
#guard via (reading ++ "twice::proc \"contextless\"()->int{return read()+read()}
k:=twice()
x:=mark(3)") "k!=6||counter!=3"
#guard via "fetch::proc \"contextless\"(n:int)->int{if n>0{return fetch(n-1)};return x}
k:=fetch(2)
x:=mark(3)" "k!=3||counter!=3"
#guard via "get::proc \"contextless\"()->int{x:=4;return x}
q:=get()
x:=mark(1)" "q!=4||counter!=0"

-- Checking includes unused sites. An unmodeled call or a cycle
-- cannot be interpreted as a zero-valued variable.
#guard missing "v:=bad()\nbad::proc()->int{return 1}\nmain::proc(){}"
#guard missing "v:=absent()\nmain::proc(){}"
#guard missing "v:int=unknown\nmain::proc(){}"
#guard missing "v:int=v\nmain::proc(){}"
#guard missing "a:int=b\nb:int=a\nmain::proc(){}"
#guard missing "a:int=b\nb:int=a\nmain::proc(){_ = a}"
#guard missing (counter ++ "a:bool=mark(1)\nmain::proc(){}")
#guard missing (counter ++ "a:>mark(1)\nmain::proc(){a=3}")
#guard missing (counter ++ "a:=mark(true)\nmain::proc(){}")
#guard missing (counter ++ "a:=mark(1,2)\nmain::proc(){}")
#guard missing (counter ++ "a:=mark()\nmain::proc(){}")
#guard missing (counter ++ "a,_:int=mark(1),false\nmain::proc(){}")
#guard missing (counter ++ "a:=mark(1)\nb:>[a,a]\nmain::proc(){b[1]=3}")
#guard missing (counter ++ "a:=mark(1)\nwhen a==1 {v:=1}\nmain::proc(){}")
#guard missing (counter ++ "a:=#run mark(1)\nmain::proc(){}")
#guard missing "x:=foo()\nfoo::proc \"contextless\"()->int{return bar()}\nbar::proc()->int{return 2}\nmain::proc(){}"
#guard via (reading ++ "x:=read()") "x!=0"
#guard via (reading ++ "x:=read()+1") "x!=1"
#guard via (reading ++ "x:=read()+1\ny:=mark(x)") "counter!=1||x!=1||y!=1"
#guard via "x:=me()\nme::proc \"contextless\"()->int{x=6;return x+1}" "x!=7"
#guard via "x:=mark(1)\nq:=false && x==1" "counter!=1||q"

-- Startup and finalization roots count even without a use in main.
#guard via "x:=mark(1)\n@(init) setup::proc \"contextless\"(){counter+=x}" "counter!=2"
#guard via "x:=mark(1)\n@(fini) finish::proc \"contextless\"(){counter+=x}" "counter!=1"
#guard via "x:=mark(1)\n@(init) setup::proc \"contextless\"(){x=2}" "counter!=1"
#guard via "x:=mark(1)\nwhen false {unused:=bad()}" "counter!=1||x!=1"
#guard via "when false {x:=mark(1)}\ny:=mark(2)" "counter!=2||y!=2"

def provider := "package numbers\n" ++ counter ++ "first:=mark(1)\n"
def caller := "import \"calc\" / counter, mark
y:=mark(2)
q:=calc.counter
spin::proc \"contextless\"(){spin()}
@(init) initApp::proc \"contextless\"(){counter+=1}
main::proc(){if counter!=13||q!=12||y!=12||calc.first!=1{spin()}}"
#guard execute (files caller "run" provider) == success
#guard execute (files caller "build" provider) == success
#guard execute (files caller "vet" provider) == success

def disagrees (extra test : String) :=
  let x := files (counter ++ extra ++ "\nspin::proc(){spin()}\nmain::proc(){if " ++ test ++ "{spin()}}")
  (Data.trial host x 4).isSome && (execute x).isNone
#guard disagrees pair "counter!=12||y!=12"
#guard disagrees chain "counter!=143||k!=143||x!=1||y!=14"
#guard disagrees "x:=mark(1)\nq:=counter" "counter!=1||x!=1||q!=0"
#guard disagrees "q:=counter\nx:=mark(1)" "counter!=1||x!=1||q!=1"

-- These checks go through the public source interpretation, including
-- physical file selection, host effects and the ordinary action policy.
def full (extra test : String) (cmd := "run") (flags : List String := []) :=
  Jobs.out (files (Jobs.helpers ++ extra ++ "\nmain::proc(){if " ++ test ++ "{spin()}}")
    cmd "" "" flags)

#guard full "v:=1" "v!=1" == Jobs.expected []
#guard full "v:=2\nw:=v+1" "w!=3" "build" == Jobs.expected []
#guard full "v:=2\nw:=v+1" "w!=3" "vet" == Jobs.expected []
#guard full (counter ++ pair) "counter!=12||x!=1||y!=12" == Jobs.expected []
#guard full (counter ++ chain) "counter!=134||k!=13||x!=1||y!=134" == Jobs.expected []
#guard full (counter ++ pair) "counter!=2||y!=2" "build" == Jobs.expected []
#guard full (counter ++ pair) "counter!=2||y!=2" "vet" == Jobs.expected []
#guard full "v:=#run plus(41)" "v!=42" == Jobs.expected [42]
#guard full "v:=twice(21)" "v!=42" == Jobs.expected [42]
#guard full "v:=twice(21)" "v!=42" "build" == Jobs.expected [42]
#guard full "v:=twice(21)" "v!=42" "vet" == Jobs.expected [42]
#guard full "v:=#run twice(21)" "v!=42" "build" ["-debug"] == Jobs.expected [42]
#guard full "v:=#run twice(21)" "v!=42" "build" Jobs.required == Jobs.expected [42]
def simple := "step::proc \"contextless\"(x:int)->int{return x+1}\nv:=step(41)"
#guard full simple "v!=42" == Jobs.expected []
#guard full simple "v!=42" "run" ["-debug"] == Jobs.expected []
#guard full simple "v!=42" "run" Jobs.required == Jobs.expected []
#guard Jobs.out (files (simple ++ "\nmain::proc(){_=v}") "run" "" "" Jobs.aggressive) ==
  Jobs.expected [42]
#guard (full "v:=twice(21)" "v!=42" "build" ["-debug"]).isNone
#guard (full "v:=twice(21)" "v!=42" "build" Jobs.required).isNone
#guard (full "v:=#runtime twice(21)" "v!=42").isNone
#guard full "v:=twice(#run plus(20))" "v!=42" == Jobs.expected [21,42]
#guard full "v:>1 + #run plus(40)" "v!=42" == Jobs.expected [41]
#guard full "N::twice(21)\nv:=N" "v!=42" == Jobs.expected [42]
#guard full "v:=twice(21)\nw:=v" "w!=42" == Jobs.expected [42]
#guard full "when false {v:=#run plus(40)}\nv:=42" "v!=42" == Jobs.expected []
#guard Jobs.out (files caller "run" provider) == Jobs.expected []


-- Per-site receipts belong to the written expression. A file-variable
-- initializer, the principal body, and a live helper can each demand
-- independent jobs. A copied slot remains a runtime read.
#guard full "v:=twice(21)" "v!=twice(21)" == Jobs.expected [42,42]
#guard full "v:=2" "v!=#run plus(1)" == Jobs.expected [2]
#guard full "u:=twice(10)\nv:=#run plus(21)" "u+v!=twice(21)" == Jobs.expected [20,22,42]
#guard full "v:=twice(21)\nw:=#run plus(3)" "w+v!=46" == Jobs.expected [42,4]
#guard full "v:=1\nw:=v+#run plus(40)" "w!=42" == Jobs.expected [41]
#guard full "v:=1\nw:>v+twice(20)" "w!=41" == Jobs.expected [40]
#guard full "v:=1\nw:>twice(20)+v" "w!=41" == Jobs.expected [40]
#guard full "v:=1\nw:>twice(20)+v" "w!=41" "vet" == Jobs.expected [40]
#guard full "v:=1\nw:=twice(#run plus(18))+v" "w!=39" == Jobs.expected [19,38]
#guard full (counter ++ "v:=mark(#run plus(1))") "counter!=2||v!=2" == Jobs.expected [2]
#guard full (counter ++ "x:=mark(1)\nq:=counter+#run plus(40)") "q!=42||x!=1" == Jobs.expected [41]
#guard full "v:=1\nread::proc()->int{return v+twice(20)}" "read()!=41" == Jobs.expected [40]
#guard full "v:=2\nread::proc()->int{return v+#run plus(39)}" "read()!=42" == Jobs.expected [40]
#guard full "v:=twice(20)\nread::proc()->int{return v+#run plus(1)}" "read()!=42" "vet" ==
  Jobs.expected [40,2]
#guard full "v:=twice(20)\nread::proc()->int{return v+#run plus(1)}" "read()!=42" "build" ==
  Jobs.expected [40,2]
#guard full "v:=twice(20)\nread::proc()->int{return v+#run plus(1)}" "read()!=42" "run" ==
  Jobs.expected [40,2]
#guard full "N::twice(20)\nv:=N+#run plus(1)" "v!=42" == Jobs.expected [40,2]
#guard full "N::twice(20)\nv:=N\n@(init) setup::proc \"contextless\"(){v+=2}" "v!=42" ==
  Jobs.expected [40]
#guard full "when false {bad:=#run missing()}\nv:=twice(21)" "v!=42" == Jobs.expected [42]
#guard (full "v:=1\nx:=#run plus(v)" "x!=2").isNone
#guard (full "v:=twice(20)\nread::proc()->int{return v}" "#run read()!=40").isNone
#guard (full "v:=twice(20)\nx::v" "x!=40").isNone
#guard (full "v:=twice(20)\nwhen v==40 {q:=42}" "v!=40").isNone


end Production.Standard.General.Source.Raw.Tests.StartupCases
