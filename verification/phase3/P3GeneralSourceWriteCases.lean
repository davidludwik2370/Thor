import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.WriteCases
open PartC Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

-- Mark the two expected spans independently of the parser. Offsets
-- include the package line and count original UTF-8 bytes.
def marked (before name between target after : String) (cmd := "build")
    (flags : List String := []) (rule := "binding-immutable") :=
  let first := "package main\n" ++ before
  let prior := first ++ name ++ between
  let decl := ("/p/main.thor",first.utf8ByteSize,(first ++ name).utf8ByteSize)
  let use := ("/p/main.thor",prior.utf8ByteSize,(prior ++ target).utf8ByteSize)
  let input := files (before ++ name ++ between ++ target ++ after) cmd "" "" flags
  Jobs.error input == some ⟨"check",rule,use,[decl]⟩

def write (before name between target after : String) (cmd := "build")
    (flags : List String := []) :=
  marked ("main :: proc() {" ++ before) name between target (after ++ "}") cmd flags

def clean (lines : String) (cmd := "build") :=
  Jobs.out (files ("main :: proc() {" ++ lines ++ "}") cmd) == Jobs.expected []

#guard write "" "x" " :> 0; " "x" " = 2"
#guard write "" "x" ":int > 0; " "x" "+=2" "run"
#guard write "/* λ */ " "x" ":>1;defer " "x" "=42" "vet"
#guard write "" "x" ":>1; " "x" " = 2" "build" ["-disable-assert"]
#guard write "a," "b" ":>1,2; _," "b" "=3,4"
#guard write "" "a" ",b:>1,2; " "a" ",b=b,a"
#guard write "x:=1;{" "x" ":>x+1;" "x" "+=1}"
#guard write "" "x" ":>1;{x:=1;x+=2};" "x" "=0"
#guard write "" "x" ":>1;when true {" "x" "=2}"
#guard write "" "x" ":>1;if false {" "x" "=2}"
#guard write "if " "x" ":>1;x>0 { " "x" "=3 }"
#guard write "" "x" ":>0;if " "x" "=1;true {}"
#guard write "for " "i" ":>0;i<2;" "i" "+=1{}"
#guard write "" "a" ":>[1,2];" "a[-1]" "+=1"
#guard write "" "a" ":>[1,2];" "a[:][0]" "=7"
#guard write "a:=[1,2];" "v" ":>a[:];" "v[1:][0]" "=1"
#guard write "" "a" ":>[1,2];i:=0;i," "a[i]" "=1,0"
#guard marked "P::struct{x:int}\nmain::proc(){" "p" ":>P{};" "p.x" "=1}"

-- A failure in an active, unused procedure is still mandatory.
#guard marked "unused::proc(){" "x" ":>1;" "x" "=2}\nmain::proc(){}"
#guard clean "x:>1;{x:=x+1;x+=1}"
#guard clean "x:=1;{x:>1;_=x};x+=1" "vet"
#guard clean "when false {x:>1;x=2}"
#guard clean "a:>[1,2];b:=a;b[-1]=3" "run"
#guard clean "a:=[1,2];v:>a[:];a[0]=9;_=v"
#guard clean "i:>1;a:=[1,2];a[i]=3"
#guard clean "a:=1;p:>&a;p^=42"

-- Check the selected specialization, including a second frontier
-- reached through a forwarding generic. A well-formed header alone
-- cannot activate an unused template's body.
def generic := "@private set::proc(arg:$T){"
def body := "local:>arg;local=arg}\n"
def callSet := "main::proc(){set(42)}"
#guard marked generic "local" ":>arg;" "local" "=arg}\nmain::proc(){set(42)}"
#guard marked generic "local" ":>arg;" "local"
  "=arg}\n@private pass::proc(x:$T){set(x)}\nmain::proc(){pass(42)}" "vet"
#guard Jobs.out (files (generic ++ body ++ "main::proc(){}")) == Jobs.expected []
#guard Jobs.out (files (generic ++ body.replace ":>" ":=" ++ callSet)) == Jobs.expected []

-- A missing expression and a parameter permission problem carry no
-- evidence of a frozen local. Neither can borrow the nearby witness.
#guard (Jobs.sample (files "main::proc(){x:>1;missing=2}")).isNone
#guard (Jobs.sample (files "f::proc(a:int){x:>1;a=2}\nmain::proc(){}")).isNone

-- Cross-file causes are relative to the original defining file.
def imported (cmd : String) := files "import m \"calc\"\nmain::proc(){m.change()}" cmd
  "package calc\nchange::proc(){x:>1;x=2}\n"
def causeAt (cmd : String) := (Jobs.error (imported cmd)).map
  fun e => (e.phase,e.rule,e.location,e.related)
def importedCause : Option (String × String × Site × List Site) :=
  some ("check","binding-immutable",("/p/calc/math.thor",33,34),[("/p/calc/math.thor",28,29)])
#guard causeAt "build" == importedCause
#guard causeAt "run" == importedCause
#guard causeAt "vet" == importedCause
#guard marked "@private set::fn(arg:$T)->T{" "local" ":>arg;" "local"
    "=arg;local}\nmain::proc(){z:=#run set(42)}" "run"
#guard marked "@private set::proc(arg:$T){" "local" ":>arg;" "local"
    "=arg}\nmain::proc(){set(42)}" "build" ["--run-timeout=0.5"]


-- Forming an address requires write permission even when nobody
-- dereferences the result. Preserve both original sites, including
-- multi-byte prefixes, nested calls, and inactive compile-time arms.
#guard write "" "x" ":>1;p:=&" "x" ""
#guard write "/* π */ " "x" ":int > 1;p:^int=&" "x" "" "run"
#guard write "" "x" ":>1;if false {p:=&" "x" "}" "vet"
#guard write "" "a" ":>[1,2];p:=&" "a[1]" ""
#guard write "" "a" ":>[1,2];for &v in " "a" " {v+=1}"
#guard marked "f::proc()->^int{" "x" ":>1;return &" "x" "}\nmain::proc(){}"
#guard marked "f::proc(p:^int){}\nmain::proc(){" "x" ":>1;f(&" "x" ")}"
#guard clean "x:>1;when false {p:=&x}"
#guard clean "x:>1;{x:=1;p:=&x;p^=2}"
#guard clean "x:=1;p:>&x;p^=2"

def access (before name between target after : String) (cmd := "build") :=
  marked before name between target after cmd [] "binding-slice"

def put := "put::proc(x:[]int){x[0]=1}\n"
def pfx := "main::proc(){a:=[1,2];"
#guard access (put ++ pfx) "v" ":>a[:];put(" "v" ")}"
#guard access (put ++ pfx) "v" ":>a[:];put(" "v[1:]" ")}" "vet"
#guard access ("put::proc(#mut x:[]int){}\n" ++ pfx) "v" ":>a[:];put(" "v" ")}" "run"
#guard access ("put::proc(src,dst:[]int){copy(dst,src)}\n" ++ pfx)
  "v" ":>a[:];put(dst=" "v" ",src=a[:])}"
#guard access (put ++ "send::proc(x:[]int){put(x)}\n" ++ pfx) "v" ":>a[:];send(" "v" ")}"
#guard access (put ++ "tail::proc(x:[]int)->[]int{return x[1:]}\n" ++ pfx)
  "v" ":>a[:];put(" "tail(v)" ")}"
#guard access pfx "v" ":>a[:];copy(" "v" ",a[:])}"
#guard access pfx "v" ":>a[:];w:=" "v[1:]" "}"
#guard access pfx "v" ":>a[:];for &x in " "v" " {x=2}}"
#guard access "f::proc(#ro " "v" ":[]int){" "v[0]" "=1}\nmain::proc(){}"
#guard access ("@private put::proc(x:[]$T){x[0]=x[0]}\n" ++ pfx)
  "v" ":>a[:];put(" "v" ")}"
#guard clean "a:=[1,2];v:>a[:];copy(a[:],v);w:>v[1:];_=w"
#guard clean "a:>[1,2];b:=a;w:=b[:];w[0]=9"
def box := "Box::struct{data:[2]int}\nmain::proc(){"
#guard access box "p" ":>Box{};w:=" "p.data[:]" "}"
#guard Jobs.out (files (box ++ "p:>Box{};q:=p;w:=q.data[:];w[0]=1}")) == Jobs.expected []


-- The access directive attaches to one binder. A known mismatch
-- points to that name and the type that actually supplies the mode.
def wrongMode (before name between ty after : String) (cmd := "build") :=
  let first := "package main\n" ++ before
  let prior := first ++ name ++ between
  let binder := ("/p/main.thor",first.utf8ByteSize,(first ++ name).utf8ByteSize)
  let decl := ("/p/main.thor",prior.utf8ByteSize,(prior ++ ty).utf8ByteSize)
  let input := files (before ++ name ++ between ++ ty ++ after ++ "\nmain::proc(){}") cmd
  Jobs.error input == some ⟨"check","binding-slice",binder,[decl]⟩

#guard wrongMode "f::proc(x,#mut " "y" ":" "int" "){}"
#guard wrongMode "f::proc(#ro " "x" ",y:" "bool" "){}" "vet"
#guard wrongMode "f::proc(#ro " "x" ":" "[2]int" "){}" "run"
#guard wrongMode "f::proc(#mut " "x" ":" "[dynamic]int" "){}"
#guard wrongMode "f::proc(#mut " "x" ":" "^int" "){}"
#guard wrongMode "A::int\nf::proc(#ro " "x" ":" "A" "){}"
#guard wrongMode "f::proc(cb:proc(#mut " "x" ":" "int" ")){}"
#guard wrongMode "when true {f::proc(#mut " "x" ":" "int" "){}}"
#guard Jobs.out (files "when false {f::proc(#mut x:int){}}\nmain::proc(){}") == Jobs.expected []
#guard Jobs.out (files "A::[]int\nf::proc(#ro x:A){}\nmain::proc(){}") == Jobs.expected []
#guard Jobs.out (files "f::proc(#mut x:..int){}\nmain::proc(){}") == Jobs.expected []
#guard (Jobs.sample (files "f::proc(#mut x:Missing){}\nmain::proc(){}")).isNone


-- The diagnostic walk cannot borrow an inactive address to explain
-- a different error or report the address of the binding holding a pointer.
#guard write "" "x" ":>1;y:=1;p:=&" "x" " when true else &y"
#guard write "" "x" ":>1;y:=1;p:=&y when false else &" "x" ""
#guard clean "x:>1;y:=1;p:=&y when true else &x;p^=2"
#guard (Jobs.sample (files "main::proc(){x:>1;p:=missing when true else &x}")).isNone
#guard write "" "x" ":>1;y:=1;p:=#switch 2 {case 1:&y;case:&" "x" "}"
#guard (Jobs.sample (files "main::proc(){x:>1;p:=#switch true {case true:missing;case:&x}}")).isNone
#guard access ("put::proc(#mut x:..int){}\n" ++ pfx) "v" ":>a[:];put(.." "v" ")}"
#guard access ("put::proc(#mut x:..int){}\n" ++ pfx) "v" ":>a[:];put(x=" "v" ")}"
#guard access (put ++ "two::proc(x:[]int)->([]int,int){return x,0}\n" ++ pfx)
  "v" ":>a[:];w,_:=" "two(v)" "}"
#guard access (put ++ pfx) "v" ":>a[:];defer put(" "v" ")}"
#guard access "f::fn(#mut " "v" ":[]int)->int{" "v[0]" "=1;0}\nmain::proc(){}"


end Production.Standard.General.Source.Raw.Tests.WriteCases
