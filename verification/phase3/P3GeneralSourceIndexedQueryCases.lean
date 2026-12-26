import P3GeneralSourceQueryInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.IndexedQueryCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask)
open DependentRequestCases (observed query mainCalls)
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 36000

-- The selected interface, provider and another structurally identical
-- interface deliberately use three different sets of names.
def table := "F::proc(n:int)->(a:int,b:bool)
G::proc(k:int)->(flag:int,done:bool)
values::proc(x:int)->(z:int,y:bool){return x,true}
get::proc()->int{return get()}
"
def call := "[1]F{values}[get()](get())"
def shape := some (Ground.aggregate "struct" [("a",.native "int"),("b",.native "bool")])
def other := some (Ground.aggregate "struct" [("flag",.native "int"),("done",.native "bool")])
def result (expr : String) (src := table) := DependentRequestCases.observed (query src expr)

#guard result call == shape
#guard result ("(" ++ call ++ ")") == shape
#guard result "[1]F{values}[0](n=1)" == shape
#guard result "[1]G{values}[0](k=1)" == other
#guard result "[1]F{values}[0](x=1)" == none
#guard result "[1]G{values}[0](n=1)" == none
#guard result "[1]F{values}[0](false)" == none
#guard result "[1]F{values}[true](1)" == none
#guard result "[1]F{values}[1](1)" == none
#guard result "[1]F{values}[get()](false)" == none
#guard result "[1]F{values}[get()]" == none
#guard result "[1]F{values}[get()]()" == none
#guard result "[]F{values}[get()](get())" == shape
#guard result "[1]Alias{values}[0](1)" (table ++ "Alias::F\n") == shape
#guard result "Table{values}[0](1)" (table ++ "Table::[1]F\n") == shape
#guard result "[1]F{values}[0](1)" (table.replace "x:int" "x:bool") == none
#guard result "[1]F{values}[0](1)" (table.replace "y:bool" "y:int") == none
#guard result "plus([2]int{1,2}[get()])" == some (.native "int")
#guard result "plus([2]int{1,2}[2])" == none
#guard result "plus([2]int{1,2}[1.25])" == none
#guard result "plus([2]int{1,2}[false])" == none
#guard result "plus([2]bool{true,false}[get()])" == none

def scalar := "H::proc(q:int)->int
bad::proc(p:int)->int{return bad(p)}
index::proc()->int{return index()}
"
def selectH (idx := "index()") (arg := "index()") := "[1]H{bad}[" ++ idx ++ "](" ++ arg ++ ")"
def localUse (idx := "index()") (arg := "index()") :=
  "r:" ++ ask (selectH idx arg) ++ "=42"
#guard result (selectH "index()") scalar == some (.native "int")
#guard mainCalls (input scalar (localUse "index()")) == some 0
#guard succeeds scalar (localUse "index()") "run"
#guard succeeds scalar (localUse "index()") "vet"
#guard succeeds scalar (localUse "index()") "build"
#guard succeeds scalar (localUse "-1")
#guard (Jobs.out (input scalar (localUse "-1") "build" ["--odin-compatible"])).isNone
#guard (Jobs.out (input scalar (localUse "-2"))).isNone
#guard (Jobs.out (input scalar (localUse "1"))).isNone
#guard (Jobs.out (input scalar (localUse "false"))).isNone
#guard (Jobs.out (input scalar (localUse "index()" "false"))).isNone

#guard badAt scalar (localUse "false") "false"
#guard badAt scalar (localUse "3") "3"
#guard badAt scalar (localUse "-2") "-2"
#guard badAt scalar (localUse "index()" "false") "false"
#guard badAt scalar (localUse "index()" "p=1") (ask (selectH "index()" "p=1")) "call-query"

-- The index and actual can each mention a local address. Reading
-- that address for formation still requires the source permission.
def mark := "mark::proc(p:^int)->int{p^+=1;return 0}\n"
def addresses (op := ":=") := "n" ++ op ++ "0;" ++ localUse "mark(&n)" "mark(&n)" ++
  ";if n!=0||r!=42{spin()}"
#guard succeeds (scalar ++ mark) (addresses ":=") "run"
#guard succeeds (scalar ++ mark) (addresses ":=") "vet"
#guard (Jobs.out (input (scalar ++ mark) (addresses ":>"))).isNone
#guard (Jobs.out (input scalar (localUse "index()" "missing()"))).isNone
#guard succeeds scalar (localUse "index()" "q=index()")
#guard succeeds scalar (localUse "0" "q=index()")
#guard succeeds (scalar ++ "@private Other::[1]H\n") "r:ti.result_type_of(Other{bad}[index()](index()))=42"

def nonRecursive := (scalar.replace "return bad(p)" "return p").replace "return index()" "return 0"
def denied := nonRecursive.replace "bad::" "@(unused) bad::"
#guard succeeds (nonRecursive.replace "bad::" "@(unused) bad::") ""
#guard succeeds (nonRecursive.replace "index::" "@(unused) index::") ""
#guard ExaminedCases.forbidden denied (localUse "index()")
#guard ExaminedCases.forbidden (nonRecursive.replace "index::" "@(unused) index::") (localUse "index()")
#guard ExaminedCases.forbidden (nonRecursive.replace "index::" "@(unused) index::") (localUse "0")
#guard succeeds scalar "r:ti.result_type_of([1]H{nil}[index()](index()))=42"
#guard result "[1]F{nil}[0](n=0)" == shape
#guard result "[1]F{values}[0](n=0)" (table.replace "x:int" "x:string") == none
#guard succeeds (scalar ++ "Other::[1]H\n") "r:ti.result_type_of(Other{bad}[index()](index()))=42"
#guard (Request.api (input (scalar ++ "Other::[1]H\n") "")).any (fun x =>
  x.reflection.contains ("Other","[1]proc(q:int)->(int)"))

end Production.Standard.General.Source.Raw.Tests.IndexedQueryCases
