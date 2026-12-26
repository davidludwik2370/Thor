import P3GeneralSourceCheckCases
import P3GeneralSourceContracts

namespace Production.Standard.General.Source.Raw.Tests.ContractCases
open Sequence.Fold Check
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def reports (source : Option Universe) : Option (List Cause) := do
  let s ← source
  let a := Question.answers (← Question.solve s)
  let ms ← entries s a cmd
  guard (Ownership.required ms && Check.closed ms && noAlloc a ms)
  match Ownership.check a ms with
  | .invalid c cs => some (c::cs)
  | .ready => some []
  | .incomplete => none

def issue (proc : String) (body := "") :=
  (reports (exampleOf (proc ++ "\nmain::proc(){" ++ body ++ "}"))).map (·.map Cause.rule)

def read := "@(contract={.read(xs)}) show::proc(xs:[]int)->int{return xs[0]}"
def write := "@(contract={.write(xs)}) put::proc(xs:[]int){xs[0]=1}"
def consume := "@(contract={.consume(xs)}) drop::proc(xs:[]int){delete(xs)}"
def choose := "@(contract={.consume(xs) if ok}) maybe::proc(xs:[]int,b:bool)->(ok:bool){if b{delete(xs);return true};return false}"
def borrow := "@(contract={.read(xs),.return_view(xs)}) tail::proc(xs:[]int)->[]int{return xs[1:]}"
def alloc := "@(contract={.return_owned}) build::proc(n:int)->[]int{return make([]int,n)}"
def pass := "@(contract={.take(xs),.return_owned}) move::proc(xs:[]int)->[]int{return xs}"
def caller := "xs:=make([]int,3);"
def suffix := "@(contract={.read(xs), .return_view(xs)})
suffix :: proc(xs: []int) -> []int {
    if len(xs) < 2 { return xs }
    return suffix(xs[1:])
}"
def ex := "@(contract={.exclusive(xs),.return_view(xs)}) keep::proc(xs:[]int)->[]int{return xs}"
def clash := "@(contract={.exclusive(a),.read(b)}) both::proc(a,b:[]int){}"
def transitive := read ++ "\n" ++ "@(contract={.read(xs)}) next::proc(xs:[]int)->int{return show(xs)}"
def forward := consume ++ "\nrelay::proc(ys:[]int){drop(ys)}"
def guarded := choose.replace "if b{delete(xs);return true};return false" "if b{delete(xs);ok=true};return"
def negative := choose.replace "if ok" "if !ok" |>.replace "return true};return false" "return false};return true"
def conditional := "@(contract={.read(xs),.return_view(xs)}) pick::proc(xs:[]int,b:bool=true)->[]int{if b{return xs};return xs[1:]}"
def member := "xs:=make([]int,2);ys:=make([]int,2);"
def count := "@(contract={.consume(a),.read(b)}) count::proc(a,b:[]int)->int{defer delete(a);return b[0]}"
def poly := "@(contract={.read(xs)}) size::proc(xs:$T)->int{return len(xs)}"
def wrapper := write ++ "\n@(contract={.read(xs)}) test::proc(xs:[]int){put(xs)}"
def copyBoth := "@(contract={.read(src),.write(dst)}) copyBoth::proc(src,dst:[]int){copy(dst,src)}"
def loop := "@(contract={.write(xs)}) increment::proc(xs:[]int){for i:=0;i<len(xs);i+=1{xs[i]+=1}}"
def xor := "@(contract={.read(a),.read(b),.return_view(a,b)}) choose::proc(a,b:[]int,left:bool)->[]int{if left{return a};return b}"
def late := "@(contract={.consume(xs)}) release::proc(xs:[]int)->int{delete(xs);return 0}"
def aggregate := "Box::struct{data:[]int}\n@(contract={.read(x.data)}) show::proc(x:Box){}"
def missing := "@(contract={.read(unknown)}) f::proc(xs:[]int){}"
def bad := "@(contract={.read(xs)}) bad::proc(xs:[]int){xs[0]=1}"
def gone := "when false {" ++ bad ++ "}"

-- Uncalled bodies, transitive effects and projected access
#guard issue read == some []
#guard issue write == some []
#guard issue consume == some []
#guard issue borrow == some []
#guard issue (write.replace ".write" ".read") == some ["contract-read"]
#guard issue (consume.replace "delete(xs)" "") == some ["contract-consume"]
#guard issue (consume.replace "delete" "defer delete") == some []
#guard issue (borrow.replace "xs[1:]" "make([]int,2)") == some ["contract-return-view"]
#guard issue (write.replace "xs:[]" "#ro xs:[]") == none
#guard issue (write.replace "xs:[]" "#ro xs:[]" |>.replace "xs[0]=1" "") == some []
#guard issue (read.replace "xs:[]" "#ro xs:[]") == some []
#guard issue (consume.replace "xs:[]" "#ro xs:[]") == none
#guard issue (read.replace "xs:[]int" "xs:$T") (caller ++ "x:=show(xs);delete(xs)") == some []
#guard issue (write.replace ".write" ".read" |>.replace "xs[0]" "y:=xs[:];y[0]") ==
  some ["contract-read"]

-- Borrowed and transferred values at calls and on return
#guard issue read (caller ++ "x:=show(xs);delete(xs)") == some []
#guard issue write (caller ++ "put(xs);delete(xs)") == some []
#guard issue (read ++ "\n" ++ consume) (caller ++ "alias:=xs;drop(xs);x:=show(alias)") ==
  some ["contract-check"]
#guard issue consume (caller ++ "drop(xs);delete(xs)") == some ["contract-check"]
#guard issue consume (caller ++ "drop(xs[:])") == some ["contract-check"]
#guard issue consume (caller ++ "drop(xs)") == some []
#guard issue consume "xs~:=make([]int,3);drop(xs)" == none
#guard issue borrow (caller ++ "ys:=tail(xs);x:=ys[0];delete(xs)") == some []
#guard issue borrow (caller ++ "ys:=tail(xs);delete(xs);x:=ys[0]") == some ["contract-check"]
#guard issue borrow (caller ++ "ys:=tail(xs);delete(ys)") == some ["contract-check"]
#guard issue alloc "xs:=build(2);delete(xs)" == some []
#guard issue alloc "xs:=build(2)" == some ["contract-return-owned"]
#guard issue alloc "xs~:=build(2)" == some []
#guard issue alloc "xs:=build(2);defer delete(xs)" == some []
#guard issue pass (caller ++ "ys:=move(xs);delete(ys)") == some []
#guard issue pass (caller ++ "ys:=move(xs);delete(xs)") == some ["contract-check"]

-- Guarded transfers. Copies retain the old result when its name changes.
#guard issue choose == some []
#guard issue choose (caller ++ "ok:=maybe(xs,true);if !ok{delete(xs)}") == some []
#guard issue choose (caller ++ "ok:=maybe(xs,false);if ok{delete(xs)}") == some ["contract-check"]
#guard issue (choose.replace "if ok" "if !ok") == some ["contract-guard"]

-- Recursion, disjointness, argument order, named results and forwarding
#guard issue suffix "values ~:= make([]int, 3);values[2] = 42;last :> suffix(values);n:=last[0]" ==
  some []
#guard issue ex (caller ++ "ys:=keep(xs);ys[0]=1;delete(xs)") == some []
#guard issue ex (caller ++ "ys:=keep(xs);xs[0]=1;ys[0]=2;delete(xs)") == some ["contract-exclusive"]
#guard issue clash (caller ++ "both(xs,xs);delete(xs)") == some ["contract-check"]
#guard issue clash (member ++ "both(xs,ys);delete(xs);delete(ys)") == some []
#guard issue transitive == some []
#guard issue forward (caller ++ "relay(xs)") == some []
#guard issue forward (caller ++ "relay(xs);delete(xs)") == some ["contract-check"]
#guard issue guarded == some []
#guard issue negative == some []
#guard issue negative (caller ++ "ok:=maybe(xs,false);if ok{delete(xs)}") == some []
#guard issue negative (caller ++ "ok:=maybe(xs,false);if !ok{delete(xs)}") == some ["contract-check"]
#guard issue conditional (caller ++ "v:=pick(xs);a:=v[0];delete(xs)") == some []
#guard issue conditional (caller ++ "v:=pick(b=false,xs=xs);a:=v[0];delete(xs)") == some []
#guard issue count (member ++ "a:=count(b=ys,a=xs);delete(ys)") == some []
#guard issue count (member ++ "a:=count(b=ys,a=xs);delete(xs)") == some ["contract-check"]
#guard issue poly (caller ++ "a:=size(xs);delete(xs)") == some []
#guard issue wrapper == some ["contract-read"]
#guard issue (wrapper.replace ".read(xs)" ".write(xs)") == some []

-- Scope exit, alias release and invalidated results
#guard issue (write.replace ".write" ".read" |>.replace "xs[0]=1" "when false{xs[0]=1}") == some []
#guard issue (consume.replace "delete(xs)" "if true {defer delete(xs)}") == some []
#guard issue (consume.replace "delete(xs)" "a:=xs; defer delete(a)") == some []
#guard issue (consume.replace "delete(xs)" "a:=xs; defer delete(a); delete(xs)") ==
  some ["contract-check"]
#guard issue (consume.replace "delete(xs)" "defer delete(xs);return") == some []
#guard issue (consume.replace "delete(xs)" "defer delete(xs);defer delete(xs)") ==
  some ["contract-check"]
#guard issue (consume.replace "delete(xs)" "if xs[0]==1{delete(xs);return};delete(xs)") == some []
#guard issue (pass.replace "return xs" "return xs[:]") == some ["contract-take"]
#guard issue (pass.replace ".take" ".read") == some ["contract-read"]
#guard issue (pass.replace "return xs" "defer delete(xs);return xs") == some ["contract-return-owned"]
#guard issue (alloc.replace "return make([]int,n)" "x~:=make([]int,n);return x") == none
#guard issue read (caller ++ "if true{defer delete(xs)};x:=show(xs)") == some ["contract-check"]
#guard issue read (caller ++ "if true{defer delete(xs);x:=show(xs)}") == some []

-- The same rights apply to bulk operations and scalar updates.
#guard issue copyBoth == some []
#guard issue (copyBoth.replace ".write(dst)" ".read(dst)") == some ["contract-read"]
#guard issue (copyBoth.replace "copy(dst,src)" "copy(src,dst)") == some ["contract-read"]
#guard issue loop == some []
#guard issue (loop.replace ".write" ".read") == some ["contract-read"]
#guard issue (write.replace ".write" ".read" |>.replace "xs[0]=1" "xs[0]+=1") ==
  some ["contract-read"]
#guard issue xor == some []
#guard issue (xor.replace ".return_view(a,b)" ".return_view(a)") == some ["contract-return-view"]
#guard issue xor (member ++ "ys2:=choose(xs,ys,true);delete(ys);a:=ys2[0];delete(xs)") == some []
#guard issue xor (member ++ "ys2:=choose(xs,ys,false);delete(ys);a:=ys2[0];delete(xs)") ==
  some ["contract-check"]
#guard issue (late ++ "\n@(contract={.read(xs)}) f::proc(xs:[]int,n:int){}") (caller ++ "f(xs,release(xs))") ==
  some ["contract-check"]

-- Check all callers and avoid accepting incomplete declarations.
#guard issue aggregate == none
#guard issue missing == none
#guard issue (read ++ "\n" ++ gone) == some []
#guard issue (poly ++ "\n" ++ read) == none
#guard issue (read ++ "\ninner::proc(){xs:=make([]int,1);delete(xs);v:=show(xs)}") ==
  some ["contract-check"]
#guard issue (alloc.replace "return make([]int,n)" "v:=make([]int,n);return v") == some []
#guard issue alloc "p:=build(1);q:=p;delete(q)" == some []
#guard issue alloc "p:=build(1);q:=p;delete(p);delete(q)" == some ["contract-check"]
#guard issue (write.replace ".write" ".read" |>.replace "xs[0]=1" "defer xs[0]=1") == none
#guard issue (read.replace ".read" ".write") "xs~:>make([]int,3);v:=show(xs)" ==
  some ["binding-slice"]
#guard issue (read.replace ".read" ".write" |>.replace "xs:[]" "#ro xs:[]") "xs~:>make([]int,3);v:=show(xs)" ==
  some []
#guard issue (consume.replace "delete(xs)" "for i:=0;i<1;i+=1{delete(xs)}") == none
#guard issue (pass ++ "\n" ++ consume) (caller ++ "ys:=move(xs);drop(ys)") == some []
#guard issue (pass ++ "\n" ++ consume) (caller ++ "ys:=move(xs);drop(xs)") == some ["contract-check"]
#guard issue (choose.replace "return false" "delete(xs);return false") == some ["contract-guard"]
#guard issue (choose.replace "return false" "return true") == some ["contract-guard"]
#guard issue (choose.replace "if ok" "if missing") == none
#guard issue choose (caller ++ "ok:=maybe(xs,true);other:=ok;ok=false;if !other{delete(xs)}") ==
  some []
#guard issue choose (caller ++ "ok:=maybe(xs,true);ok=false;if !ok{delete(xs)}") ==
  some ["contract-check"]

end Production.Standard.General.Source.Raw.Tests.ContractCases
