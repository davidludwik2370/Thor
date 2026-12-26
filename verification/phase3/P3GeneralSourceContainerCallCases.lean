import P3GeneralSourceContainerCalls
import P3GeneralSourceContainerCases
import P3GeneralSourceJobCases
namespace Production.Standard.General.Source.Raw.Tests.ContainerCalls
open Sequence.Fold Check Reference.Surface.Ownership
open ContainerCases (choose drain consume pair)
def toSlot := ContainerCases.slot
def toList := ContainerCases.push
def toFixed := ContainerCases.fixed
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

def setup (decl body : String) :=
  exampleOf (decl ++ "\nmain::proc(){" ++ body ++ "}")

def plan (src : Option Universe) := do
  let s ← src
  let a := Question.answers (← Question.solve s)
  Container.program s a "/p"

def reports (src : Option Universe) : Option (List String) := do
  let p ← plan src
  match Container.inspect p with
  | .ok _ => return []
  | .error (some e) => return [e.rule]
  | .error none => none

def issue (decl body : String) := reports (setup decl body)
def debts (decl body : String) := do
  let p ← plan (setup decl body)
  let paths ← (Container.inspect p).toOption
  return paths.map fun f => (Container.outstanding p.places f).length

def owner := "row:=make([]int,3);"
def table := "a:=make([][]int,2);for i in 0..<len(a){a[i]=make([]int,1)};"
def hand := "dst:[]int;" ++ owner ++ "put(&dst,row);delete(dst)"
def loop := "for item in list {delete(item)}"
def action := "if !put(&list,row){delete(row)};"
def dynamic := "list:[dynamic][]int;defer delete(list);" ++ owner ++ action ++ loop
def inlineBody := "list:[dynamic;2][]int;" ++ owner ++ action ++ loop

def received := "dst:[]int;" ++ owner ++ "put(&dst,row);"
def insert := "dst:[]int;" ++ owner ++ "ready:=put(&dst,row,"
def guarded := insert ++ "true);if ready{delete(dst)}else{delete(row)}"
def second := "second:=make([]int,1);put(&dst,second);delete(dst)"
def two := "a:[]int;b:[]int;x:=make([]int,2);y:=make([]int,1);"
def share := two ++ "put(&a,&b,x,y);delete(a);delete(b)"
def oneOfTwo := two ++ "ok:=put(&a,&b,x,y,true);if ok {delete(a);delete(y)}else{delete(b);delete(x)}"
def array := "list:[dynamic;1][]int;" ++ owner ++ action
def last := "other:=make([]int,1);if !put(&list,other){delete(other)};" ++ loop
def tiny := toFixed.replace "; 2" ";1"
def after := "list:[dynamic][]int;defer delete(list);" ++ owner ++ action ++ last
def shadow := "unrelated::proc(x:int)->int{return x}\n"
def innerBlock := "dst:[]int;{row:=make([]int,3);put(&dst,row)};delete(dst)"

def command (decl body : String) (act := "build") :=
  Request.files (decl ++ "\nmain::proc(){" ++ body ++ "}") act
def rejected (decl body : String) (act := "build") :=
  (Jobs.error (command decl body act)).map fun e => (e.rule,e.location.2,e.related.map Prod.snd)

#guard debts toSlot hand == some [0]
#guard debts toSlot (hand.replace "row:=" "row:>") == some [0]
#guard debts (shadow ++ toSlot) hand == some [0]
#guard debts toSlot (hand.replace "delete(dst)" "dst[0]=7;delete(dst)") == some [0]
#guard debts choose guarded == some [0]
#guard debts choose (guarded.replace "true" "false") == some [0]
#guard debts choose (guarded.replace "if ready" "done:=ready;if done") == some [0]
#guard debts choose (guarded.replace "if ready" "done:=!ready;if !done") == some [0]
#guard debts pair share == some [0]
#guard debts ContainerCases.both oneOfTwo == some [0]
#guard debts ContainerCases.both (oneOfTwo.replace "true" "false") == some [0]
#guard debts drain (table ++ "put(a);delete(a)") == some [0]
#guard debts consume (table ++ "put(a)") == some [0]
#guard debts consume (table ++ "b:=a[0];b[0]=7;put(a)") == some [0]
#guard debts drain (table ++ "defer delete(a);put(a)") == some [0]
#guard debts toFixed inlineBody == some [0]
#guard debts tiny (array ++ last) == some [0]
#guard debts tiny (array ++ (last.replace "delete(other)" "defer delete(other)")) == some [0]
#guard debts tiny (array ++ (last.replace "if !put(&list,other){delete(other)}" "ok:=put(&list,other);if !ok{delete(other)}")) == some [0]
#guard debts tiny (array ++ loop) == some [0]
#guard debts (tiny.replace ";1" ";0") ((array ++ loop).replace ";1" ";0") == some [0]
#guard debts toSlot (received ++ "defer delete(dst)") == some [0]
#guard debts toList dynamic == some [0, 0]
#guard debts toList (dynamic.replace "row:=" "row:>") == some [0, 0]
#guard debts toList (dynamic.replace "delete(row)" "defer delete(row)") == some [0, 0]
#guard debts ContainerCases.reverse (dynamic.replace "!put" "put") == some [0, 0]
#guard debts ContainerCases.branches dynamic == some [0, 0]
#guard debts toList (dynamic.replace action "ok:=put(&list,row);if !ok{delete(row)};") == some [0, 0]
#guard debts toList after == some [0, 0, 0]
#guard debts ContainerCases.retry dynamic == some [0, 0, 0]
#guard debts toSlot received == some [1]
#guard debts drain (table ++ "put(a)") == some [1]
#guard debts tiny array == some [1]
#guard debts tiny (array ++ last.replace "delete(other)" "") == some [1]
#guard debts toList (dynamic.replace loop "" |>.replace "defer delete(list);" "") == some [0, 1]
#guard issue toSlot (hand.replace "dst:[]int" "dst:=make([]int,1)") == some ["contract-owns"]
#guard issue toSlot (received ++ second) == some ["contract-owns"]
#guard issue choose (guarded.replace "dst:[]int" "dst:=make([]int,1)" |>.replace "true" "false") == some ["contract-owns"]
#guard issue toSlot (hand.replace "delete(dst)" "delete(row)") == some ["contract-take"]
#guard issue toSlot (hand.replace "delete(dst)" "row[1]=3;delete(dst)") == some ["contract-take"]
#guard issue toSlot (hand.replace "put(" "defer delete(row);put(") == some ["contract-take"]
#guard issue toList (dynamic.replace "!put" "put") == some ["contract-take"]
#guard issue toList (dynamic.replace action "ok:=put(&list,row);delete(row);") == some ["contract-take"]
#guard issue toFixed (inlineBody.replace action "ok:=put(&list,row);delete(row);") == some ["contract-take"]
#guard issue choose (guarded.replace "if ready" "if !ready") == some ["contract-take"]
#guard issue drain (table ++ "put(a);put(a);delete(a)") == some ["contract-drain"]
#guard issue drain (table ++ "put(a);delete(a[0]);delete(a)") == some ["contract-drain"]
#guard issue drain (table ++ "b:=a[0];put(a);b[0]=1;delete(a)") == some ["contract-drain"]
#guard issue drain (table ++ "put(a);b:=a[0];delete(a)") == some ["contract-drain"]
#guard issue toList (dynamic ++ ";" ++ loop) == some ["contract-drain"]
#guard issue consume (table ++ "b:=a[0];put(a);b[0]=1") == some ["contract-drain"]
#guard issue consume (table ++ "put(a);delete(a)") == some ["contract-drain"]
#guard issue consume (table ++ "put(a);b:=a[0]") == some ["contract-drain"]
#guard issue consume (table ++ "put(a);put(a)") == some ["contract-drain"]
#guard issue drain (table ++ "b:=a[0];put(a);delete(a);b[0]=1") == some ["contract-drain"]
#guard debts toFixed dynamic == none
#guard debts toList inlineBody == none
#guard debts toFixed (array ++ last) == none
#guard debts tiny (array ++ loop ++ ";delete(list)") == none
#guard debts toSlot (owner ++ "put(&row,row)") == none
#guard debts pair (share.replace "&b" "&a") == none
#guard debts toSlot (owner ++ "other:=make([]int,1);put(row,other)") == none
#guard debts toSlot (hand.replace "row:=" "row:>" |>.replace "put(" "row[0]=7;put(") == none
#guard debts toSlot (hand.replace "put(" "unknown(") == none
#guard debts toSlot innerBlock == none
#guard debts (shadow ++ toSlot) ("value:=unrelated(1);" ++ hand) == none
#guard debts ("delete::proc(v:[]int){}\n" ++ toSlot) hand == none
#guard debts toList (dynamic.replace loop "") == none
#guard rejected (toSlot.replace "dst^=xs" "") "" == some ("contract-owns", (15, 49), [])
#guard rejected (toSlot.replace "dst^=xs" "") "" "run" == some ("contract-owns", (15, 49), [])
#guard rejected (toSlot.replace "dst^=xs" "") "" "vet" == some ("contract-owns", (15, 49), [])
#guard rejected toSlot (hand.replace "delete(dst)" "delete(row)") == some ("contract-take", (154, 157), [(133, 146)])
#guard rejected toSlot (hand.replace "delete(dst)" "delete(row)") "run" == some ("contract-take", (154, 157), [(133, 146)])
#guard rejected toSlot (hand.replace "delete(dst)" "delete(row)") "vet" == some ("contract-take", (154, 157), [(133, 146)])
#guard rejected toSlot (hand.replace "dst:[]int" "dst:=make([]int,1)") == some ("contract-owns", (147, 150), [(142, 155)])
#guard rejected toList (dynamic.replace "if !put" "if put") == some ("contract-take", (236, 239), [(214, 228)])
#guard rejected toList (dynamic.replace "if !put" "if put") "run" == some ("contract-take", (236, 239), [(214, 228)])
#guard rejected toList (dynamic.replace "if !put" "if put") "vet" == some ("contract-take", (236, 239), [(214, 228)])
#guard (Jobs.sample (command toList (dynamic.replace "row:=" "row:>"))).isNone
#guard rejected drain (table ++ "b:=a[0];put(a);b[0]=1;delete(a)") == some ("contract-drain", (172, 176), [(165, 171)])
#guard rejected drain (table ++ "b:=a[0];put(a);b[0]=1;delete(a)") "run" == some ("contract-drain", (172, 176), [(165, 171)])
#guard rejected drain (table ++ "b:=a[0];put(a);b[0]=1;delete(a)") "vet" == some ("contract-drain", (172, 176), [(165, 171)])
#guard rejected drain (table ++ "put(a);put(a);delete(a)") == some ("contract-drain", (168, 169), [])
#guard rejected (drain.replace "for x in xs {delete(x)}" "") "" == some ("contract-drain", (25, 35), [(48, 50)])
#guard rejected (toList.replace "==1" "==0") "" == some ("contract-owns", (15, 61), [])
#guard rejected (consume.replace "defer delete" "delete") "" == some ("contract-consume", (25, 37), [(50, 52)])
#guard rejected (pair.replace "a^=x;b^=y" "a^=y;b^=x") "" == some ("contract-owns", (15, 65), [])
-- The guide's conditional transfer, with the immutable source owner.
def guide := "@(contract={
    .take(data) if ok,
    .owns(list, data) if ok,
})
push :: proc(list: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(list, data) == 1
}"
def useGuide := "list: [dynamic][]int
    defer delete(list)
    row :> make([]int, 3)
    if !push(&list, row) { delete(row) }
    for item in list { delete(item) }"
#guard debts guide useGuide == some [0,0]
#guard issue guide (useGuide.replace "if !push" "defer delete(row); if !push" |>.replace "{ delete(row) }" "{}") ==
  some ["contract-take"]
#guard debts (toFixed.replace "; 2" ";1+1") inlineBody == some [0]
#guard debts ("N :: 2\n" ++ toFixed) (inlineBody.replace ";2" ";N") == some [0]
#guard debts ("N :: 2\n" ++ toFixed) (inlineBody.replace ";2" ";N+1") == none
#guard issue (toSlot ++ "\nwhen false {delete::proc(){}}") hand == some []
#guard reports (variants [("a.thor","package main\n" ++ toSlot ++ "\n"),
    ("b.thor","package main\nmain::proc(){" ++ hand ++ "}\n")]) == some []
#guard reports (variants [("a.thor","package main\n@private " ++ toSlot ++ "\n"),
    ("b.thor","package main\nmain::proc(){" ++ hand ++ "}\n")]) == some []
#guard reports (variants [("a.thor","package main\n@(private=\"file\") " ++ toSlot ++ "\n"),
    ("b.thor","package main\nmain::proc(){" ++ hand ++ "}\n")]) == none
#guard reports (variants [("a.thor","package main\n" ++ toSlot ++ "\n"),
    ("b.thor","package main\nmain::proc(){" ++ received ++ "delete(row)}\n")]) == some ["contract-take"]

-- The projected trace is useful even though the command still needs
-- runtime representations. A fixed list can never issue a grow request.
def growth (decl body : String) : Option (List Nat) := do
  let p ← plan (setup decl body)
  let paths ← (Container.inspect p).toOption
  return paths.map fun (f : Contracts.Rows.Caller.Frame) => f.code.countP (fun op => match op with | .grow .. => true | _ => false)

#guard growth toList dynamic == some [0,1]
#guard growth toFixed inlineBody == some [0]
#guard growth tiny (array ++ last) == some [0]
#guard growth toList after == some [0,1,1]

end Production.Standard.General.Source.Raw.Tests.ContainerCalls
