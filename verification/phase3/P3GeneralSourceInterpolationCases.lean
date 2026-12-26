import P3GeneralSourceBufferTraceCases

namespace Production.Standard.General.Source.Raw.Tests.InterpolationCases
open PartC RequestTests Process Request Optionals BufferTraceCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def token := Calls.Node.mk "f\"{n:{w}d}\"" ("/p/s.thor",10,21) []
def n : Site := ("/p/s.thor",13,14)
def w : Site := ("/p/s.thor",16,17)
def int := Ground.native "int"
#guard (Slot.Print.read token [n,w] [int,int]).isSome
#guard (Slot.Print.read token [w,n] [int,int]).isNone
#guard (Slot.Print.read token [n,n] [int,int]).isNone
#guard (Slot.Print.read token [n] [int]).isNone
#guard (Slot.Print.read token [n,w] [int,.native "bool"]).isNone
#guard (Slot.Print.read token [n,w] [.native "bool",int]).isNone

-- Observe released string bytes, excluding local descriptors. The
-- named 16-byte vacant header has no payload in these examples.
def content (v : Value) := v.ty == "string" && v.references.isEmpty && v != Resolved.Core.Text.vacant
def inspectText (body : String) (src := "") (cmd := "run") (only : Option String := none) := do
  let .executable r := (← Jobs.sample (Optionals.sample src body cmd)).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  inspectWhere (fun v => content v && only.all (fun w => v.bits == ThorFrontResolve.spelling w)) 1200 q

def rendersBytes (literal expected : String) (before := "") :=
  inspectText (before ++ "x~:=" ++ literal) "" "run" (some expected) ==
    some ([expected.utf8ByteSize],.clean)
#guard rendersBytes "f\"hi\"" "hi"
-- Empty clones carry no release ticket. A scoped delete, a manual
-- delete, or forwarding an empty anonymous result all see a nil header.
#guard inspectText "s~:=f\"\";if len(s)!=0{spin()}" == some ([],.clean)
#guard inspectText "s:=f!\"\";delete(s);delete(s)" == some ([],.clean)
#guard inspectText "t:=\"\";s:=f\"{t}{t}\"" == some ([],.clean)
#guard inspectText "t:=\"\";s~:=f\"{t}x{t}\"" == some ([1],.clean)
#guard inspectText "t:=\"\";s~:=f\"{t:2s}\"" == some ([2],.clean)
#guard rendersBytes "f\"{40+2}\"" "42"
#guard rendersBytes "f\"{  n :0{w}d}\"" "0042" "n:=42;w:=4;"
#guard rendersBytes "f\"{{{n:x}}} {true:t}\"" "{2a} true" "n:=42;"
#guard rendersBytes "f\"{n:T} {n:d}\"" "int 42" "n:=42;"
#guard rendersBytes "f\"a\\nb {1+2} {3*4}\"" "a\nb 3 12"
#guard rendersBytes "f\"é{42:5d}%\"" "é   42%"
#guard rendersBytes "f!`x\\n{42}`" "x\\n42"
#guard rendersBytes "f\"{n:{1+2}d} {n:d}\"" " 42 42" "n:=42;"
#guard inspectText "v:=f\"{42}\"" == some ([],.left 1)
#guard inspectText "v:=f\"{42}\";defer delete(v)" == some ([2],.clean)
#guard inspectText "v:>f!\"{42}\";delete(v)" == some ([2],.clean)
#guard inspectText "v~:>f\"{42}\";w~:=f\"len {v:s}\"" == some ([6,2],.clean)
#guard inspectText "s:string=f\"{42}\";delete(s)" == some ([2],.clean)
#guard inspectText "a:=f\"{42}\";delete(a);delete(a)" == some ([2],.fault "release")
#guard inspectText "n:=len(f\"{42}\");if n!=2{spin()}" == some ([2],.clean)
#guard inspectText "v:=len(f!\"one\")" == some ([],.left 1)
#guard inspectText "i:=-1;x~:=f\"{42:{i}d}\"" == some ([],.trapped "width" 0)
#guard Optionals.gap "" "x~:=f\"{true:d}\""
#guard Optionals.gap "" "x~:=f\"{1:{true}d}\""
#guard Optionals.gap "" "x~:=f\"{1:^^d}\""
#guard Optionals.gap "" "x:int=f\"{1}\""
#guard Optionals.gap "" "x~:=f\"{missing}\""

def nest := "id::proc(s:string)->string{return s}
count::proc(s:string)->int{return len(s)}
both::proc(a,b:string)->int{return len(a)*10+len(b)}
take::proc(s:string){delete(s)}
makeIt::proc()->string{return f\"{42}\"}"
#guard inspectText "x:=count(id(f\"{42}\"));if x!=2 {spin()}" nest == some ([2],.clean)
#guard inspectText "x:=both(b=f\"bb\",a=f\"a\");if x!=12 {spin()}" nest == some ([1,2],.clean)
#guard inspectText "x~:=f\"[{id(f`{42}`):s}]\"" nest == some ([2,4],.clean)
#guard inspectText "take(f!\"{42}\")" nest == some ([2],.clean)
#guard inspectText "v:=makeIt();delete(v)" nest == some ([2],.clean)
#guard inspectText "v:=count(makeIt())" nest == some ([],.left 1)
#guard inspectText "if true||count(f\"x\")==3{ }" nest == some ([],.clean)
#guard inspectText "for i in 0..<3{x:=count(f\"{i}\")}" nest == some ([1,1,1],.clean)
#guard ["build","run","vet"].all fun cmd =>
  inspectText "x~:=f\"{2+2}2\";if count(x)!=2{spin()}" nest cmd == some ([2],.clean)

#guard Optionals.charged "@(no_alloc) task::proc(){s~:=f\"x\"}" "task()"
#guard Optionals.gap "task::fn()->int{s:=f\"x\";return 42}" "n:=task()"
#guard inspectText "v:=count(id(f\"{42}\"));if v!=2{spin()}" nest "vet" == some ([2],.clean)
#guard Jobs.out (Optionals.sample nest "x:=#run count(f\"{42}\");if x!=2{spin()}") == Jobs.expected [2]
#guard inspectText "v:=count(f\"{42}\");w~:=f\"{v}\";if len(w)!=1{spin()}" nest == some ([2,1],.clean)
-- A call can return a borrowed copy through another callee, but
-- that never extends a temporary argument past the full expression.
#guard inspectText "v:=id(f\"{42}\");w~:=f\"{v:s}\"" nest == some ([2],.fault "read")
#guard inspectText "v:=id(f!\"{42}\");w~:=f\"{v:s}\";delete(v)" nest == some ([2,2],.clean)
#guard inspectText "v:=id(f\"{42}\");n:=len(v)" nest == some ([2],.clean)
#guard inspectText "flag:=true;x:=count(switch flag {case true:f\"a\";case:f\"bb\"});if x!=1{spin()}"
  nest == some ([1],.clean)
#guard inspectText "flag:=false;x:=count(switch flag {case true:f\"a\";case:f\"bb\"});if x!=2{spin()}"
  nest == some ([2],.clean)
#guard inspectText "flag:=true;x~:=switch flag {case true:f\"a\";case:f\"bb\"};if len(x)!=1{spin()}"
  nest == some ([1],.clean)
#guard inspectText "a:=both(f\"1\",id(f\"22\"));if a!=12{spin()}" nest == some ([2,1],.clean)
#guard inspectText "x:=len(f\"abc\");y:=len(f\"x\");if x+y!=4{spin()}" == some ([3,1],.clean)
#guard inspectText "task()" "task::proc(){v~:=f\"hi\";defer {if len(v)!=2{spin()}};return}" ==
  some ([2],.clean)

def clock := "tick::proc(a:[]int)->int{a[0]+=1;return a[0]}"
#guard inspectText "a:=[1];v~:=f\"{tick(a[:]):0{tick(a[:])}d} {tick(a[:])}\";if a[0]!=4{spin()}"
  clock "run" (some "002 4") == some ([5],.clean)
#guard inspectText "a:=[0];v~:=f\"{tick(a[:])}{tick(a[:])}\"" clock "run" (some "12") == some ([2],.clean)

end Production.Standard.General.Source.Raw.Tests.InterpolationCases
