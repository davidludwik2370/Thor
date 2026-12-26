import P3GeneralSourceOptionalCases

namespace Production.Standard.General.Source.Raw.Tests.Optionals
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def named := single ++ "wrap :: proc(flag:bool) -> (value:int,ok:bool) {
  value=13;ok=true;defer {if ok!=flag {spin()}}
  value=maybe(flag) or_return
  return value,true
}"
def unnamed := single ++ "wrap :: proc(flag:bool) -> (int,bool) {
  return 1+(maybe(flag) or_return),true
}"
#guard ok named "a,b:=wrap(false);if a!=13 || b {spin()}"
#guard ok named "a,b:=wrap(true);if a!=42 || !b {spin()}"
#guard ok unnamed "a,b:=wrap(false);if a!=0 || b {spin()}"
#guard ok unnamed "a,b:=wrap(true);if a!=43 || !b {spin()}"
#guard ok (single ++ "f::proc()->bool {_=maybe(false) or_return;spin();return true}")
  "if f() {spin()}"
#guard gap single "x:=maybe(true) or_return"
#guard gap (single ++ "f::proc()->int {return maybe(true) or_return}") "_=f()"
#guard gap (single ++ "f::proc()->bool {defer {_=maybe(true) or_return};return true}") "_=f()"

#guard ok single "x:=maybe(true) or_panic;if x!=42 {spin()}"
#guard ok pair "a,b:=pair(true) or_panic;if a!=5 || !b {spin()}"
#guard ok single "n:=0;for i:=0;i<3;i+=1 {defer {n+=1};x:=maybe(i!=1) or_break;n+=x}
  if n!=44 {spin()}"
#guard ok single "n:=0;for i:=0;i<3;i+=1 {defer {n+=1};x:=maybe(i!=1) or_continue;n+=x}
  if n!=87 {spin()}"
#guard ok single "n:=0;for i:=0;i<3;i+=1 {switch i {case 1:_=maybe(false) or_continue;spin()};n+=1}
  if n!=2 {spin()}"
#guard ok single "n:=0;switch 1 {case 1:defer {n+=1};_=maybe(false) or_break;spin()};if n!=1 {spin()}"
#guard gap single "x:=maybe(true) or_break"
#guard gap single "x:=maybe(true) or_continue"
#guard gap single "switch 1 {case 1:_=maybe(true) or_continue}"
#guard gap single "for true {defer {_=maybe(true) or_break}}"

def crashed (x : Input) : Option (Site × String) := do
  let .executable r := (← Jobs.sample x).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  let .trapped p text := (← Flow.finish 700 q).result | none
  return (p,text)

-- Byte offsets include the original multibyte comment. A nested failure
-- must use the enclosing procedure name and unchanged call spelling.
def prefixText := single ++ "reader :: proc() -> int { /* π */ return "
def whereAt (pre term : String) : Site :=
  let start := ("package main\n" ++ Jobs.helpers ++ pre).utf8ByteSize
  ("/p/main.thor",start,start+term.utf8ByteSize)
def suffixText := "maybe( false ) or_panic"
def message := "unexpected failure\n  expression: maybe( false )\n  procedure: reader\n  error: false"
def examplePanic (flags : List String := []) :=
  sample (prefixText ++ suffixText ++ "}") "x:=reader()" "run" flags
#guard crashed (examplePanic []) == some (whereAt prefixText suffixText,message)
#guard crashed (examplePanic ["-disable-assert","-no-bounds-check","-o:speed"]) ==
  some (whereAt prefixText suffixText,message)
def staged := single ++ "checked::proc(b:bool)->int {return maybe(b) or_else 9}"
#guard Jobs.out (sample staged "x:=#run checked(true);if x!=42 {spin()}" "vet") ==
  Jobs.expected [42]
#guard Jobs.out (sample staged "x:=#run checked(false);if x!=9 {spin()}" "run") ==
  Jobs.expected [9]

def orderPrefix := pair ++ single ++
  "later::proc()->bool {spin(); return false}\n\nmain :: proc() {x,b:=pair(false) or_else ("
#guard crashed (files (Jobs.helpers ++ orderPrefix ++ "maybe(false) or_panic,later())}")) ==
  some (whereAt orderPrefix "maybe(false) or_panic",
    "unexpected failure\n  expression: maybe(false)\n  procedure: main\n  error: false")
#guard ok (single ++ "only::proc()->bool {return false}
outer::proc()->bool {x:=maybe(true) or_return; if x!=42 {spin()};return true}")
  "if !outer() {spin()}"
#guard ok (single ++ "f::proc()->(x:int,b:bool) {x=8;defer {if b {spin()}};b=true
  x=plus(maybe(false) or_return);defer spin();return 0,true}")
  "x,ok:=f();if x!=8 || ok {spin()}"
#guard ok single "x:=0;for i:=0;i<2;i+=1 {for true {x+=1;_=maybe(false) or_break;spin()}}
  if x!=2 {spin()}"
#guard ok single "x:=0;for i:=0;i<2;i+=1 {defer {x+=1};_=maybe(false) or_continue;defer spin()}
  if x!=2 {spin()}"
#guard gap single "x:=plus(2) or_panic"
#guard gap single "x,y:=maybe(true) or_panic"
-- Standalone optional suffixes are valid in Odin. The frozen syntax
-- reader currently admits calls in this position but misses their suffixes.
#guard gap single "for true {maybe(false) or_break}"
#guard gap (single ++ "f::proc()->bool {maybe(false) or_return;return true}") "_=f()"

end Production.Standard.General.Source.Raw.Tests.Optionals
