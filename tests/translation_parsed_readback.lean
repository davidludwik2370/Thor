import ThorParsedReadback
namespace PublicationCheck
open ThorParsedPublication
open ThorParsedSpans
open ThorParsedHost (cold)
open ThorFrontDiscovery (Image Entry)
open ThorInput (word)
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 1000
def settings : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def primary (s : String) : Entry := ⟨"in","main.thor",word ("package main\n" ++ s ++ "\nmain :: proc(){}\n")⟩
def input (s : String) (rest : List Entry := []) : Image :=
  {disk := primary s::rest, system := "darwin",arch := "arm64"}
def src := "probe :: proc()->int {x :> 2;return x}"
def target := "probe :: proc()->int {x := 2;return x}"
def build (img : Image) := publish img "in" [] 128 128 settings cold
def disabled : Entry := ⟨"in","skip_windows.thor",word "package main\ninactive :: proc(){}"⟩
def other : Entry := ⟨"in","extra.thor",word "package main\nhidden :: proc(){}"⟩
open ThorParsedReadback
def ok (img : Image) : Bool := Id.run do
  let some s := ThorParsedLink.session true img "in" [] 128 128 settings cold | return false
  let some m := emit s | return false
  return align s img "in" [] 128 128 settings "probe" m

def expr (x : String) := "probe :: proc()->int {" ++ x ++ "}"
def withDefs (defs x : String) := input (defs ++ "\n" ++ expr x)
def math := "inc :: proc(a:int)->int{return a+1}\ndbl :: proc(a:int)->int{return 2*a}"
def pick := "apply :: proc(x:int,f:proc(int)->int)->int{return f(x)}"
def delayed := "x:=1;defer x+=4;defer x*=2;return x"
def forward := withDefs (math ++ "\n" ++ pick) "f:=inc;f=dbl;return apply(f=f,x=3)"
def sample (s : String) := input (expr s)
#guard ok (input src [other,disabled])
#guard ok (input target)
#guard ok forward
#guard ok (withDefs "fact :: proc(x:int)->int{if x<2 {return 1};return x*fact(x-1)}" "return fact(4)")
#guard ok (withDefs "twice :: proc(x:$T)->T{return x+x}" "return twice(4)")
#guard ok (withDefs "plus :: proc(a:int,b:int=3)->int{return a+b}" "return plus(3)")
#guard ok (sample delayed)
#guard ok (sample "x:=1; for x<3 { defer x+=1; continue }; return x")
#guard ok (sample "x:=2; switch x {case 1: return 3; case 2: return 4; case: return 0}")
#guard ok (sample "a,b:=2,3; a,b=b,a; return a")
#guard ok (sample "a:=[2]int{3,4};return a[1]")
#guard !ok (sample "a:=[2]int{3,4};i:=1;return a[i]")
#guard !ok (sample "a:=[2]int{3,4};return a[-1]")
#guard !ok (sample "return 2**3")
#guard !ok (sample "x :> 3; x=4;return x")
#guard !ok (withDefs "twice :: fn(x:int)->int{x+x}" "return #run twice(4)")

def substitute (src : Image) (text : String) : Bool := Id.run do
  let some s := ThorParsedLink.session true src "in" [] 128 128 settings cold | return false
  let some (ks,[(d,n,t)]) := emit s | return false
  if !align s src "in" [] 128 128 settings "probe" (ks,[(d,n,t)]) then return false
  let alt := copy 0 0 0 (primary text).raw
  return !align s src "in" [] 128 128 settings "probe" (ks,[(d,n,alt)])

#guard substitute (input src) (expr "x := 3;return x")
#guard substitute (sample "return 1+(2*3)") (expr "return (1+2)*3")
#guard substitute (sample delayed) (expr "x:=1;defer x*=2;defer x+=4;return x")
#guard substitute (sample "x:=1;y:=1;return x") (expr "x:=1;y:=1;return y")
#guard substitute (sample "x:=1;y:=2;return y") (expr "x:=1;y:=2;{y:=1;return y}")
#guard substitute (sample "x:int=1;return x") (expr "x:i64=1;return x")
#guard substitute (input src) (target ++ "\nunexpected :: proc(){}")
#guard substitute (input src) (target ++ "\n?")
#guard substitute forward (math ++ "\n" ++ pick ++ "\n" ++ expr "f:=dbl;f=inc;return apply(f=f,x=3)")

def read (img : Image) := (decode img "in" [] 128 128 settings "probe").isSome
def disk : Image := {input src with disk := [{primary target with name := "main.odin"}]}
#guard read disk
#guard !read (input target)
#guard !read {disk with overlay := disk.disk}
#guard !read {disk with disk := disk.disk ++ disk.disk}
#guard !read {disk with disk := disk.disk ++ [{other with dir := "unused",name := "extra.odin"}]}
#guard !read {disk with disk := [{primary src with name := "main.odin"}]}
#guard !read {disk with arch := "386"}
end PublicationCheck
