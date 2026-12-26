import ThorParsedTotal
namespace TotalCheck
open ThorParsedDelivery
open ThorParsedHost (cold)
open ThorParsedPublication (physical)
open ThorFrontDiscovery (Image)
open ThorInput (word)
set_option maxRecDepth 40000
set_option maxHeartbeats 78000000
set_option synthInstance.maxSize 2400

def opts : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
def request : Request := ⟨"in",[],128,128,opts,"probe"⟩
def img (s : String) : Image :=
  { disk := [⟨"in","main.thor",word ("package main\n" ++ s ++ "\nmain :: proc(){}\n")⟩],
    system := "darwin", arch := "arm64" }
def file (s : String) := img ("probe :: proc()->int{" ++ s ++ "}")
def rt := ThorParsedLibrary.runtime
def lib : ThorValues.MathPow := fun _ _ _ => 0
def world : ThorCompositionPilot.World := {state := {memory := {heap := {live := []},cells := []}}}
def run (p : Image) (n := 10) : Option (List Int) := do
  let .delivered m := dispatch request p cold | none
  let out := physical p m.2
  let a ← ThorParsedInvocation.meaning p "in" [] 128 128 opts "probe" rt lib world
  let b ← ThorParsedReadback.execute out "in" [] 128 128 opts "probe" rt lib world
  match a n n,b n n with
  | .ok w vs,.ok z xs =>
    guard (vs == xs && w.state.events == z.state.events)
    return xs.flatMap ThorExpressions.Value.cells
  | .leave i w,.leave j z =>
    guard (i == j && w.state.events == z.state.events)
    return [-1,Int.ofNat i]
  | _,_ => none

def recFile := img "fact ::proc(x:int)->int{if x<2 {return 1};return x*fact(x-1)}\nprobe ::proc()->int{return fact(4)}"
def good := file "x :> 3; y :> x+2;return y*x"
def classify (p : Image) (r := request) : String :=
  match dispatch r p cold with
  | .unsupported .frontend => "frontend"
  | .unsupported .assembly => "assembly"
  | .unsupported .readback => "readback"
  | .reject (_,e) => if e.reason == .frozen then "immutable" else "rejected"
  | .delivered _ => "delivered"

#guard run good == some [15]
#guard run recFile == some [24]
#guard run recFile 2 == some [-1,4]
#guard run (file "x:=1;for x<3 {defer x+=1;continue};return x") == some [3]
#guard run (file "x:=1;for {x+=1};return x") 1 == some [-1,4]
#guard run (img "probe :: proc()->(x:int){x=4;defer x+=2;return}") == some [4]
#guard run (file "x:=2;switch x {case 1:return 7;case 2:return 9;case:return 0}") == some [9]
#guard run (file "a:=[2]int{2,4};a[1]=3;return a[1]") == some [3]
#guard run (img "f :: proc(x:int)->int{return x+1}\nprobe ::proc()->int{g:=f;return g(4)}") == some [5]
#guard run {good with overlay := (file "return 5").disk} == some [5]
#guard classify (file "x:>1;x=5;return x") == "immutable"
#guard classify (img "probe ::fn()->int{x:=make([]int,1);return 1}") == "rejected"
#guard classify good {request with fuel := 0} == "frontend"
#guard classify good {request with name := "missing"} == "readback"
#guard classify (file "a:=[2]int{2,4};i:=1;return a[i]") == "readback"
#guard classify {good with disk := good.disk ++ [⟨"in","main.odin",word "package main\n"⟩]} == "assembly"
#guard classify (file "return missing(4)") != "delivered"
#guard classify (file "return 1 +") == "frontend"
#guard classify {good with arch := "386"} == "frontend"
#guard dispatch request good ([],true,fun _ => none) == dispatch request good cold

-- Element writes follow the copied value's binder. No write
-- permission follows an alias through a slice view.
#guard run (file "a:> [2]int{3,4};b:=a;b[1]=8;return a[1]*10+b[1]") == some [48]
#guard run (file "a,b:=[2]int{2,1},[2]int{3,4};a[1],b[0]=b[0],a[1];return a[1]*10+b[0]") == some [31]
#guard run (file "a:=[2]int{2,4};a[1]+=3;return a[1]") == some [7]
#guard classify (file "a:> [2]int{3,4};a[1]=8;return a[1]") == "immutable"
#guard classify (file "a:=[2]int{3,4};b:> a;b[1]=8;return a[1]") == "immutable"
#guard classify (file "a:> [2]int{3,4};b:=(a);b[1]=8;return a[1]") == "delivered"
#guard classify (file "a:> []int{3,4};a[1]=8;return a[1]") == "immutable"
#guard classify (file "a:> [2]int{3,4};b:=a[:];b[1]=8;return a[1]") != "delivered"
#guard classify (file "a:> [2]int{3,4};a[1],a[0]=a[0],a[1];return a[1]") == "immutable"
#guard classify (file "a:> [2]int{3,4};a[0]+=8;return a[0]") == "immutable"
#guard classify (file "a:> [2]int{3,4};a[1]=8;return a[1]") {request with name := "missing"} == "immutable"

namespace Fast
open ThorScalar (ascii text)
open ThorScalarDriver (start)
open ThorParsedFast (noFallback)
def f : ThorScalar.File := ⟨ascii "main",ascii "plus",ascii "x",[(⟨ascii "v",ascii "1",43⟩)]⟩
def library := {f with pkg := ascii "example"}
def options : ThorScalarDelivery.Request :=
  ⟨true,[],4,⟨fun _ => some [99],[4,4,1],[[9]]⟩⟩
def object := {options with object := false,flags := [.object,.noEntry]}
def fallback : ThorScalarDelivery.Fallback := fun _ _ => some [91]
#guard start noFallback options (text .thor false f) == some (text .odin false f)
#guard start noFallback object (text .thor true library) == some (text .odin true library)
#guard start noFallback object (text .thor false f) == none
#guard start fallback {options with flags := [.other]} (text .thor false f) == some [91]
#guard start fallback {options with flags := [.object]} (text .thor false f) == some [91]
#guard start fallback {options with flags := [.noEntry]} (text .thor false f) == some [91]
#guard start fallback options (text .thor false f ++ [0]) == some [91]
#guard start fallback options (List.replicate 65537 32) == some [91]
end Fast

example (t) : ThorParsedTotal.Claim t := ThorParsedTotal.composition t
end TotalCheck
