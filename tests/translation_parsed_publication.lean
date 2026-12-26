import ThorParsedPublication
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
def intact : Bool := Id.run do
  let some (_,ps) := build (input src [other,disabled]) | return false
  return ps.length == 3 && ps.any (fun p => p.2.1 == "main.odin" && bytes p.2.2 == (primary target).raw) &&
    ps.any (fun p => p.2.1 == "skip_windows.odin" && bytes p.2.2 == disabled.raw)
#guard intact

def corrupt : Bool := Id.run do
  let some s := ThorParsedLink.session true (input src [other]) "in" [] 128 128 settings cold | return false
  let some (ks,p::ps) := emit s | return false
  let (d,n,t) := p
  let some (i,r,k,b) := t.head? | return false
  let alter := fun t => (ks,(d,n,t)::ps)
  let change := fun a => alter (a::t.drop 1)
  return matched s (ks,p::ps) && ![
    (ks,ps),(ks,ps ++ [p]),(ks,p::p::ps),([],p::ps),
    (ks,("elsewhere",n,t)::ps),(ks,(d,"wrong.odin",t)::ps),
    change (i+1,r,k,b),change (i,{r with file := r.file+1},k,b),
    change (i,r,!k,b),change (i,r,k,b+1),alter t.reverse,alter (t.drop 1),
    alter (t ++ copy 0 0 t.length (word "\nextra :: int\n"))
  ].any (matched s)
#guard corrupt
#guard (build (input src [⟨"in","main.odin",other.raw⟩])).isNone
#guard (splice 0 [0,1,2] 0 0 [⟨2,3,[]⟩,⟨1,2,[5]⟩]).isNone
#guard (splice 0 [0] 0 0 [⟨0,0,[5]⟩]).isNone
#guard (splice 0 [0] 0 0 [⟨0,2,[5]⟩]).isNone
#guard (splice 4 [0,1,2] 0 0 [⟨0,1,[3,4]⟩,⟨1,2,[]⟩]).map bytes == some [3,4,2]
end PublicationCheck
