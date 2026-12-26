import ThorParsedRegion
namespace RegionCheck
open ThorParsedRegion
open ThorInvokeProgram (body source compile target execute)
open ThorCompositionPilot (World)
open ThorRegionExit (Result)
open ThorHelperProgram (emit)
open ThorInput (word)
set_option maxRecDepth 28000
set_option maxHeartbeats 40000000

def rt : ThorHelperCode.Runtime := ⟨4,fun _ => 4,ThorHelperCode.localSchedule⟩
def lib : ThorValues.MathPow := fun _ _ _ => 0
def img (s : String) : ThorFrontDiscovery.Image :=
  { disk := [⟨"in","main.thor",word ("package main\n" ++ s ++ "\n")⟩],system := "darwin",arch := "arm64" }
def code (s : String) (result := "int") :=
  "f :: proc() -> " ++ result ++ " { " ++ s ++ " }\nmain :: proc(){x := f()}"

def initial : World := {state := {memory := {heap := {live := []},cells := []}}}
def get (s : String) : Option Start := do
  let (w,fs,es) ← ThorParsedTargets.derive (img s) "in" [] 128 128
  let e ← es.find? fun e => e.1.proc.2 == 18
  start (← ThorSemanticLayout.target (img s)) w es (ThorSemanticScope.project fs) e

def observe (r : Result) :=
  (r.exit,ThorPlaceMemory.cells r.world 0)

def run (s : String) (depth := 20) := do
  let f ← get s
  let p ← assemble f
  let a := ThorHelperProgram.source rt lib
  let b := ThorHelperProgram.target rt lib
  let k : ThorTyped.Key := ⟨0,18,0⟩
  let loc : ThorTyped.Site := ⟨0,0,1⟩
  let l := body a lib (source a lib [] depth 0) depth p k loc [] initial
  let t := execute b lib (target b lib (compile emit []) depth 0) depth (ThorInvokeProgram.emit emit p) k loc [] initial
  guard (observe l == observe t)
  return observe t

def valueOf (s : String) (depth := 20) (result := "int") := do
  let (.send _ [v],cells) ← run (code s result) depth | none
  let [x] := v.cells | none
  return (x,cells)
def answer (s : String) := (valueOf s).map Prod.fst
def pending (s : String) (depth : Nat) := do
  let (.pending _,cells) ← run (code s) depth | none
  return cells

#guard answer "return 3" == some 3
#guard answer "x := 2; x+=1; return x" == some 3
#guard answer "a,b := 3,7; a,b = b,a; return a*10+b" == some 73
#guard answer "a,b := 3,7; a,a = a+1,b; return a" == some 7
#guard answer "_,b := 3,7; return b" == some 7
#guard answer "x:=2; { x:=x+1; return x }; return x" == some 3
#guard answer "x:=1; { x:=2; x+=3 }; return x" == some 1
#guard answer "a: int = 2; b := 4; a,b = b,a; return b" == some 2
#guard answer "x := 4; if x>2 {return 2}; return 5" == some 2
#guard answer "x := 4; return x<2 ? 1 : 3" == some 3
#guard answer "if f:=3; f>1 {return f}; return 1" == some 3
#guard answer "if false && 1/0 == 3 {return 1}; return 2" == some 2
#guard answer "if true || 1/0 == 3 {return 1}; return 2" == some 1
#guard answer "x:=2; switch x {case 1: return 3; case 2: return 4; case: return 0}" == some 4
#guard answer "x:=1; for { x+=1; if x == 3 {break} }; return x" == some 3
#guard answer "x:=0; for i:=0; i<3; i+=1 { x+=i }; return x" == some 3
#guard valueOf "x:=1; defer x+=4; defer x*=2; return x" == some (1,[1,6])
#guard valueOf "x=4; defer x+=2; return" 20 "(x:int)" == some (4,[6])
#guard answer "x:=1; for x<3 { defer x+=1; continue }; return x" == some 3
#guard pending "x:=1; defer x+=4; for { x+=1 }; return x" 5 == some [0,6]
#guard pending "x:=1; defer x+=4; for { x+=1 }; return x" 0 == some [0,1]
#guard answer "a := [3]int{1,2,3}; return a[-1]" == some 3
#guard answer "a := [3]int{1,2,3}; a[1]=7; return a[1]" == some 7
#guard answer "a := [3]int{1,2,3}; a[1]+=7; return a[1]" == some 9
#guard answer "a := [3]int{1,2,3}; a[1],a[2]=a[2],a[1]; return a[1]*10+a[2]" == some 32
#guard answer "a := [3]int{1,2,3}; a[-1],a[2]=8,9; return a[2]" == some 9
#guard answer "x:=3; x=unknown; return x" == none
#guard answer "x :> 4; x = 5; return x" == none
#guard answer "a := [3]int{1,2,3}; a[1],a[2]=4; return a[2]" == none

-- Inspect label selection at the parsed occurrence before callback flow
-- analysis. Labels can designate outer loops and labeled blocks.
def jump (s : String) := do
  let c ← ThorParsedReview.discover (img (code s)) "in" []
  let fs ← ThorParsedIndex.files c
  let u ← ThorParsedChecks.sheet c (ThorSemanticScope.project fs) 0
  let i ← (List.range u.w.length).find? (fun j => ThorSemanticSites.op u j == "break")
  ThorParsedControl.jumpTo u i [(91,"Block",""),(8,"For",""),(3,"For","outer")]
#guard jump "outer: for { for {break outer} }; return 1" == some (.stop,3)
#guard jump "for {break}; return 1" == some (.stop,8)
#guard jump "for {break unknown}; return 1" == none
end RegionCheck
