import ThorParsedProgram
namespace ParsedTests
open ThorInput (word)
open ThorOccurrenceProject ThorParsedTree ThorParsedBodies ThorParsedProgram
open ThorParsedEval (Task observe)
open ThorExpressions (Engine Signal bit)
open ThorParsedLocal
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def checkFile (contents : String) (test : File → Bool) : Bool :=
  let src := word ("package main\n" ++ contents ++ "\n")
  match read 5 [] {source := ⟨"pkg","x.thor",src⟩,active := true} with
  | .parsed a => test a
  | _ => false

def localCase (decl : String) (test : Parts → Bool) : Bool :=
  checkFile ("main :: proc(){" ++ decl ++ "}") fun a =>
    match a.nodes[7]? with
    | none => false
    | some n => (pieces n (decode (atSite a 7)).children).any test

abbrev Trace := List String
def probe (shadow : Bool := false) : Engine Trace Task :=
  ⟨fun _ => ⟨[],[]⟩, fun event _ w =>
    match event with
    | .absent i => .leave i w
    | .postponed _ n => .ok (w ++ [n.row.kind ++ toString n.site.2]) [bit false]
    | .run n =>
      let v := if n.row.name.isEmpty then n.row.kind else n.row.name
      let out := w ++ [if shadow then "new" else v]
      if v == "stop" then .leave n.site.2 out
      else if v == "forever" then .diverge out
      else .ok out [bit (v == "t")]⟩
def sig : Signal Trace := fun k _ w => (k,w)

def check (src : String) (expected : ThorExpressions.Out Trace) : Bool :=
  checkFile ("main :: proc(){x := " ++ src ++ "}") fun a =>
    let form := atSite a 9
    let t := readTree a 9
    let p := probe false
    let code' := code form
    let result := ThorExpressions.execute p sig (ThorExpressions.lower id code') []
    observe p t [] == expected && ThorExpressions.evaluate p sig code' [] == expected &&
      result == expected && (decode form).children.map Tree.id == t.children.map Tree.id

#guard check "t ? a : stop" (.ok ["t","a"] [bit false])
#guard check "a if f else b" (.ok ["f","b"] [bit false])
#guard check "t || stop" (.ok ["t"] [bit true])
#guard check "f && forever" (.ok ["f"] [bit false])
#guard check "f || t" (.ok ["f","t"] [bit true])
#guard check "t && stop" (.leave 11 ["t","stop"])
#guard check "stop || t" (.leave 10 ["stop"])
#guard check "forever ? x : y" (.diverge ["forever"])
#guard check "a + b" (.ok ["a","b","Binary"] [bit false])
#guard !(check "a + b" (.ok ["b","a","Binary"] [bit false]))
#guard !(check "a + b" (.ok ["a","Binary"] [bit false]))
#guard check "a + stop + c" (.leave 12 ["a","stop"])
#guard check "xs[index]" (.ok ["xs","index","Index"] [bit false])
#guard check "xs[lo:hi]" (.ok ["xs","lo","hi","Slice"] [bit false])
#guard check "xs[stop]" (.leave 11 ["xs","stop"])
#guard check "o.member" (.ok ["o","Selector"] [bit false])
#guard check "cast(int)z" (.ok ["z","Cast"] [bit false])
#guard check "o->dispatch(2)" (.ok ["Call13"] [bit false])
#guard check "obj[idx]->dispatch(2)" (.ok ["Call15"] [bit false])

def names (ts : List Tree) := ts.filterMap (fun t => t.info.map (·.row.name))
def scope0 : ThorLocalTyping.Scope := ⟨⟨5,0⟩,[],[]⟩
def pre (s : ThorLocalTyping.Scope) := probe (!s.here.isEmpty)
def slots (d : Parts) := (d.names.filterMap nameOf).map (·,ThorLocalTyping.boolean)

#guard localCase "@(unused) x, _, y: int = a,b,c" fun d =>
  d.attributes.length == 1 && names d.names == ["x","_","y"] &&
  names d.annotation == ["int"] && names d.values == ["a","b","c"] &&
  !(accept d (slots d).reverse) &&
    match start pre scope0 d (slots d) [] with
    | some (.ok (out,w) vs) => w == ["a","b","c"] && vs.length == 3 &&
        out.here.map Prod.fst == ["x","y"]
    | _ => false
#guard localCase "x,y := x,stop" fun d =>
  start pre scope0 d (slots d) [] == some (.leave 11 (scope0,["x","stop"]))
#guard localCase "x,y := forever,y" fun d =>
  start pre scope0 d (slots d) [] == some (.diverge (scope0,["forever"]))
#guard localCase "x :: 1" fun d => d.annotation.isEmpty && d.values.length == 1
#guard localCase "x: int" fun d => names d.annotation == ["int"] && d.values.isEmpty

#guard checkFile "test :: proc(x: $T) -> T where T == int {return x}" fun a =>
  match program a with
  | [(_, .enabled,some d)] => d.constraints.map kind == [some "Binary"] &&
      d.signatureTree.id == 4 && d.implementation.map Tree.id == some 13 &&
      (split (.node d.origin (d.constraints ++ d.implementation.toList ++ [d.signatureTree]))).isNone
  | _ => false

#guard checkFile "a :: proc(){return}\nb :: proc(){return}" fun a =>
  match program a with
  | [(i,_,some x),(j,_,some y)] =>
    i != j && (split (restore {x with implementation := y.implementation})).isNone &&
      (split (restore {x with implementation := none})).isNone
  | _ => false
#guard checkFile "main :: proc(){x := [v for v in ys if v>0]}" fun a =>
  (program a).map (·.2.2.map (·.origin.row.kind)) == [some "Procedure",some "ComprehensionBody"]
end ParsedTests
