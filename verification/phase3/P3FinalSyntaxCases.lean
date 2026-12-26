import P3FinalScopesCases
import P3FinalSyntax
namespace Production.Standard.Final.Written.Controls
open General General.Spec General.Source General.Spec.Calculus
open Scopes Scopes.Controls
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

def top : Lex := {head := ⟨(("a",0,1),[]),true,"odin",[],[]⟩, locals := [], tail := true}
#guard (top.compound []).tail
#guard !(top.compound [0]).tail
#guard !({top with tail := false}.compound []).tail
#guard (top.compound []).locals.length == 1

def first (src : String) : Option Place := do
  let p ← member src
  let t ← Raw.child p.node "body"
  let [x] ← statements p.unit [] (fun _ => none) t | none
  return p.down x []

def how (rhs : String) : Option End := do
  let v ← first ("quad::fn(x:int)->int{" ++ rhs ++ "}")
  return tail v.unit v.node
#guard how "4*x" == some .expression
#guard how "return 4*x" == some .explicit
#guard how "return (4*x)" == some .explicit

def value (src : String) : Option Place := do
  let v ← first ("main::proc(){x:=" ++ src ++ "}")
  let [x] ← Raw.group v.node "values" | none
  return v.down x []

-- A call cannot align with a childless reference to its callee.
private def cursors (src : String) : Option (Bool × Bool) := do
  let v ← value src
  return ((use v).isSome,(callee v).isSome)
#guard cursors "f" == some (true,false)
#guard cursors "lib.f" == some (true,false)
#guard cursors "f()" == some (false,true)
#guard cursors "lib.f(arg())" == some (false,true)
#guard cursors "_" == some (false,false)

def control (src : String) : Option (List (String × Bool × Bool)) := do
  let v ← first ("main::proc(){" ++ src ++ "}")
  let bs ← binders v none
  return bs.map fun b => (b.name,b.cleanup,b.fixed)
#guard control "x ~:= make([]int,3)" == some [("x",true,false)]
#guard control "x~ := make([]int,3)" == some [("x",true,false)]
#guard control "x :> 42" == some [("x",false,true)]
#guard control "x := 42" == some [("x",false,false)]
#guard control "x, y ~:= 1, f()" == some [("x",false,false),("y",true,false)]

def projection (src : String) : Option (String × List String) := do
  let v ← value src
  return (← strictOp v.node,← (← operands v.node).mapM (Raw.spelling v.unit))
#guard projection "a + b" == some ("binary:+",["a","b"])
#guard projection "a - b" != projection "a + b"
#guard projection "b - a" != projection "a - b"
#guard projection "a ** b" == none
#guard projection "a && b" == none

def indices (src : String) : Option (Calls.Subscript × List String) := do
  let v ← value src
  let (sub,xs) ← subscript v.node
  return (sub,← xs.mapM (Raw.spelling v.unit))
#guard indices "a[-1]" == some (.item,["a","-1"])
#guard indices "a[:b]" == some (.range false true,["a","b"])
#guard indices "a[b:]" == some (.range true false,["a","b"])
#guard indices "a[b:c]" == some (.range true true,["a","b","c"])
#guard indices "a[:]" == some (.range false false,["a"])

def fallback (src : String) (mask : List Bool) : Option (List String) := do
  let v ← value src
  let xs ← splitArgs v.node (.values mask)
  xs.mapM (Raw.spelling v.unit)
#guard fallback "f() or_else (_,v)" [false,true] == some ["f()","v"]
#guard fallback "f() or_else (_,v)" [true,false] == none
#guard fallback "f() or_else v" [true] == none

def text (src : String) : Option (Bool × Nat) := do
  let v ← value src
  let (manual,ps) ← pieces v.unit v.node
  return (manual,(ps.flatMap Raw.Slot.Print.ports).length)
#guard text "f\"{x}\"" == some (false,1)
#guard text "f!\"{x}\"" == some (true,1)
#guard text "f\"{x} {y:.3f}\"" == some (false,2)

def cases (src : String) : Option (String × List (List String × String)) := do
  let v ← value src
  let rows ← arms v.node
  let subject ← rows.selector
  let spell := Raw.spelling v.unit
  return (← spell subject,← rows.rows.mapM fun a => do
    return (← a.tests.mapM spell,← spell a.body))
#guard cases "switch n {case 2: f(); case 1: g(); case: h()}" ==
  some ("n",[(["2"],"f()"),(["1"],"g()"),([],"h()")])

private def parts (src : String) : Option (String × String × String) := do
  let v ← first ("main::proc(){" ++ src ++ "}")
  let (op,x,y) ← updateParts v.node
  return (op, ← Raw.spelling v.unit x, ← Raw.spelling v.unit y)

#guard parts "rows[next()] += rhs()" == some ("+","rows[next()]","rhs()")
#guard parts "x = y" == none
#guard parts "x := y" == none
#guard parts "x, y += a, b" == none
#guard ["+", "-", "*", "/", "%", "%%", "&", "|", "~", "&~", "<<", ">>", "||", "&&", "**"].all
  fun op => parts ("x " ++ op ++ "= y") == some (op,"x","y")

open Control
private def probe : Nat → Nat → Term Nat → Option (List Nat × Nat)
  | 0, _, _ => none
  | _+1, n, .finish (.normal vs) => some (vs,n)
  | k+1, n, .fresh f => probe k (n+1) (f n)
  | k+1, n, .bind arg f => do
      let (vs,n') ← probe k n arg
      probe k n' (f vs)
  | _, _, _ => none

private def tick : Term Nat := .fresh fun n => values [n]
private def save (d v : Nat) : Term Nat := values [d,v]
#guard probe 20 1 (Update.strict tick tick (fun d => .fresh fun n => values [10*d+n])
  (fun x y => values [10*x+y]) save) == some ([1,132],4)
private def short (both lhs : Bool) :=
  probe 20 1 (Update.lazyBool tick tick (fun _ => tick) (fun _ => lhs) both save)
#guard short true false == some ([],3)
#guard short false true == some ([],3)
#guard short true true == some ([1,3],4)
#guard short false false == some ([1,3],4)

end Production.Standard.Final.Written.Controls
