import P3FinalScopes
import P3FinalFilesCases
namespace Production.Standard.Final.Scopes.Controls
open General.Source Files.Controls
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

def page (text : String) : Option Place := do
  let [(u,t)] ← Raw.parse img [one ("package main\n" ++ text ++ "\n")] | none
  return {unit := u, node := t}

def path (text : String) (indices : List Nat) (answer : Option Bool := none) :=
  (page text).bind fun v => indices.foldlM (fun w j => w.step (fun _ => answer) j) v

def member (text : String) := do
  let d ← path text [0]
  let [rhs] ← Raw.group d.node "values" | none
  return d.down rhs []

def key (text : String) := (member text).map Place.binder
#guard key "f::proc(){}" == some ("/p/main.thor",13,14)
#guard key "f:=proc(){}" == some ("/p/main.thor",16,24)
#guard key "f::fn()->int{0}" == some ("/p/main.thor",13,14)
def both := "when true {a::proc(){}} else {b::proc(){}}"
#guard (path both [1] (some true)).isSome && (path both [2] (some true)).isNone
#guard (path both [1] (some false)).isNone && (path both [2] (some false)).isSome
#guard (path both [1] none).isNone && (path both [2] none).isNone
#guard ((path both [2] (some false)).map (·.guardPath.length)) == some 1
#guard (member "f::proc(){}").bind (fun v => v.step (fun _ => none) 1) |>.isNone
#guard ((member "f::proc(){}").bind fun v => Raw.Check.annotations v.decl).isSome
#guard ((member "@init f::proc(){}").bind fun v =>
  (Raw.Check.annotations v.decl).map (·.hooks)) == some [.init]
#guard (hook [.init,.fini]).isNone
#guard (hook [.fini,.fini]).isNone

def frame (idx : Nat) : Option (List String × List String) := do
  let v ← member "f::proc(){x:=1;y:=x;z:=y}"
  let t ← Raw.child v.node "body"
  let w ← (v.down t []).step (fun _ => none) idx
  let f ← w.frames.head?
  return (f.earlier.map General.Names.Entry.name,f.later.map General.Names.Entry.name)
#guard frame 0 == some ([],["x","y","z"])
#guard frame 1 == some (["x"],["y","z"])
#guard frame 2 == some (["x","y"],["z"])
#guard frame 3 == none

def readAlias (text : String) := do
  let v ← path text [0]
  let [b] ← Raw.binders v.unit v.node .fileOnly | none
  match category v b with
  | .alias x => return (x.root,x.selector)
  | _ => none
#guard readAlias "twice :: other.double" == some ("other",some "double")
#guard readAlias "twice := other.double" == none
#guard readAlias "twice :: other.double(1)" == none

end Production.Standard.Final.Scopes.Controls
