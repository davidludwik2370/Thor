import P3FinalEntry
import P3FinalScopesCases

namespace Production.Standard.Final.Entry.Controls
open General General.Source General.Spec General.Spec.Calculus Scopes Source.Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private def key (j : Nat) : PartC.Callee := (("demo.thor",j,j+1),[])
private def cmd (flags : List String) (action : ThorShipPlan.Action := .build) :
    Argv.Command := ⟨action,".",[],flags,[]⟩
private def main := key 1
private def group := [key 3,key 4]
#guard kind (cmd []) none group == none
#guard kind (cmd []) (some main) group == some (.process main)
#guard kind (cmd ["-no-entry-point"]) (some main) group == some .library
#guard kind (cmd ["-build-mode:static"]) none group == some .library
#guard kind (cmd ["-build-mode:dll"]) none group == some .library
#guard kind (cmd ["-build-mode:exe"]) none group == none
#guard kind (cmd [] .test) (some main) group == some (.tests group)
#guard kind (cmd [] .check) none group == some .library
#guard kind (cmd [] .vet) (some main) group == some (.process main)
#guard kind (cmd [] .run) none group == none
#guard (Chain.mk [key 0] (.tests group) [key 2]).nullary == [key 0,key 2]
#guard (Chain.mk [key 0] (.process main) [key 2]).nullary == [key 0,main,key 2]
#guard (Chain.mk [] .library []).nullary == []

private def item (src : String) := (Scopes.Controls.member src).map Place.decl
#guard (item "@(test) check_it::proc(){}").any (marked · "test")
#guard !(item "test::proc(){}").any (marked · "test")
#guard !(item "@(link_name=\"test\") foo::proc(){}").any (marked · "test")
#guard ((item "@(export,link_name=\"go\") foo::proc(){}").bind linkName) == some "go"
#guard ((item "@(test,unused) foo::proc(){}").bind annotations).any (·.policy.unused.isSome)
#guard ((item "@(test,no_alloc) foo::proc(){}").bind annotations).any (·.policy.free.isSome)
#guard ((item "@(test,unused,unused) foo::proc(){}").bind annotations).any (·.policy.problem.isSome)

private def t (ty : String) (bits : List Nat := []) : PartC.Value := ⟨ty,bits,[]⟩
private def selectT (ty : String) := selector "lib.id" [("$T",t ty)]
#guard selector "lib.id" [] == "lib.id"
#guard selectT "string" != "lib.id"
#guard selectT "string" != selectT "int"
#guard selectT "int" != selector "lib.id" [("$Ti",t "nt")]
#guard selectT "int" != selector "lib.i" [("d$T",t "int")]
#guard selector "pick" [("n",t "int" [0])] != selector "pick" [("n",t "int" [1])]
#guard selector "λ" [("p",⟨"ptr",[],[(0,⟨1,2,3⟩)]⟩)] !=
  selector "λ" [("p",⟨"ptr",[],[(0,⟨1,3,3⟩)]⟩)]

#guard selector "id" [("$T",t "int"),("n",t "int" [2])] ==
  selector "id" [("n",t "int" [2]),("$T",t "int")]

-- Exercise the public declaration lookup as well as the encoding.
private def exposed (decl : String) (ty : String) : Option String := do
  let file := Files.Controls.one ("package lib\n" ++ decl ++ "\n")
  let [(u,tree)] ← Raw.parse Files.Controls.img [file] | none
  let s ← Raw.assemble RequestTests.host Packages.Tests.input [(u,tree)] (fun _ => some .missing)
  let [k] ← Raw.Check.active s (fun _ => none) | none
  return (← publicTarget s (fun _ => none) (k,[("$T",t ty)])).1

private def template := "id::proc(x:$T)->T{return x}"
#guard exposed template "int" == some (selectT "int")
#guard exposed template "string" == some (selectT "string")
#guard exposed ("@private " ++ template) "int" == none

private def port : Incoming.Ports.Port := ⟨"row",main.1,.slice (.native "int")⟩
#guard Activation.relative false port ⟨"row.x",main.1,.flat⟩ == some ("x",.flat)
#guard Activation.relative false port ⟨"row.x",(key 0).1,.flat⟩ == none
#guard Activation.relative false port ⟨"data.x",main.1,.flat⟩ == none
#guard Activation.relative false port ⟨"",main.1,.flat⟩ == none
#guard Activation.relative true port ⟨"",main.1,.flat⟩ == some ("",.flat)
#guard Activation.relative true port ⟨"row",main.1,.flat⟩ == none

end Production.Standard.Final.Entry.Controls
