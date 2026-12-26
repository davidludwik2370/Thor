import GenPack
import P3GeneralLifetimeCases

namespace Practical.Generic.Checks
open PartC Production Production.Standard.General Spec Source.Sequence.Fold
set_option autoImplicit false

def mark (n : Nat) : Site := ("generic",n,n+1)
def int : Ground := .native "int"
def v : Value := ⟨"n",[7],[]⟩
def hd : Linking.Head Ground :=
  ⟨(mark 1,[("T",v)]),true,"odin",[⟨"f",mark 3,{type:=int}⟩],[]⟩
def lit : Defaults.Literal := ⟨mark 2,true,[.earlier (mark 4) "T"],[],[]⟩

theorem prior (n : Native) (tags : TypeTokens) :
    Defaults.key n tags hd.key hd.signature lit [] = some (mark 2,[("T",v)]) ∧
    Defaults.key n tags (mark 1,[]) hd.signature lit [] = none ∧
    Defaults.key n tags hd.key hd.signature {lit with body := [.runtime (mark 6)]} [] = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem repeated (n : Native) :
    let both : Defaults.Hole := ⟨mark 5,[⟨0,[]⟩,⟨1,[]⟩]⟩
    let ports := fun ty => {hd.signature with arguments := [{type:=int},{type:=ty}]}
    Defaults.inferred n (ports int) both = some int ∧
    Defaults.inferred n (ports (.native "f32")) both = none ∧
    Defaults.inferred n hd.signature both = none := by
  simp [Defaults.inferred,Defaults.project,Inference.projectType,int,guard,hd,Linking.Head.signature]

def here : Linking.Definition Callee Ground := ⟨hd,fun _ _ _ => Control.skip⟩
def other : Linking.Definition Callee Ground :=
  {here with header := {hd with key := (mark 1,[])}}

theorem selection :
    Linking.resolve [[other],[here]] hd.key = some here ∧
    Linking.resolve [[other]] hd.key = none ∧
    Linking.resolve [[here,here]] hd.key = none ∧
    Forward (β := Ground) [hd.key] [hd.key] ∧
    ¬Forward (β := Ground) [hd.key] [other.header.key] := by
  refine ⟨rfl,rfl,rfl,.pass (h := hd) (n := 1) (locals := [⟨hd.inputs.head (by decide),
    slot (mark 3,hd.key.2) false 1,hd.key⟩]) rfl (.same _),fun h => ?_⟩
  have bad := unchanged h
  contradiction

open Agreement.Cases
theorem ownership :
    Pure.Valid start pair.2 pair.2 [before] [owner] ∧
    ¬ Pure.Valid pair.2 pair.2 pair.2 [] [owner] ∧
    ¬ Pure.Valid start pair.2 pair.2 [before] [owner,owner] :=
  ⟨named.1,named.2.2.2,named.2.2.1⟩

end Practical.Generic.Checks
