import P3GeneralFunctions
import P3GeneralSafetyCases

namespace Production.Standard.General.Functions.Cases
open PartC Control.Cases Linking Agreement.Cases
set_option autoImplicit false

def instanceKey (i : Nat) : Callee := (site 23,[("N",Pilot.encode (BitVec.ofNat 64 i))])
def procType (pureFn : Bool) : Signature Ground := ⟨pureFn,"odin",[],[.native "int"]⟩
def formal (t : Ground) : Formal Ground := ⟨"cb",site 42,⟨t,.inferred,none,false⟩⟩
def caller : Head Ground := ⟨key 0,true,"odin",
  [formal (.native "int"), formal (procType true).key],[]⟩
def callee (pureFn : Bool) : Head Ground := ⟨instanceKey 4,pureFn,"odin",[],[⟨.native "int",none⟩]⟩
def call : Edge := ⟨key 0,some 1,instanceKey 4,procType true⟩

def exampleProgram (pureFn : Bool) : Program where
  permissions := ⟨⟨fun _ => False,fun _ _ => False,fun _ => True⟩,fun _ _ => False⟩
  head k := if k = key 0 then some caller
    else if k = instanceKey 4 then some (callee pureFn) else none
  body _ := none
  edges e := e = call
  effects k e := k = instanceKey 4 ∧ e = .random

theorem exact : supports (exampleProgram true) call := by
  refine ⟨caller,callee true,rfl,rfl,rfl,rfl,⟨rfl,_,rfl,rfl⟩,ParameterUse.direct _ (callee true)⟩

theorem wrongEffect : ¬supports (exampleProgram false) call := by
  rintro ⟨a,b,_,hit,_,_,_,ok⟩
  have eq : callee false = b := Option.some.inj hit
  subst b
  exact Bool.false_ne_true (ok.1.1 rfl)

theorem wrongPosition : ¬supports (exampleProgram true) {call with slot := some 0} := by
  rintro ⟨h,_,hit,_,_,_,slot,_⟩
  have eq : caller = h := Option.some.inj hit
  subst h
  obtain ⟨_,x,found,same⟩ := slot
  have fixed : formal (.native "int") = x := Option.some.inj found
  subst x
  change Ground.native "int" = Ground.callable .. at same
  contradiction

theorem wrongBinding : ¬supports (exampleProgram true) {call with selected := instanceKey 5} := by
  rintro ⟨_,b,_,hit,_⟩
  have bad : none = some b := hit
  contradiction

theorem hiddenEffect : ¬obligations (exampleProgram true) (key 0) := by
  intro ok
  have reach : Reaches (exampleProgram true) (key 0) (instanceKey 4) :=
    .via (e := call) .start rfl
  have bad := transitive ok reach (e := .random) (.localEffect ⟨rfl,rfl⟩)
  cases bad <;> contradiction

theorem privateOnly :
    privateStep start ⟨none,pair.2,some (.write pair.1 0 8),pair.2,[x]⟩ ∧
    ¬privateStep pair.2 ⟨none,pair.2,some (.write pair.1 0 8),pair.2,[x]⟩ := by
  constructor
  · intro _ w touched
    obtain rfl := Option.some.inj (show some pair.1 = some w from touched)
    exact Nat.le_refl _
  · intro change
    exact (by decide : ¬(pair.2.next ≤ pair.1.base.generation)) (change trivial pair.1 rfl)

end Production.Standard.General.Functions.Cases

