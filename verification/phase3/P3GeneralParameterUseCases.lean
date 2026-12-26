import P3GeneralCallbackBinding
import P3GeneralFunctionCases

namespace Production.Standard.General.ParameterUse.Tests
open PartC Application.Callable Control.Cases Functions.Cases Lifetime
set_option autoImplicit false

def head (perm : Calls.Permission) (key : Callee := instanceKey 4) : Header :=
  ⟨key,false,"odin",[⟨"xs",site 3,⟨.slice (.native "int"),perm,none,false⟩⟩],[⟨.native "int",none⟩]⟩
def port (k : Callee) : Port := ⟨k,site 3,[.backing]⟩
def other := port (instanceKey 5)
def clean : Facts := ⟨⟨fun _ => False,fun _ _ => False,fun _ => False⟩,fun _ _ => True⟩
def sends : Facts :=
  ⟨⟨(· = other),fun x y => x = port (instanceKey 4) ∧ y = other,fun _ => False⟩,
    fun _ _ => True⟩

theorem wants : requires (head .readOnly).signature 0 :=
  ⟨_,rfl,rfl⟩

theorem ordinary : ¬requires (head .inferred).signature 0 := by
  rintro ⟨a,h,ro⟩
  cases h
  contradiction

theorem fixedReader : Fits clean (head .readOnly).signature (head .inferred) := by
  refine ⟨⟨fun h => h,rfl,rfl,rfl⟩,?_⟩
  rintro (_|i) ⟨a,ha,_⟩
  · refine .inr ⟨_,rfl,trivial,?_⟩
    intro route need
    cases need with
    | localWrite h => exact h
    | uncertain h => exact h
    | send h _ => exact h
  · cases ha

theorem mutableCell :
    ¬ Copies ⟨head .inferred,some (instanceKey 4)⟩ ⟨head .readOnly,some (instanceKey 4)⟩ :=
  fun change => ordinary (change.1.2 0 wants)

theorem viaHelper : ¬Fits sends (head .readOnly).signature (head .inferred) := by
  intro yes
  obtain ⟨f,eq,_,needs⟩ := (yes.2 0 wants).resolve_left ordinary
  cases eq
  exact needs [.backing] (.send ⟨rfl,rfl⟩ (.localWrite rfl))

theorem mutating (facts : Facts) : ¬Fits facts (head .readOnly).signature (head .writable) := by
  intro yes
  rcases yes.2 0 wants with ⟨_,eq,ro⟩ | ⟨_,eq,ok⟩
  · cases eq
    contradiction
  · cases eq
    exact explicitWrite rfl ok

theorem unseen : ¬Fits (exampleProgram true).permissions
    (head .readOnly).signature (head .inferred) := by
  intro yes
  obtain ⟨_,_,ok⟩ := (yes.2 0 wants).resolve_left ordinary
  exact ok.1

end Production.Standard.General.ParameterUse.Tests
