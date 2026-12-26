import P3GeneralFoldTypes
import P3GeneralApplicationCases

namespace Production.Standard.General.Source.Sequence.Fold.TypeTests
open PartC (Value)
open Application Control.Cases
set_option autoImplicit false
set_option maxRecDepth 6000

-- Written in reverse order. The callback consumes the two fields of a
-- job. Its result has one named and one positional field.
def job := Ground.aggregate "struct" [("x",.native "int"),("ok",.native "bool")]
def fn : Callable.Header :=
  { Application.Tests.head with inputs := [
      ⟨"x",site 3,⟨.native "int",.inferred,none,false⟩⟩,
      ⟨"ok",site 4,⟨.native "bool",.inferred,none,false⟩⟩] }
def decl (v : Value) : Declaration :=
  { original := ⟨(site 10,[("$R",v)]),false,"odin",[
        ⟨"jobs",site 11,⟨.slice job,.inferred,none,false⟩⟩,
        ⟨"f",site 12,⟨fn.signature.key,.inferred,none,false⟩⟩,
        ⟨"R",site 13,⟨.native "typeid",.inferred,none,false⟩⟩],
        [⟨Application.Tests.recordType,none⟩]⟩
    erased := ["R"], typeInputs := ["R"], defaults := [(site 13,v)] }
def useSite : Invocation :=
  ⟨"first",[⟨some "f","calculate",[none]⟩,⟨some "jobs","xs",[none]⟩]⟩
def probeArgs : TypeInputs :=
  ⟨[[.procedure fn],[.plain (.slice job)]],
    [(site 13,.resultOf 1 [.native "int",.native "bool"])]⟩
def choice (v : Value) : Conditions.Proposal :=
  ⟨0,(decl v).runtime,[[("R",Application.Tests.recordType)]],
    [.plain (.slice job),.procedure fn],rfl,.literal true⟩

theorem filled (tags : TypeTokens) :
    let v := tags.token Application.Tests.recordType
    Instantiates tags (decl v) useSite probeArgs (choice v) := by
  intro v
  refine ⟨rfl,?_,by simp [probeArgs],
    [⟨[1],1,⟨some "f","calculate",[none]⟩⟩,⟨[0],0,⟨some "jobs","xs",[none]⟩⟩],
    [(1,.procedure fn),(0,.plain (.slice job))],
    [.plain (.slice job),.procedure fn,.plain Application.Tests.recordType],
    rfl,rfl,rfl,?_⟩
  · cbv
  · intro i f eq
    match i with
    | 0 =>
      cases eq
      exact ⟨.plain (.slice job),rfl,rfl,fun _ h => (Option.some.inj h).symm,fun _ => rfl⟩
    | 1 =>
      cases eq
      exact ⟨.procedure fn,rfl,rfl,fun _ h => (Option.some.inj h).symm,fun _ => rfl⟩
    | 2 =>
      cases eq
      refine ⟨Application.Tests.recordType,?_,rfl,rfl,rfl⟩
      exact (inferredQuery (prior := [.plain (.slice job),.procedure fn]) (j := 1)
        (decl := fn) (args := [.native "int",.native "bool"]) rfl).mpr ⟨rfl,rfl,rfl⟩
    | _+3 => cases eq

theorem wrongOrder :
    typeAt [.procedure fn] none (some (.resultOf 0 [.native "bool",.native "int"])) = none ∧
    typeAt [.procedure fn] (some (.plain job)) (some (.resultOf 0 [])) = some job := by
  refine ⟨inconsistent (head := fn) rfl ?_,rfl⟩
  intro diff
  change [Ground.native "int",.native "bool"] = [.native "bool",.native "int"] at diff
  simp at diff

end Production.Standard.General.Source.Sequence.Fold.TypeTests
