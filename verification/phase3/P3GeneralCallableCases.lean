import P3GeneralDispatch
import P3GeneralApplicationCases
import P3GeneralFunctionCases

namespace Production.Standard.General.Application.Callable.Examples
open PartC Control.Cases Linking Functions.Cases
set_option autoImplicit false
set_option maxRecDepth 35000

-- Two value specializations of the same declaration, with a common
-- callable type but labels different from the declared interface.
def body (n : Nat) : Header :=
  {Application.Tests.head with key := instanceKey n,outputs :=
    [⟨.native "int",some ("amount",site 8)⟩,⟨.native "bool",some ("ok",site 9)⟩]}
def table (k : Callee) : Option Header :=
  if k = instanceKey 4 then some (body 4) else
  if k = instanceKey 5 then some (body 5) else none
def optionAt (n rank : Nat) : Candidate := ⟨instanceKey n,body n,rank⟩

theorem overloads :
    pick [optionAt 5 8,optionAt 4 7] = some (body 4) ∧
    pick [optionAt 4 7,optionAt 5 8] = some (body 4) ∧
    pick [optionAt 4 7,optionAt 5 7] = none ∧
    pick [{optionAt 4 7 with data := body 5}] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

def helper : Inline := ⟨site 23,[site 9],[site 9],[]⟩
def group (_ : Site) := [optionAt 5 8,optionAt 4 7]

theorem defaults :
    argument none true helper group = some (some (instanceKey 4)) ∧
    argument (some none) true helper group = some none ∧
    argument none false helper group = none ∧
    argument none true {helper with declaration := site 31} group = none ∧
    argument none true {helper with capturesRuntime := [site 1]} group = none ∧
    argument (some (some (instanceKey 5))) true {helper with capturesRuntime := [site 1]}
      group = some (some (instanceKey 5)) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def atStart : Cell := ⟨Application.Tests.head,none⟩
def atEnd : Cell := ⟨Application.Tests.head,some (instanceKey 5)⟩
theorem reassigned : Writes (exampleProgram true).permissions table atStart
    [some (instanceKey 4),none,some (instanceKey 5)] atEnd := by
  refine .more (.more (.more (.start _) (.put ?_)) .clear) (.put ?_)
  · exact ⟨body 4,rfl,rfl,⟨⟨fun h => h,rfl,rfl,rfl⟩,fun _ h => .inl h⟩⟩
  · exact ⟨body 5,rfl,rfl,⟨⟨fun h => h,rfl,rfl,rfl⟩,fun _ h => .inl h⟩⟩

theorem queryLabels :
    Query atEnd.declared [] Application.Tests.recordType ∧
    ¬Query (body 5) [] Application.Tests.recordType ∧
    ¬Query atEnd.declared [.native "int"] Application.Tests.recordType ∧
    extend [.plain (.native "int")] atEnd.declared
      [(none,.resultOf 1 []),(none,.sliceOf (.parameter 2))] =
    some [.plain (.native "int"),.procedure atEnd.declared,
      .plain Application.Tests.recordType,.plain (.slice Application.Tests.recordType)] := by
  refine ⟨(stableQuery reassigned _ _).mpr Application.Tests.naming.1,?_,?_,rfl⟩
  · intro q
    have bad := q.2.2
    simp [body,query,fields,Application.Tests.recordType] at bad
  · exact Application.Tests.naming.2.1

theorem wrongKey :
    ¬accepts (exampleProgram true).permissions (fun _ => some (body 4)) atStart.declared (instanceKey 5) := by
  rintro ⟨b,eq,key,_⟩
  cases eq
  exact (by decide +kernel : instanceKey 4 ≠ instanceKey 5) key

theorem wrongEffect :
    ¬accepts (exampleProgram true).permissions table {atStart.declared with pureFn := true} (instanceKey 4) := by
  rintro ⟨b,eq,_,compatible⟩
  have known : some (body 4) = some b := eq
  cases known
  exact Bool.false_ne_true (compatible.1.1 rfl)

def useSite : Use := ⟨key 0,some 1,⟨callee true,some (instanceKey 4)⟩⟩
theorem exactEdges : covers (exampleProgram true) (fun u => u = useSite) := by
  intro e
  constructor
  · intro eq
    exact ⟨useSite,instanceKey 4,rfl,rfl,eq⟩
  · rintro ⟨u,k,rfl,found,rfl⟩
    have selected : some (instanceKey 4) = some k := found
    cases selected
    rfl

-- Even an explicit staging request in override mode cannot omit the
-- effect of this specialization reached through a callback.
theorem nestedEffect (debug demand) :
    Staging.schedule .override debug true .explicitValue
      (work (Functions.graph (exampleProgram true)) caller ⟨true,true,true,true⟩)
       ≠ .execute demand :=
  cannotStage (u := useSite) (k := instanceKey 4) (effect := .random)
    exactEdges rfl rfl (.localEffect ⟨rfl,rfl⟩) rfl rfl

end Production.Standard.General.Application.Callable.Examples


