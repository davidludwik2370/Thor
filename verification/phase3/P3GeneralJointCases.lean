import P3GeneralJoint
import P3GeneralLifetimeCases

namespace Production.Standard.General.Agreement.JointTests
open PartC Control Control.Cases Lifetime History Agreement.Cases
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def left : Contracts.Component := ⟨"dst",site 5,.emptySlot⟩
def right : Contracts.Component := ⟨"other",site 6,.emptySlot⟩
def payload : Contracts.Component := ⟨"data",site 7,.flat⟩
def rule : Contracts.Demand := ⟨payload,⟨.take,["data"],some test,site 8⟩,some left⟩
def clauses : Contracts.Summary := ⟨[rule],[]⟩

def source : Argument := ⟨payload,x,[],[],[]⟩
def field (name : Contracts.Component) (i : Nat) : Argument :=
  ⟨name,{x with allocation := ⟨⟨17,4,i⟩,16,true,none⟩},[],[],[]⟩

def first := field left 0
def target (i : Nat) : Frame :=
  ⟨pair.2,pair.2,[],[],some answerFlag,[first,field right i,source],[]⟩

-- Even when a guard is off the two promised destinations must not alias.
theorem overlap (i : Nat) (small : i < 16) : ¬slots (target i) first := by
  intro safe
  have sep := (safe (field right i) (by simp [target]) (by change right ≠ left; decide)).1
    (field right i).path (List.mem_cons_self ..) ⟨rfl,rfl⟩
  change 0 + 16 ≤ i ∨ i + 16 ≤ 0 at sep
  omega

theorem adjacent (i : Nat) (large : 16 ≤ i) : slots (target i) first := by
  intro y mem other
  simp only [target,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact False.elim (other rfl)
  · refine ⟨?_,by simp [field],by simp [first,field]⟩
    intro p path _
    obtain rfl := List.mem_singleton.mp path
    exact Or.inl (by change 0 + 16 ≤ i; omega)
  · refine ⟨?_,by simp [source],by simp [first,field]⟩
    intro p path same
    obtain rfl := List.mem_singleton.mp path
    exact False.elim (by have bad : (17 : Nat) = 7 := same.1; contradiction)

def currentRow := Flow.successor pair.1 5

-- Isolate the continuation after a delivery, apart from establishing
-- the source execution. There is no procedure result in this example.
def next (rows : List Window) (steps : List Row) : Frame :=
  ⟨pair.2,later,[],steps,none,[source,{first with finalContents := rows}],[]⟩

def charge : Pure.Debt := ⟨Production.origin pair.1.base,left.binder⟩
def cleanup : Row :=
  ⟨site 1,later,some (.release currentRow),retire later currentRow.base,[moved]⟩

theorem bill (old : List Window) :
    added clauses {first with contents := old, finalContents := old ++ [currentRow]} = [charge] ∧
    added clauses {first with contents := old, finalContents := old} = [] :=
  ⟨addedOne (v := currentRow) (by exact of_decide_eq_true rfl) rfl,unchanged rfl⟩

theorem settlement :
    accounts clauses (next [] []) [] ∧
    accounts clauses (next [currentRow] [cleanup]) [] ∧
    accounts clauses (next [currentRow] []) [currentRow] ∧
    ¬accounts clauses (next [currentRow] []) [] ∧
    ¬accounts clauses (next [currentRow] []) [pair.1] ∧
    ¬accounts clauses (next [currentRow] []) [{currentRow with owner := none}] := by
  have owed : charge ∈ receipts clauses (next [currentRow] []) := List.mem_singleton_self _
  refine ⟨⟨[],.done _,by simp [Pure.settled]⟩,⟨[],.more (t := []) rfl (.done _),by simp [Pure.settled]⟩,
    ⟨_,.done _,?_⟩,?_,?_,?_⟩
  · intro debt mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨currentRow,List.mem_filter.mpr ⟨List.mem_singleton_self _,rfl⟩,rfl⟩
  · intro paidInFull
    obtain ⟨_,mem,_⟩ := mustKeep owed rfl paidInFull
    contradiction
  · intro paidInFull
    obtain ⟨_,mem,live,_⟩ := mustKeep owed rfl paidInFull
    obtain rfl := List.mem_singleton.mp mem
    exact (by decide : Flow.endable later pair.1 ≠ true) (Flow.endableIff.mpr live)
  · intro paidInFull
    obtain ⟨_,mem,live,_⟩ := mustKeep owed rfl paidInFull
    obtain rfl := List.mem_singleton.mp mem
    exact (by decide : Flow.endable later {currentRow with owner := none} ≠ true)
      (Flow.endableIff.mpr live)

theorem continuity :
    connected later [cleanup] ∧
    ¬connected pair.2 [cleanup] ∧ ¬connected later [cleanup,cleanup] := by
  have changed : pair.2 ≠ later := by decide +kernel
  have gone : later ≠ retire later currentRow.base := by decide +kernel
  refine ⟨⟨rfl,?_,trivial⟩,fun bad => changed bad.1.symm,fun bad => gone bad.2.2.1⟩
  intro a eq
  cases eq
  exact Flow.endableIff.mp (by decide +kernel)

end Production.Standard.General.Agreement.JointTests
