import P3GeneralCatalogCases
import P3GeneralAgenda

namespace Production.Standard.General.Source.Sequence.Fold.Prerequisites.Tests
open PartC Catalog.Tests
set_option autoImplicit false

def selectKey : Callee := (("a.thor",12,13),[])
def n : Callee := (("b.thor",4,6),[])
def values (k : Callee) : Answer Nat :=
  if k == gate then .guard true else .value 42

def ordered : Ledger Nat := ⟨[gate,n,selectKey],values⟩
def blocked : Ledger Nat := ⟨[selectKey,gate,n],values⟩
def source := Catalog.Tests.project (file .all)
def rhs := Input.named (useAt "n") []

theorem forward :
    read source ordered (ordered.rank selectKey) rhs = some (.answer (.value 42)) ∧
    read source blocked (blocked.rank selectKey) rhs = none ∧
    read source ordered (ordered.rank n) rhs = none ∧
    read source ordered (ordered.rank selectKey) (.named (useAt "n") [("T",⟨"type",[8],[]⟩)]) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A recursive call resolves the procedure, without requiring a result
-- from the procedure's own invocation. A header hidden under its own
-- guard cannot justify evaluating that guard.
theorem recursion :
    read source ordered (ordered.rank n) (.header (useAt "n")) =
      some (.header (name "n" "b.thor")) ∧
    read source ordered (ordered.rank gate) (.header (useAt "n")) = none :=
  ⟨rfl,rfl⟩

theorem skipped :
    let bad := Input.named (useAt "missing") []
    operands source ordered 2 [⟨flag false,bad⟩,⟨[],rhs⟩] = some [.answer (.value 42)] ∧
    operands source ordered 2 [⟨flag true,bad⟩,⟨[],rhs⟩] = none ∧
    operands source ordered 0 [⟨flag false,bad⟩] = none :=
  ⟨rfl,rfl,rfl⟩

theorem changedBinding :
    let src := Catalog.Tests.project (file .all [⟨[([selectKey],true)],name "n" "a.thor" true⟩])
    let l : Ledger Nat := ⟨[gate,n,selectKey],fun _ => .guard true⟩
    Catalog.resolve src (flags l 1) (useAt "n") = some (name "n" "b.thor") ∧
    Catalog.resolve src (final l) (useAt "n") = some (name "n" "a.thor" true) ∧
    find src l 1 (useAt "n") = none :=
  ⟨rfl,rfl,rfl⟩

-- The completed file environment used by the positive example is
-- inhabited, with assembly order independent of its declaration order.
theorem linked (env : Origin.Environment) :
    Catalog.Complete source (final ordered)
      {env with modules := Catalog.modules source (final ordered)} := by
  refine ⟨rfl,?_,?_,?_⟩
  · change [("main",0,0),("lib",0,0)].Nodup
    decide
  · change ["a.thor","b.thor","lib.thor"].Nodup
    decide
  · intro u mem f fileMem
    simp only [source,Catalog.Tests.project,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · simp only [app,List.mem_cons,List.not_mem_nil,or_false] at fileMem
      rcases fileMem with rfl|rfl
      · exact ⟨by simp [file],by simp [file,Catalog.active],rfl⟩
      · refine ⟨?_,by simp,rfl⟩
        intro d hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl|rfl <;> exact ⟨rfl,rfl⟩
    · simp only [library,List.mem_cons,List.not_mem_nil,or_false] at fileMem
      subst f
      refine ⟨?_,by simp,rfl⟩
      intro d hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl <;> exact ⟨rfl,rfl⟩

def decideGate (cfg : Guards.Settings) (c : Context) : Task cfg c Nat :=
  ⟨gate,[],[],fun _ => some (.known (.guard true))⟩
def valueOfN (cfg : Guards.Settings) (c : Context) : Task cfg c Nat :=
  ⟨n,flag true,[],fun _ => some (.known (.value 42))⟩
def useN (cfg : Guards.Settings) (c : Context) : Task cfg c Nat :=
  ⟨selectKey,[],[⟨[],rhs⟩],fun args => match args with
    | [.answer (.value v)] => some (.known (.value v))
    | _ => none⟩

variable (cfg : Guards.Settings) (c : Context)
def jobs := [useN cfg c,decideGate cfg c,valueOfN cfg c]

-- An actual production order need not equal source order.
theorem ready (linked : Catalog.Complete source (final ordered) c.source.vocabulary.environment) :
    Prepared source (jobs cfg c) ordered (fun _ => []) := by
  refine ⟨linked,?_,by decide,?_,?_,?_⟩
  · change [selectKey,gate,n].Nodup
    decide
  · intro k mem
    change k ∈ [gate,n,selectKey] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨decideGate cfg c,by simp [jobs],rfl⟩
    · exact ⟨valueOfN cfg c,by simp [jobs],rfl⟩
    · exact ⟨useN cfg c,by simp [jobs],rfl⟩
  · intro t member
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> rfl
  · intro t member _
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact ⟨rfl,[.answer (.value 42)],.known (.value 42),rfl,rfl,.known _⟩
    · exact ⟨rfl,[],.known (.guard true),rfl,rfl,.known _⟩
    · exact ⟨rfl,[],.known (.value 42),rfl,rfl,.known _⟩

-- The proposed final value of the test cannot make the declaration
-- it needs available earlier, even when the choice looks consistent.
theorem selfSupport :
    let depends : Task cfg c Nat := {decideGate cfg c with reads := [⟨[],rhs⟩]}
    ¬ Established source ordered depends [] := by
  intro depends claim
  obtain ⟨_,_,_,ok,_⟩ := claim
  have off : operands source ordered (ordered.rank depends.key) depends.reads = none := rfl
  rw [off] at ok
  contradiction

-- A genuine loop through two different keys fails in *every* order.
theorem mutualValues {l : Ledger Nat} {ts : List (Task cfg c Nat)} {es}
    {one two : Task cfg c Nat} (a : one ∈ ts) (b : two ∈ ts)
    (first : one.path = []) (second : two.path = [])
    (left : one.reads = [⟨[],.prior two.key⟩]) (right : two.reads = [⟨[],.prior one.key⟩]) :
    ¬ Prepared source ts l es := by
  intro ok
  apply noCycle ok one.key
  have f : Reads source (final l) ts one.key two.key :=
    ⟨one,a,rfl,by rw [first]; rfl,_,by rw [left]; exact List.mem_singleton_self _,rfl,.prior _⟩
  have g : Reads source (final l) ts two.key one.key :=
    ⟨two,b,rfl,by rw [second]; rfl,_,by rw [right]; exact List.mem_singleton_self _,rfl,.prior _⟩
  exact .tail (.single f) g

-- Even when the complete candidate set appears consistent, no
-- declaration waiting for its own guard may provide that guard's input.
theorem conditionalCycle {l : Ledger Nat} {ts : List (Task cfg c Nat)} {es}
    {test decl : Task cfg c Nat} (a : test ∈ ts) (b : decl ∈ ts)
    (testPath : test.path = []) (arm : decl.path = [([test.key],true)])
    (uses : test.reads = [⟨[],.prior decl.key⟩])
    (selected : final l test.key = some true) : ¬ Prepared source ts l es := by
  intro ok
  have f : Reads source (final l) ts test.key decl.key :=
    ⟨test,a,rfl,by rw [testPath]; rfl,_,by rw [uses]; exact List.mem_singleton_self _,rfl,.prior _⟩
  have lt := decreases ok (.single f)
  have seen := earlierPath ok b (by simp [arm,Catalog.active,Catalog.any,selected])
  cases h : flags l (l.rank decl.key) test.key with
  | none => simp [arm,Catalog.active,Catalog.any,h] at seen
  | some value =>
    obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp h
    exact Nat.lt_asymm lt (earlier found).1

end Production.Standard.General.Source.Sequence.Fold.Prerequisites.Tests

