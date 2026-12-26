import P3GeneralFunctions
import P3GeneralApplication
import P3GeneralTargets

/- The static interface and the selected implementation have different
   jobs. A result query sees the former, even if the stored target is nil.
   Entering the body and computing its effects use the latter. -/
namespace Production.Standard.General.Application.Callable
open PartC Linking
set_option autoImplicit false

abbrev Header := Head Ground
abbrev Candidate := Names.Eligible Header

-- Overload filtering precedes ranking. An observation of one successful
-- candidate cannot stand in for the whole eligible set. The selected
-- key includes its type and value substitution, not just its declaration.
def pick (xs : List Candidate) : Option Header := do
  let chosen ← Names.resolve xs
  guard (chosen.declaration == chosen.data.key)
  return chosen.data

theorem winner {xs h} (selected : pick xs = some h) :
    ∃ c ∈ xs, c.declaration = h.key ∧ c.data = h ∧
      (∀ d ∈ xs, c.rank ≤ d.rank) ∧ (∀ d ∈ xs, c.rank = d.rank → c = d) := by
  unfold pick at selected
  obtain ⟨c,one,selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_,same,selected⟩ := Option.bind_eq_some_iff.mp selected
  cases selected
  obtain ⟨mem,best,unique⟩ := Names.unique one
  simp [guard,failure] at same
  exact ⟨c,mem,same,rfl,best,unique⟩

-- Already converted, ordered argument packs. A query is not supplied
-- a heap, a callback object, an execution plan or a witness of return.
def Query (decl : Header) (args : List Ground) (result : Ground) :=
  checkedQuery decl.signature args decl.outputs result

theorem singleType {decl args a b} (first : Query decl args a)
    (second : Query decl args b) : a = b :=
  Option.some.inj (first.2.2.symm.trans second.2.2)

-- Processing a callback binder extends the *same* declaration prefix
-- used by all later defaults. Each default sees the preceding results.
noncomputable def extend (prior : List Binding) (decl : Header)
    (rest : List (Option Ground × Default)) : Option (List Binding) :=
  complete (prior ++ [.procedure decl]) rest

theorem dependent {decl args t} (ok : Query decl args t) (prior tail) :
    extend prior decl ((none,.resultOf prior.length args)::tail) =
      complete (prior ++ [.procedure decl] ++ [.plain t]) tail := by
  have hit := fromCall (prior := prior ++ [.procedure decl]) (i := prior.length)
    (by simp) ok
  simp [extend,complete,hit]

-- A callable stored in a cell has a permanent declared interface.
-- Rebinding can only change the implementation. There is no conversion
-- from an arbitrary procedure to a pure function.
structure Cell where
  declared : Header
  target : Option Callee

def accepts (facts : ParameterUse.Facts) (table : Callee → Option Header) (decl : Header) (k : Callee) :=
  ∃ body, table k = some body ∧ body.key = k ∧ ParameterUse.Fits facts decl.signature body

-- A put installs a resolved declaration. Copies from a variable also
-- have to satisfy Copies at their source interface.
inductive Set (facts : ParameterUse.Facts) (table : Callee → Option Header) (before : Cell) : Option Callee → Cell → Prop where
  | clear : Set facts table before none {before with target := none}
  | put {k} : accepts facts table before.declared k → Set facts table before (some k)
      {before with target := some k}

inductive Writes (facts : ParameterUse.Facts) (table : Callee → Option Header) :
    Cell → List (Option Callee) → Cell → Prop where
  | start (c) : Writes facts table c [] c
  | more {a b c xs x} : Writes facts table a xs b → Set facts table b x c → Writes facts table a (xs ++ [x]) c

theorem sameDeclaration {facts table a xs b} (ran : Writes facts table a xs b) :
    b.declared = a.declared := by
  induction ran with
  | start => rfl
  | more _ change ih => cases change <;> exact ih

theorem stableQuery {facts table a xs b} (ran : Writes facts table a xs b) (args t) :
    Query b.declared args t ↔ Query a.declared args t := by rw [sameDeclaration ran]

theorem latest {facts table a k b} (change : Set facts table a k b) :
    b.target = k ∧ ∀ j, k = some j → accepts facts table b.declared j := by
  cases change with
  | clear => exact ⟨rfl,by simp⟩
  | put ok => exact ⟨rfl,fun _ eq => Option.some.inj eq ▸ ok⟩

-- The default helper can be selected only for a missing direct-call
-- argument. The helper is specialized at the defining occurrence.
def argument (written : Option (Option Callee)) (direct : Bool) (helper : Inline)
    (candidates : Site → List Candidate) : Option (Option Callee) :=
  callback written direct helper fun site => do
    let selected ← pick (candidates site)
    guard (selected.key.1 == site)
    return some selected.key

theorem supplied (value direct helper candidates) :
    argument (some value) direct helper candidates = some value := rfl

theorem fallback {direct helper candidates k}
    (used : argument none direct helper candidates = some k) :
    direct ∧ helper.allowed ∧ ∃ h, pick (candidates helper.declaration) = some h ∧
      h.key.1 = helper.declaration ∧ k = some h.key := by
  obtain ⟨yes,ok,found⟩ := omission used
  obtain ⟨h,chosen,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,site,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  simp [guard,failure] at site
  exact ⟨yes,ok,h,chosen,site,rfl⟩

-- Runtime lookup reads the current value once. The symbol table uses
-- the complete key from this read, with no name-based second lookup.
def loaded (targets : List Callee) (decl : Header) (raw : Value) : Option Cell :=
  (Resolved.Core.Targets.decode targets raw).map (Cell.mk decl)

theorem reload {targets k raw} (written : Resolved.Core.Targets.encode targets k = some raw)
    (decl : Header) : loaded targets decl raw = some ⟨decl,k⟩ := by
  simp [loaded,Resolved.Core.Targets.recovered written]

end Production.Standard.General.Application.Callable


