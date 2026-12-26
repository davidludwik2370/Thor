import P3GeneralFoldOrigin
import P3GeneralFoldRanks

/- Resolve first, then check every member of that binding. The native
   applicability judgment belongs to the original written call. An
   incomplete judgment cannot remove a competitor from an overload set. -/
namespace Production.Standard.General.Source.Sequence.Fold.Choices
open PartC Application
set_option autoImplicit false

-- A single declaration permits specialization at this call. An entry
-- representing a resolved group already identifies its member instances.
inductive Member where
  | single (atDecl : Site)
  | fixed (key : Callee)
  deriving DecidableEq

def visible (d : Names.Entry) : List Member :=
  if d.candidates.isEmpty then [.single d.site] else d.candidates.map Member.fixed

def accepts (k : Callee) : Member → Bool
  | .single p => k.1 == p
  | .fixed expected => k == expected

theorem membership {k d path pkg} :
    (∃ m ∈ visible d, accepts k m) ↔ Origin.member k (.installed path pkg d) := by
  cases e : d.candidates.isEmpty with
  | true => simp [visible,Origin.member,e,accepts]
  | false =>
    simp only [visible,Origin.member,e,Bool.false_eq_true,↓reduceIte]
    constructor
    · rintro ⟨m,mem,matchKey⟩
      obtain ⟨j,inside,rfl⟩ := List.mem_map.mp mem
      cases (beq_iff_eq.mp (show k == j from matchKey))
      exact inside
    · exact fun mem => ⟨.fixed k,List.mem_map_of_mem mem,by simp [accepts]⟩

-- For a named procedure, lookup including transparent aliases must end
-- at this declaration. A procedure literal or a
-- directly resolved selector can already have an exact key. For a stored
-- callback, route arguments separately under the declared interface.
inductive Target where
  | named (env : Origin.Environment) (x : Origin.NameAt) (decl : Names.Entry)
      (lookup : Origin.Denotes env x (.original decl))
      (known : env.definition decl.site = .declaration)
  | direct (key : Callee)

def members : Target → List Member
  | .named _ _ d _ _ => visible d
  | .direct k => [.fixed k]

-- These are facts of the pinned, pre-constraint native argument check.
-- A missing answer is none. A false where clause is still a proposal,
-- and is removed only by Conditions.collect.
inductive Answer where
  | inapplicable
  | applicable (proposal : Conditions.Proposal)

abbrev Check := Site → Invocation → Bool → Member → Option Answer

def gather (check : Member → Option Answer) : List Member → Option (List Conditions.Proposal)
  | [] => some []
  | m :: ms => do
    let result ← check m
    let tail ← gather check ms
    match result with
    | .inapplicable => return tail
    | .applicable p =>
      if accepts p.header.key m then some (p :: tail) else none

def candidates (target : Option Target) (check : Check) (site : Site)
    (src : Invocation) (spread : Bool) : Option (List Conditions.Proposal) := do
  let t ← target
  gather (check site src spread) (members t)

variable {check : Member → Option Answer} {ms : List Member} {ps : List Conditions.Proposal}

theorem reviewed (ok : gather check ms = some ps) (m) (mem : m ∈ ms) :
    check m = some .inapplicable ∨
    ∃ p ∈ ps, check m = some (.applicable p) ∧ accepts p.header.key m := by
  induction ms generalizing ps with
  | nil => cases mem
  | cons x xs ih =>
    rw [gather] at ok
    cases fact : check x with
    | none => simp [fact] at ok
    | some a =>
      cases tail : gather check xs with
      | none => simp [fact,tail] at ok
      | some rest =>
        cases a with
        | inapplicable =>
          simp [fact,tail] at ok
          subst ps
          rcases List.mem_cons.mp mem with rfl|more
          · exact .inl fact
          exact ih tail more
        | applicable p =>
          simp [fact,tail] at ok
          obtain ⟨same,rfl⟩ := ok
          rcases List.mem_cons.mp mem with rfl|more
          · exact .inr ⟨p,List.mem_cons_self,fact,same⟩
          rcases ih tail more with missed|⟨q,inside,yes,key⟩
          · exact .inl missed
          exact .inr ⟨q,List.mem_cons_of_mem _ inside,yes,key⟩

theorem original (ok : gather check ms = some ps) (p) (mem : p ∈ ps) :
    ∃ m ∈ ms, check m = some (.applicable p) ∧ accepts p.header.key m := by
  induction ms generalizing ps with
  | nil => cases ok; cases mem
  | cons x xs ih =>
    rw [gather] at ok
    cases fact : check x with
    | none => simp [fact] at ok
    | some a =>
      cases tail : gather check xs with
      | none => simp [fact,tail] at ok
      | some rest =>
        suffices (check x = some (.applicable p) ∧ accepts p.header.key x) ∨ p ∈ rest by
          rcases this with hit|more
          · exact ⟨x,List.mem_cons_self,hit⟩
          obtain ⟨m,inside,yes⟩ := ih tail more
          exact ⟨m,List.mem_cons_of_mem _ inside,yes⟩
        cases a with
        | inapplicable => simp [fact,tail] at ok; subst ps; exact .inr mem
        | applicable q =>
          simp [fact,tail] at ok
          obtain ⟨same,rfl⟩ := ok
          rcases List.mem_cons.mp mem with rfl|more
          · exact .inl ⟨fact,same⟩
          exact .inr more

theorem missing {m} (mem : m ∈ ms) (unknown : check m = none) : gather check ms = none := by
  cases result : gather check ms with
  | none => rfl
  | some ps =>
    rcases reviewed result m mem with hit|⟨_,_,hit,_⟩ <;> simp [unknown] at hit

end Production.Standard.General.Source.Sequence.Fold.Choices
