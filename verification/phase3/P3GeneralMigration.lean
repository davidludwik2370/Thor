import P3GeneralDialect
import P3GeneralObservations

/- A migration may change spellings and source offsets. Relate names
   by their original declaration identities. The source map for each
   migrated occurrence has to supply those identities independently. -/
namespace Production.Standard.General.Rename
open PartC
set_option autoImplicit false

inductive Role where
  | localName
  | typeName
  | generic
  | member
  | link
  | packageName
  | configuration
  | external
  deriving DecidableEq

def collision (x : String) := ["fn","set","or_panic","Integer","Rational"].contains x

-- All configurations participate. This includes declarations hidden by
-- a conditional in the current configuration. A reflected spelling in
-- one file can also constrain a named argument in a different one.
abbrev Row := String × Callee
abbrev Index := List (String × Role)
def held (all : Index) (x : String) :=
  all.any fun r => r.1 == x && (r.2 == .typeName || r.2 == .generic)

def spell (all : Index) (proposal : Row → String) (role : Role) (r : Row) :=
  if role == .localName && collision r.1 && !(held all r.1) then proposal r else r.1

theorem fixed (all proposal role r) (keep : role ≠ Role.localName) :
    spell all proposal role r = r.1 := by simp [spell,keep]

theorem reflected {all : Index} {name : String} {role : Role} (p : (name,role) ∈ all)
    (tag : role = .typeName ∨ role = .generic) (proposal key useRole) :
    spell all proposal useRole (name,key) = name := by
  have keep : held all name := by
    apply List.any_eq_true.mpr
    exact ⟨_,p,by simp [tag]⟩
  simp [spell,keep]

def dest (rename : Row → String) (r : Row) : Row := (rename r,r.2)
def rewrite (rename : Row → String) (env : Lexical Callee) : Lexical Callee :=
  env.map fun scope => scope.map (dest rename)

-- Freshness is relative to a particular lexical use. Only rows before
-- the chosen declaration can capture a use, and an existing alias in
-- the same package does not justify changing an unrelated scope.
def Clear (rename : Row → String) (use : Row) (prior : List Row) :=
  ∀ other ∈ prior, rename use ≠ rename other

theorem keeps {env : Lexical Callee} {prior rest : List Row} {use : Row}
    (found : env.flatten = prior ++ use :: rest)
    (old : ∀ x ∈ prior, (use.1 != x.1) = true) {name : Row → String}
    (fresh : Clear name use prior) :
    nearest env use.1 = some use.2 ∧
      nearest (rewrite name env) (name use) = some use.2 := by
  refine ⟨(General.origin _ _ _).mpr ⟨prior,rest,by simpa using found,old⟩,?_⟩
  refine (General.origin _ _ _).mpr ⟨prior.map (dest name),rest.map (dest name),?_,?_⟩
  · unfold rewrite
    rw [← List.map_flatten,found,List.map_append,List.map_cons]
    rfl
  · intro p mem
    obtain ⟨x,inPrior,rfl⟩ := List.mem_map.mp mem
    exact bne_iff_ne.mpr (fresh x inPrior)

theorem captured {env : Lexical Callee} {prior rest : List Row} {use other : Row}
    (found : env.flatten = prior ++ other :: rest) {name : Row → String}
    (conflict : name use = name other) (fresh : Clear name other prior)
    (different : use.2 ≠ other.2) :
    nearest (rewrite name env) (name use) ≠ some use.2 := by
  rw [conflict]
  have first : nearest (rewrite name env) (name other) = some other.2 := by
    apply (General.origin _ _ _).mpr
    refine ⟨prior.map (dest name),rest.map (dest name),?_,?_⟩
    · unfold rewrite
      rw [← List.map_flatten,found,List.map_append,List.map_cons]
      rfl
    · intro x mem
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
      exact bne_iff_ne.mpr (fresh p h)
  rw [first]
  exact fun eq => different (Option.some.inj eq).symm

-- Equality here is at the observation boundary, including access
-- histories and fault sites. Compile success by itself is insufficient.
structure PublicNames where
  types : List String
  parameters : List (Callee × List String)
  members : List (Callee × List String)
  links : List (Callee × String)
  deriving DecidableEq

structure Preserved (old new : PublicNames) (odin thor : Behavior) : Prop where
  reflection : old = new
  execution : Equivalent odin thor

theorem sameArguments {old new a b} (p : Preserved old new a b) (k : Callee) :
    old.parameters.lookup k = new.parameters.lookup k ∧
    old.members.lookup k = new.members.lookup k ∧ old.links.lookup k = new.links.lookup k := by
  simp [p.reflection]

theorem sameVerdict {old new a b} (p : Preserved old new a b) :
    Vetting.Safe a.memory ↔ Vetting.Safe b.memory :=
  ⟨p.execution.accesses.safe,p.execution.accesses.swap.safe⟩

end Production.Standard.General.Rename
