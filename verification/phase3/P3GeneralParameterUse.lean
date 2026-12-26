import P3GeneralSafety

namespace Production.Standard.General.ParameterUse
open PartC Lifetime Linking
set_option autoImplicit false

-- The use graph is instantiated before erasing parameter contracts.
-- An imported signature need not have a body available for inspection.
structure Facts where
  uses : Uses
  inspected : Callee → Site → Prop

def mode : Calls.Permission → Mode
  | .readOnly => .readOnly
  | .writable => .writable
  | .inferred => .infer

def permitted (facts : Facts) (k : Callee) (f : Formal Ground) (route : Route)
    (mayWrite : Prop) :=
  Lifetime.accepts facts.uses ⟨k,f.binder,route⟩ mayWrite (mode f.param.permission)

-- A verified reader needs no writable input, even after forwarding it.
-- An explicit writable contract still requires permission in a no-op.
def reader (facts : Facts) (k : Callee) (f : Formal Ground) :=
  facts.inspected k f.binder ∧ ∀ route, permitted facts k f route False

theorem unknown {facts k f route}
    (unresolved : facts.uses.unknown ⟨k,f.binder,route⟩) : ¬reader facts k f := by
  intro yes
  have no := yes.2 route
  have need := NeedsWrite.uncertain unresolved
  unfold permitted at no
  cases e : f.param.permission <;> rw [e] at no
  · exact no need
  · exact no need
  · exact no

theorem explicitWrite {facts k f} (writable : f.param.permission = .writable) :
    ¬reader facts k f := by
  intro yes
  have no := yes.2 []
  unfold permitted at no
  rw [writable] at no
  exact no

-- Check the ordinary signature first, including locked defaults and
-- the permissions of nested callback types. Only the immediately
-- following parameter's access qualifier has a separate conversion.
def bare (s : Signature Ground) : Signature Ground :=
  {s with arguments := s.arguments.map fun p => {p with permission := .inferred}}

def requires (s : Signature Ground) (i : Nat) :=
  ∃ a, s.arguments[i]? = some a ∧ a.permission = .readOnly

-- A stored, possibly changed value supplies its declared contract.
-- Its initializer cannot establish a stronger contract later.
def Forwards (dst src : Signature Ground) :=
  (bare dst).Accepts (bare src) ∧ ∀ i, requires dst i → requires src i

-- At a fixed declaration the selected specialization can also supply
-- a proof for an inferred slot. Keep its original key and formal site.
def Fits (facts : Facts) (dst : Signature Ground) (src : Head Ground) :=
  (bare dst).Accepts (bare src.signature) ∧
    ∀ i, requires dst i → requires src.signature i ∨
      ∃ f, src.inputs[i]? = some f ∧ reader facts src.key f

theorem direct (facts : Facts) (h : Head Ground) : Fits facts h.signature h :=
  ⟨⟨fun x => x,rfl,rfl,rfl⟩,fun _ h => .inl h⟩

theorem pass {facts a b c} (first : Fits facts b a) (next : Forwards c b) :
    Fits facts c a :=
  ⟨Signature.compose first.1 next.1,fun i yes => first.2 i (next.2 i yes)⟩

theorem transitive {a b c} (ab : Forwards b a) (bc : Forwards c b) :
    Forwards c a :=
  ⟨Signature.compose ab.1 bc.1,fun i yes => ab.2 i (bc.2 i yes)⟩

end Production.Standard.General.ParameterUse
