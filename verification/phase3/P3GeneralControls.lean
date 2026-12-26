import P3GeneralOutcomes

namespace Production.Standard.General.Controls
open PartC
set_option autoImplicit false

-- The offset is nonzero, the allocation generation is observable and
-- there is spare capacity past the logical end.
def bytes : Representation Ground := ⟨.native "u8","u8",1⟩
def triples : Representation Ground := ⟨.fixed 3 bytes.source,"[3]u8",3⟩
def base : Window := ⟨⟨4,9,7⟩,36,true,some 88⟩
def rows : Elements triples := ⟨⟨base,8,3⟩,by unfold Sequence.Fits; decide +kernel,rfl⟩

-- Project through a slice, a negative index and an immutable alias.
-- A subsequent writable field projection cannot regain permission.
def path (mutate : Bool) : Option Window := do
  let sub ← rows.cut 2 7
  let last ← sub.atIndex false (-1)
  let protectedRow ← last.project triples 0 mutate
  return (← protectedRow.project bytes 1 true).region

theorem slice :
    path true = some ⟨⟨4,9,26⟩,1,true,none⟩ ∧
    path false = some ⟨⟨4,9,26⟩,1,false,none⟩ ∧
    (rows.atIndex false 8).isNone ∧ (rows.atIndex false (-9)).isNone ∧
    (rows.atIndex true (-1)).isNone ∧ (rows.atIndex false (-8)).isSome ∧
    (rows.atIndex false (2^128 + 1)).isNone ∧ (rows.atIndex false (1 - 2^128)).isNone ∧
    (rows.cut 4 4).isSome ∧ (rows.cut 5 4).isNone ∧ (rows.cut 0 9).isNone := by
  decide +kernel

def empty : Representation Ground := ⟨.aggregate "struct" [],"Empty",0⟩
def zeros : Elements empty := ⟨⟨{base with size := 0},5,0⟩,by unfold Sequence.Fits; decide +kernel,rfl⟩

theorem zeroWidth :
    (zeros.atIndex false (-5)).isSome ∧ (zeros.atIndex false 4).isSome ∧
    (zeros.atIndex false 5).isNone ∧
    (zeros.cut 1 4).map (fun a => (a.view.count,a.view.backing.size)) = some (3,0) ∧
    ((zeros.cut 4 4).bind fun a => a.atIndex false 0).isNone := by
  decide +kernel

-- Two correct-looking representations may denote distinct types or
-- different contracts. Size or ABI equality alone cannot settle this.
theorem distinct (a b : Callee) (different : a ≠ b) (nativeName : String) (width : Nat) :
    Representation.mk (Ground.declared a) nativeName width ≠
    Representation.mk (Ground.declared b) nativeName width := by
  intro eq
  exact different (Ground.declared.inj (congrArg Representation.source eq))

def plain : Calls.Arrow := ⟨false,[.int],some .int⟩
def pureCall : Calls.Arrow := {plain with pureFn := true}

theorem noUpgrade :
    plain.abi = pureCall.abi ∧ (contractOf plain).Accepts (contractOf pureCall) ∧
    ¬(contractOf pureCall).Accepts (contractOf plain) := by
  rw [callback,callback]
  decide +kernel

theorem boundaries :
    Constants.fits "i8" (-128) ∧ Constants.fits "i8" 127 ∧
    ¬Constants.fits "i8" 128 ∧ ¬Constants.fits "i8" (-129) ∧
    Constants.fits "u8" 255 ∧ ¬Constants.fits "u8" (-1) ∧
    ¬Constants.fits "u8" 256 ∧
    (Calls.materialize (.integer (-(2^63)))).isSome ∧
    (Calls.materialize (.integer (2^63))).isNone := by decide +kernel

theorem instances (c : Callee) (a b : Nat) (different : a ≠ b) :
    slot c false a ≠ slot c false b ∧ slot c true a = slot c true b ∧
    slot c false a ≠ slot c true a := by
  simp [slotExact,different]

theorem missingIsNotRejection (w : ThorShipReads.World) (cause : Cause) (more : List Cause) :
    assess w none ≠ assess w (some (.reject cause more)) ∧
    assess w none ≠ .diverges ∧
    assess w (some (.reject cause more)) = .decided (.invalid cause more) := by
  simp [assess,Flow.resolve]

end Production.Standard.General.Controls
