import P3GeneralTypeProofs

/- The store and the host image serialize a representation. Only
   declaration formation and explicit conversions may select a name. -/
namespace Production.Standard.General.Resolved.Core.Scalars
open PartC Control
set_option maxHeartbeats 3500000
set_option autoImplicit false

theorem representation (r : ScalarRep) :
    r.abi.reprOf = some r ∧ r.abi.storage = r.abi := by cases r <;> exact ⟨rfl,rfl⟩

theorem sameStorage {a b x t : Abi}
    (ok : shape (.relabel a b) [x] = some t) :
    x = a ∧ t = b ∧ x.storage = t.storage ∧ x.reprOf.isSome := by
  simp [shape,Option.bind_eq_some_iff,guard,failure] at ok
  rcases ok with ⟨⟨rfl,h,s⟩,rfl⟩
  exact ⟨rfl,rfl,s,h⟩

theorem scalarValue (site : Site) (a b : Abi) (v : Item) :
    primitive site (.scalar (.relabel a b)) [v] = values [v] := rfl

theorem typedSlot (t u : Abi) :
    primShape (.scalarCell t) [.value u] = some [.cell t] ↔ t = u ∧ t.reprOf.isSome := by
  change ((do
    guard (t == u && t.reprOf.isSome)
    pure [Resolved.Formation.Kind.cell t]) : Option Returns) = some [.cell t] ↔ _
  cases t.reprOf <;> simp [Option.bind_eq_some_iff,guard,failure]

theorem noImplicit (a b : Identity) (r : ScalarRep) (different : a ≠ b) :
    primShape (.ascribe (.named a r)) [.value (.named b r)] = none ∧
    primShape (.scalarCell (.named a r)) [.value (.named b r)] = none := by
  change ((if Abi.named b r = Abi.named a r then some [Resolved.Formation.Kind.value (Abi.named a r)]
    else none) = none) ∧
    ((do
      guard (Abi.named a r == Abi.named b r && (Abi.named a r).reprOf.isSome)
      pure [Resolved.Formation.Kind.cell (Abi.named a r)]) : Option Returns) = none
  simp [different,Ne.symm different,guard,failure]

-- A successful decode recovers all bytes and cannot insert references
-- or ignore surplus bytes at the end of a narrower value.
theorem sameImage {rep : ScalarRep} {raw : Value} {x : Item}
    (ok : recover rep raw = some x) :
    image rep x = some raw ∧ raw.ty = tag rep ∧
    raw.bits.length = bytes rep ∧ raw.references = [] := by
  unfold recover at ok
  obtain ⟨v,_,back⟩ := Option.bind_eq_some_iff.mp ok
  simp [Option.bind_eq_some_iff,guard,failure] at back
  obtain ⟨h,rfl⟩ := back
  refine ⟨h,?_⟩
  obtain ⟨n,_,enc⟩ := Option.bind_eq_some_iff.mp h
  cases enc
  simp

theorem uniqueImage {rep : ScalarRep} {a b : Value} {x : Item}
    (l : recover rep a = some x) (r : recover rep b = some x) : a = b :=
  Option.some.inj ((sameImage l).1.symm.trans (sameImage r).1)

theorem rejectPointers {raw : Value} (bad : raw.references ≠ []) (rep : ScalarRep) :
    recover rep raw = none := by
  cases h : recover rep raw with
  | none => rfl
  | some x => exact False.elim (bad (sameImage h).2.2.2)

theorem wrapBits (w : WordType) (x : Int) :
    wrap w x % (2^w.width : Int) = x % (2^w.width : Int) := by
  unfold wrap
  dsimp
  split
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod, Int.emod_emod]
  · rw [Int.emod_emod]

theorem secondsSplit (x : Int) :
    1000000000 * x.tdiv 1000000000 + x.tmod 1000000000 = x ∧
    (x.tmod 1000000000).natAbs < 1000000000 ∧
    (-x).tmod 1000000000 = -x.tmod 1000000000 ∧
    (-x).tdiv 1000000000 = -x.tdiv 1000000000 := by
  refine ⟨Int.mul_tdiv_add_tmod ..,?_,Int.neg_tmod ..,Int.neg_tdiv ..⟩
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (by decide)

-- These controls are independent of image. Include both signs of zero,
-- a negative normal value, and the minimum positive subnormal.
theorem bitExamples :
    (Floating.make 0 true .half >>= binaryImage) = some 32768 ∧
    (Floating.make 0 false .half >>= binaryImage) = some 0 ∧
    (Floating.make (-1.5) false .single >>= binaryImage) = some 0xbfc00000 ∧
    (Floating.make (Rat.divInt 1 (2^24)) false .half >>= binaryImage) = some 1 ∧
    (binaryValue .double 0x3ff0000000000000).map Floating.Value.signed = some 1 ∧
    (binaryValue .half 0x7c00).isNone := by
  decide +kernel

end Production.Standard.General.Resolved.Core.Scalars

namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

theorem canonicalScalarKey {c : SourceTypes} {x y : Abi} {key : String}
    (a : spelling c x = some key) (b : spelling c y = some key) : x = y :=
  Option.some.inj ((spellingRecovers a).symm.trans (spellingRecovers b))

theorem packageNotSdk (k : String) (rep : ScalarRep) :
    Abi.named (.localName k) rep ≠ Abi.duration := by simp [Abi.duration]

theorem timeIdentity {scope ts t} (ok : timeType scope ts = some t) : t = Abi.duration := by
  simp only [timeType] at ok
  split at ok <;> simp [Option.bind_eq_some_iff,guard,failure] at ok
  all_goals grind

end Production.Standard.General.Reference.Surface
