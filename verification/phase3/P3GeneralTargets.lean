import P3GeneralValues

/- Private representation of callable values in a mutable local cell.
   Only the declaration key can be observed by a call. Raw addresses,
   external pointers and pointer arithmetic do not enter this model. -/
namespace Production.Standard.General.Resolved.Core.Targets
open PartC
set_option autoImplicit false

def ordinal (targets : List Callee) : Option Callee → Option Nat
  | none => some 0
  | some key => do
    let i := targets.idxOf key
    guard (i < targets.length)
    return i+1

def encode (targets : List Callee) (key : Option Callee) : Option Value := do
  let i ← ordinal targets key
  guard (i < 2^64)
  return {Pilot.encode (BitVec.ofNat 64 i) with ty := "callback"}

def decode (targets : List Callee) (v : Value) : Option (Option Callee) := do
  guard (v.ty == "callback" && v.bits.length == 8 && v.references.isEmpty && v.bits.all (· < 256))
  match (Pilot.decode v).toNat with
  | 0 => return none
  | n+1 => return some (← targets[n]?)

private theorem radix (n width : Nat) (bound : n < 256^width) :
    (((List.range width).map fun i => (n / 256^i) % 256).foldr
      (fun b d => b + 256*d) 0) = n := by
  induction width generalizing n with
  | zero =>
    simp at bound
    simp [bound]
  | succ w ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.foldr_cons]
    have next : n / 256 < 256^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rwa [← Nat.pow_succ])
    simpa only [Function.comp_def,Nat.pow_zero,Nat.div_one,← Nat.div_div_eq_div_mul,
      Nat.pow_succ',ih _ next] using Nat.mod_add_div n 256

theorem recovered {targets key raw} (ok : encode targets key = some raw) :
    decode targets raw = some key := by
  unfold encode at ok
  obtain ⟨i,idx,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,encoded⟩ := Option.bind_eq_some_iff.mp step
  cases encoded
  simp [guard,failure] at bound
  have small : ∀ j : Nat, (i / 256^j) % 256 < 256 := fun _ => Nat.mod_lt _ (by decide)
  have val := radix i 8 (by exact bound)
  simp [decode,Pilot.encode,Pilot.decode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    List.all_eq_true,small,val]
  cases key with
  | none => simp [ordinal] at idx; subst i; rfl
  | some k =>
    simp [ordinal,guard] at idx
    split at idx
    · rename_i present
      cases idx
      change targets[targets.idxOf k]?.bind (fun x => some (some x)) = some (some k)
      rw [List.getElem?_eq_getElem present,List.getElem_idxOf present]
      rfl
    · contradiction

end Production.Standard.General.Resolved.Core.Targets