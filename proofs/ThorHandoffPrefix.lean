import ThorSharedOutput

/- The path digest is arbitrary. Correctness does not require a unique
   hash. Compute the leading six bytes in lowercase hex and displace
   the private name exactly as the native source reader does. -/
namespace ThorHandoffPrefix
open ThorScalar (Bytes digit)
open ThorSharedOutput (pre validSalt initial suffixOK)

def nibble (i : Nat) : UInt8 := (if i < 10 then 48 + i else 87 + i).toUInt8
def pair (b : UInt8) := [nibble (b.toNat / 16), nibble (b.toNat % 16)]
def seed (digest : Bytes) := (List.range 6).flatMap fun i => pair (digest[i]?.getD 0)

theorem hexadecimal (i : Nat) (small : i < 16) :
    (digit (nibble i) || (97 ≤ nibble i && nibble i ≤ 102)) = true := by
  have all : ∀ j : Fin 16, (digit (nibble j) || (97 ≤ nibble j && nibble j ≤ 102)) = true := by decide
  exact all ⟨i,small⟩

theorem initialSeed (digest : Bytes) : initial (seed digest) := by
  rw [initial,Bool.and_eq_true_iff]
  constructor
  · rfl
  · apply List.all_eq_true.mpr
    intro x m
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp m
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hit
    have bound := (digest[i]?.getD 0).toNat_lt
    rcases hit with rfl|rfl <;> apply hexadecimal <;> omega

def contains (p : Bytes) : Bytes → Bool
  | [] => p.isEmpty
  | a::s => p.isPrefixOf (a::s) || contains p s

theorem occurs (p s) : contains p s ↔ p <:+: s := by
  induction s with
  | nil => simp [contains]
  | cons a s ih => simp [contains,List.infix_cons_iff,ih]

def extend (salt : Bytes) := salt ++ [95,120]

theorem append (salt) : pre (extend salt) = pre salt ++ [120,95] := by
  simp [extend,pre,List.append_assoc]

theorem suffix {xs} (ok : suffixOK xs) : suffixOK (xs ++ [95,120]) := by
  match xs with
  | [] => rfl
  | [a] => simp [suffixOK] at ok
  | a::b::rest =>
    rw [suffixOK] at ok
    rw [List.cons_append,List.cons_append,suffixOK]
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,suffix (Bool.and_eq_true_iff.mp ok).2⟩

theorem valid {salt} (ok : validSalt salt) : validSalt (extend salt) := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp first).1
  rw [List.length_take] at h
  have long : 12 ≤ salt.length := by omega
  rw [validSalt,extend,List.take_append_of_le_length long,List.drop_append_of_le_length long]
  exact Bool.and_eq_true_iff.mpr ⟨first,suffix rest⟩

def choose (raw : Bytes) : Nat → Bytes → Bytes
  | 0, salt => salt
  | n+1, salt => if contains (pre salt) raw then choose raw n (extend salt) else salt

def salt (digest raw : Bytes) := choose raw raw.length (seed digest)

theorem terminates {raw n s} (ok : validSalt s) (room : raw.length < (pre s).length + n) :
    validSalt (choose raw n s) ∧ ¬ pre (choose raw n s) <:+: raw := by
  induction n generalizing s with
  | zero => exact ⟨ok,fun h => Nat.not_le_of_lt room h.length_le⟩
  | succ n ih =>
    rw [choose]
    split
    · apply ih (valid ok)
      rw [append,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega
    · next no => exact ⟨ok,fun h => no ((occurs ..).mpr h)⟩

theorem fresh (digest raw : Bytes) :
    validSalt (salt digest raw) ∧ ¬ pre (salt digest raw) <:+: raw := by
  have first := initialSeed digest
  have size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp first).1
  apply terminates
  · rw [validSalt,← size,List.take_length,List.drop_length]
    exact Bool.and_eq_true_iff.mpr ⟨first,rfl⟩
  · simp [pre,List.length_append]; omega

end ThorHandoffPrefix
