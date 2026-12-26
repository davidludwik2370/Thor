import ThorIndexBytes
namespace ThorIndexDecode
open ThorIndexPlan
abbrev Data := List Char
def block (s : Step) := (lines (emit s)).toList
def pack : List Step → Data
  | [] => epilogue.toList
  | s::ss => block s ++ pack ss

theorem serialization (xs : List Step) :
    (printBody (xs.flatMap emit)).toList = prologue.toList ++ pack xs := by
  have h : (lines (xs.flatMap emit)).toList ++ epilogue.toList = pack xs := by
    induction xs with
    | nil => rfl
    | cons s rest ih =>
      rw [List.flatMap_cons, lines, List.map_append, String.join_append,
          String.toList_append, List.append_assoc]
      exact congrArg (block s ++ ·) ih
  rw [printBody,String.toList_append,String.toList_append,List.append_assoc,h]

-- The header and terminal must match too. A short distinguishing tag
-- only selects which complete block to check.
def tag (b : Data) : Option Step :=
  [Step.saveBase,.saveIndex,.load].find? (fun op => (block op).take 40 == b.take 40)

def unpack : Nat → Data → Option (List Step)
  | 0, bytes => if bytes == epilogue.toList then some [] else none
  | n+1, bytes => do
    if bytes == epilogue.toList then return []
    let s ← tag bytes
    guard (bytes.take (block s).length == block s)
    return s :: (← unpack n (bytes.drop (block s).length))

def decode (s : String) : Option (List Step) := do
  let bytes := s.toList
  guard (bytes.take prologue.length == prologue.toList)
  unpack bytes.length (bytes.drop prologue.length)

theorem first (a : Step) (tail : Data) :
    tag (block a ++ tail) = some a ∧ block a ++ tail ≠ epilogue.toList := by
  have long : 40 ≤ (block a).length := by cases a <;> decide +kernel
  constructor
  · unfold tag
    rw [List.take_append_of_le_length long]
    cases a <;> decide +kernel
  · intro eq
    have len := congrArg List.length eq
    rw [List.length_append] at len
    have short : epilogue.toList.length < 40 := by decide +kernel
    omega

theorem enough (xs : List Step) : xs.length ≤ (pack xs).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have h : 0 < (block a).length := by cases a <;> decide +kernel
    rw [pack,List.length_append,List.length_cons]
    omega

theorem unpacked (xs : List Step) (fuel : Nat) (ok : xs.length ≤ fuel) :
    unpack fuel (pack xs) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [unpack,pack]
  | cons a rest ih =>
    cases fuel with
    | zero => simp at ok
    | succ n =>
      obtain ⟨head,ne⟩ := first a (pack rest)
      simp only [List.length_cons, Nat.succ_le_succ_iff] at ok
      simp [pack, unpack, ne, head, ih n ok]
      rfl

theorem roundtrip (xs : List Step) :
    decode (printBody (xs.flatMap emit)) = some xs := by
  have bound : xs.length ≤ (prologue.toList ++ pack xs).length := by
    rw [List.length_append]
    have := enough xs
    omega
  unfold decode
  rw [serialization]
  simp only [← String.length_toList (s := prologue), List.take_left, List.drop_left]
  rw [unpacked xs _ bound]
  simp [guard]

theorem installed : decode production = some schedule := by
  rw [shipped.1]
  exact roundtrip schedule


theorem exact_blocks {n : Nat} {bytes : Data} {xs : List Step}
    (ok : unpack n bytes = some xs) : pack xs = bytes := by
  induction n generalizing bytes xs with
  | zero =>
    simp only [unpack] at ok
    split at ok
    · rename_i eq
      cases ok
      exact (beq_iff_eq.mp eq).symm
    · contradiction
  | succ n ih =>
    rw [unpack] at ok
    split at ok
    · rename_i eq
      cases ok
      exact (beq_iff_eq.mp eq).symm
    · cases h : tag bytes with
      | none => simp [h] at ok
      | some s =>
        by_cases v : bytes.take (block s).length = block s
        · cases u : unpack n (bytes.drop (block s).length) with
          | none => simp [h, v, u, guard] at ok
          | some rest =>
            simp [h, v, u, guard] at ok
            subst xs
            rw [pack,ih u]
            exact (congrArg (· ++ bytes.drop (block s).length) v.symm).trans (List.take_append_drop ..)
        · simp [h, v, guard] at ok; change none = some xs at ok; cases ok

theorem exact_source (s : String) (xs : List Step) (ok : decode s = some xs) :
    printBody (xs.flatMap emit) = s := by
  unfold decode at ok
  by_cases h : s.toList.take prologue.length = prologue.toList
  · simp [h, guard] at ok
    apply String.toList_inj.mp
    rw [serialization, exact_blocks ok, ← h, List.take_append_drop]
  · simp [h,guard] at ok; change none = some xs at ok; cases ok
end ThorIndexDecode
