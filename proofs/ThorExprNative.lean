import ThorExprPlan
import ThorExprCapture
namespace ThorExprNative
open ThorExprScope ThorExprPlan ThorExprCapture ThorInput

theorem installed : (include_str "../rust/src/capture_plan.rs") = rust := by
  decide +kernel

/- Interpret set insertion by its abstract return value and membership
   after the call. The payload can be any node type. Unlike layout this
   is an accumulator machine, and it never enumerates the set. -/
abbrev SetState := Nat → Bool
def insert (s : SetState) (i : Nat) : SetState := fun j => j == i || s j

def loop {α : Type} (s : SetState) (out : List (Nat × α)) :
    List (Nat × α) → List (Nat × α)
  | [] => out
  | (symbol,node)::tail =>
    let emit := keep policy (!s symbol)
    loop (insert s symbol) (if emit then out ++ [(symbol,node)] else out) tail

theorem simulation {α : Type} (xs : List (Nat × α)) (out : List (Nat × α))
    (seen : List Nat) (s : SetState) (h : ∀ i, s i = true ↔ i ∈ seen) :
    loop s out xs = out ++ collect seen xs := by
  induction xs generalizing s out seen with
  | nil => simp [loop,collect]
  | cons p xs ih =>
    rcases p with ⟨i,n⟩
    by_cases e : i ∈ seen
    · have yes := (h i).mpr e
      have inv : ∀ j, insert s i j = true ↔ j ∈ seen := by
        intro j
        by_cases eq : j = i <;> simp [insert,eq,h,e]
      rw [loop,collect]
      simp only [keep,policy,yes,Bool.not_true,Bool.false_eq_true,ite_false,e,ite_true,ih _ seen _ inv]
    · have no : s i = false := Bool.eq_false_iff.mpr (fun a => e ((h i).mp a))
      have inv : ∀ j, insert s i j = true ↔ j ∈ i::seen := by
        intro j; simp [insert,h]
      rw [loop,collect]
      simp only [keep,policy,no,Bool.not_false,ite_true,e,ite_false,ih _ (i::seen) _ inv,
        List.append_assoc,List.singleton_append]

def native {α : Type} (xs : List (Nat × α)) := loop (fun _ => false) [] xs

theorem traversal {α : Type} (xs : List (Nat × α)) : native xs = collect [] xs := by
  exact simulation xs [] [] _ (by simp)

theorem origin {α : Type} (xs : List (Nat × α)) (i : Nat) (seen : List Nat)
    (fresh : i ∉ seen) :
    (collect seen xs).find? (fun x => x.1 == i) = xs.find? (fun x => x.1 == i) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons p xs ih =>
    rw [collect]
    split
    · rename_i dup
      have h : p.1 ≠ i := by intro eq; rw [eq] at dup; contradiction
      simp [h,ih seen fresh]
    · by_cases h : p.1 = i
      · simp [h]
      · have ne : i ∉ p.1::seen := by simp [Ne.symm h,fresh]
        simp [h,ih _ ne]

theorem firstNode {α : Type} (xs : List (Nat × α)) (i : Nat) :
    (native xs).find? (fun x => x.1 == i) = xs.find? (fun x => x.1 == i) := by
  rw [traversal,origin xs i [] (by simp)]

theorem layoutOf {α : Type} (xs : List (Nat × α)) :
    (native xs).map Prod.fst = layout (xs.map Prod.fst) := by rw [traversal,captures]

def slots (xs : List Nat) := (native xs.zipIdx).map Prod.fst

theorem loaded (xs : List Nat) : slots xs = layout xs := by
  simp [slots,layoutOf]

def compile (ρ : Frame) : Term → IR
  | .literal ds => .literal ds
  | .localRef i => .slot (ρ i)
  | .neg x => .neg (compile ρ x)
  | .call f x => .call f (compile ρ x)
  | .replace f i j => .replace f (ρ i) (ρ j)
  | .subscript i x =>
    let ids := slots (i :: free x)
    .helper (ids.map ρ) (ids.idxOf i) (compile (fun j => ids.idxOf j) x)

theorem lowered (ρ : Frame) (t : Term) : compile ρ t = close ρ t := by
  induction t generalizing ρ <;> simp_all only [compile,close,loaded]

theorem exact (t : Term) (missing : Nat) :
    decode missing id (compile id t) = ThorEvaluation.lower t := by
  rw [lowered,environment t missing id id (fun _ _ => rfl)]

end ThorExprNative
