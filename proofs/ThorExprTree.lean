import ThorExprComposition
import ThorTree

/- A complete ThorTree expression can move into one helper. Include
   implicit propagation slots even when no leaf refers to them. Effects in
   unchosen arms must not run during capture. This is a location model. -/
namespace ThorExprTree
open ThorInput ThorTree ThorExprScope ThorExprCapture

def slots : Failure → List Nat
  | .propagate ns status => ns ++ status.toList
  | _ => []

def support : Tree → List Nat
  | .leaf t => free t
  | .literal .. | .skip | .trap | .round .. => []
  | .pair l r | .op _ l r | .switch l r => support l ++ support r
  | .cond g l r | .arm _ g l r => support g ++ support l ++ support r
  | .attempt _ _ m x y => support x ++ slots m ++ support y

def failure (ρ : Frame) : Failure → Failure
  | .propagate ns status => .propagate (ns.map ρ) (status.map ρ)
  | m => m

def operand (ρ : Frame) : Term → Term
  | .localRef i => .localRef (ρ i)
  | .literal ds => .literal ds
  | .neg t => .neg (operand ρ t)
  | .call f t => .call f (operand ρ t)
  | .subscript i t => .subscript (ρ i) (operand ρ t)
  | .replace f i j => .replace f (ρ i) (ρ j)

def relocate (ρ : Frame) : Tree → Tree
  | .leaf t => .leaf (operand ρ t)
  | .pair l r => .pair (relocate ρ l) (relocate ρ r)
  | .op op l r => .op op (relocate ρ l) (relocate ρ r)
  | .switch l r => .switch (relocate ρ l) (relocate ρ r)
  | .arm cmp g l r => .arm cmp (relocate ρ g) (relocate ρ l) (relocate ρ r)
  | .cond g l r => .cond (relocate ρ g) (relocate ρ l) (relocate ρ r)
  | .attempt mask n m x y => .attempt mask n (failure ρ m) (relocate ρ x) (relocate ρ y)
  | x => x

def Covers (ρ σ : Frame) (xs : List Nat) := ∀ i ∈ xs, σ (ρ i) = i

theorem append (ρ σ : Frame) (xs ys : List Nat) :
    Covers ρ σ (xs ++ ys) ↔ Covers ρ σ xs ∧ Covers ρ σ ys := by
  simp [Covers,List.mem_append,or_imp,forall_and]

theorem variables {ρ σ : Frame} (t : Term) (h : Covers ρ σ (free t)) :
    operand σ (operand ρ t) = t := by
  induction t with
  | literal => rfl
  | neg _ ih | call _ _ ih => simp only [operand,ih h]
  | localRef i => simp only [operand,h i (by simp [free])]
  | subscript i t ih =>
    simp only [operand,h i (by simp [free]),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
  | replace f i j => simp only [operand,h i (by simp [free]),h j (by simp [free])]

theorem propagation {ρ σ : Frame} (m : Failure) (h : Covers ρ σ (slots m)) :
    failure σ (failure ρ m) = m := by
  cases m with
  | propagate ns status =>
    rw [slots,append] at h
    have a : (ns.map ρ).map σ = ns := by
      rw [List.map_map]
      have eq : ns.map (σ ∘ ρ) = ns.map id := List.map_congr_left h.1
      simpa using eq
    cases status with
    | none => simp [failure,a]
    | some i => simp [failure,a,h.2 i (by simp)]
  | _ => rfl

theorem inverse {ρ σ : Frame} (t : Tree) (h : Covers ρ σ (support t)) :
    relocate σ (relocate ρ t) = t := by
  induction t with
  | leaf x => simp only [relocate,variables x h]
  | pair _ _ l r | op _ _ _ l r | switch _ _ l r =>
    simp only [support,append] at h
    simp only [relocate,l h.1,r h.2]
  | cond _ _ _ g l r | arm _ _ _ _ g l r =>
    simp only [support,append] at h
    simp only [relocate,g h.1.1,l h.1.2,r h.2]
  | attempt _ _ m _ _ a b =>
    simp only [support,append] at h
    simp only [relocate,a h.1.1,propagation m h.1.2,b h.2]
  | _ => rfl

def liftBody (missing : Nat) (t : Tree) :=
  let args := ThorExprNative.slots (support t)
  relocate (frame missing id args) (relocate (fun i => args.idxOf i) t)

theorem restored (missing : Nat) (t : Tree) : liftBody missing t = t := by
  unfold liftBody
  apply inverse
  intro i hi
  rw [ThorExprNative.loaded]
  have found := actual ((member i _).mpr hi) id
  simp only [List.map_id_fun,id_eq] at found
  rw [frame,found]
  rfl

theorem continuation {R : Type} (c : Context) (tag : Int) (t : Tree) (missing : Nat) :
    compile (R := R) c tag (liftBody missing t) = save (eval c tag t) := by
  rw [restored,nesting]

def stores (c : Context) (dst : List Term) (rhs : Tree) : ThorSemantics.Cmd :=
  ThorEvaluation.registers (ThorEvaluation.pointer c.mode c.calls) (dst.map compiled)
    fun ps => compile c 0 (liftBody 0 rhs) fun
    | none => ThorSemantics.done ()
    | some vs => ThorEvaluation.writeList ps vs

theorem assignment (c : Context) (dst : List Term) (rhs : Tree) :
    stores c dst rhs = assignSource c dst rhs := by
  rw [stores,restored,show compiled = ThorEvaluation.lower from funext exactCode]
  exact capture c dst rhs

end ThorExprTree
