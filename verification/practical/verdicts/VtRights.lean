import VtSearch

namespace Practical.Verdicts.Rights
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

-- Four independent structural methods. A hint chooses which evidence to
-- check. It never decides the outcome. Every method consumes the same
-- concrete window and current heap as the source instruction.
inductive Method where
  | statement | clone | partition | relative
  deriving DecidableEq

structure Parameters where
  actual : List Window
  index : Nat
  takes : Bool

structure Notes where
  -- Region roots with the generation and authority of each live copy.
  copies : List Window := []
  -- Exclusive piece and all sibling pieces for the active worker.
  piece : Option (Window × List Window) := none
  -- Bind a parameter-relative right at the current invocation.
  call : Option Parameters := none

def within (v root : Window) : Bool :=
  decide (origin v.base = origin root.base ∧ root.base.offset ≤ v.base.offset ∧
    v.base.offset + v.size ≤ root.base.offset + root.size ∧ (v.mutable → root.mutable))

def apart (a b : Window) : Bool :=
  decide (origin a.base ≠ origin b.base ∨ a.base.offset + a.size ≤ b.base.offset ∨
    b.base.offset + b.size ≤ a.base.offset)

def current (h : Heap) (r : Window) :=
  (h.shared.objects.lookup (origin r.base)).any (fun v =>
    decide (r.base.offset + r.size ≤ v.bits.length)) &&
  r.owner.all (fun t => h.shared.owners.lookup (origin r.base) == some t)

def authorizes (h : Heap) (v : Window) (consume : Bool) (root : Window) :=
  within v root && current h root &&
  (if consume then decide (v = root) else v.owner.all (fun t => root.owner == some t))

def policy (k : Method) (n : Notes) (h : Heap) (w : Window) (consume : Bool) :=
  let allow := authorizes h w consume
  match k with
  | .statement => allow w
  | .clone => n.copies.any fun r => r.owner.isSome && allow r
  | .partition => n.piece.any fun (pair : Window × List Window) =>
      !consume && w.owner.isNone && pair.1.owner.isNone && pair.2.all (apart pair.1) && allow pair.1
  | .relative => n.call.any fun (frame : Parameters) =>
      (!consume || frame.takes) && frame.actual[frame.index]?.any allow

def check (k : Method) (n : Notes) (h : Heap) : Access → Bool
  | .read w i count => policy k n h w false && decide (i+count ≤ w.size)
  | .write w i count => policy k n h w false && decide (i+count ≤ w.size) && w.mutable
  | .release w | .transfer w | .relocate w => policy k n h w true && endable h w
  | .indirect loc => loc.isSome
  | .unsupported => false

theorem existsAny {α : Type} {x : Option α} {f : α → Bool} :
    x.any f ↔ ∃ a, x = some a ∧ f a := by
  cases x <;> simp

variable {k : Method} {n : Notes} {h : Heap} {w root : Window} {b : Bool}

theorem rootOf (ok : policy k n h w b) : ∃ r, authorizes h w b r := by
  cases k with
  | statement => exact ⟨w,ok⟩
  | clone =>
    obtain ⟨r,_,yes⟩ := List.any_eq_true.mp ok
    exact ⟨_,(Bool.and_eq_true_iff.mp yes).2⟩
  | partition =>
    simp only [policy,existsAny,Bool.and_eq_true] at ok
    obtain ⟨a,_,_,yes⟩ := ok
    exact ⟨_,yes⟩
  | relative =>
    simp only [policy,existsAny,Bool.and_eq_true] at ok
    obtain ⟨a,_,_,r,_,yes⟩ := ok
    exact ⟨_,yes⟩

theorem view (yes : authorizes h w b root) : w.present h.shared := by
  simp only [authorizes,within,current,Bool.and_eq_true,decide_eq_true_eq,
    existsAny] at yes
  obtain ⟨⟨⟨same,_,fits,_⟩,⟨v,mem,extent⟩,_⟩,_⟩ := yes
  exact ⟨_,same.symm ▸ mem,Nat.le_trans fits extent⟩

theorem readableAt {i count} (ok : policy k n h w b) (fits : i+count ≤ w.size) :
    ∃ result, readable h w i count = some result := by
  obtain ⟨_,r⟩ := rootOf ok
  obtain ⟨v,seen,live⟩ := view r
  exact ⟨(v,w.base.offset+i),by simp [readable,seen,guard,live,fits]⟩

theorem permittedAt {a} (ok : check k n h a) : legal h a := by
  cases a with
  | read =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact readableAt ok.1 ok.2
  | write =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.2,readableAt ok.1.1 ok.1.2⟩
  | release | transfer | relocate =>
    exact endableIff.mp (Bool.and_eq_true_iff.mp ok).2
  | indirect => exact ok
  | unsupported => contradiction

theorem exclusive (ok : policy .partition n h w b) :
    b = false ∧ ∃ r others, n.piece = some (r,others) ∧ within w r ∧
      ∀ x ∈ others, apart r x := by
  simp only [policy,existsAny,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true] at ok
  obtain ⟨⟨r,others⟩,yes,⟨⟨⟨off,_⟩,_⟩,rest⟩,proof⟩ := ok
  exact ⟨off,r,others,yes,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp proof).1).1,rest⟩

theorem bound (ok : policy .relative n h w true) :
    ∃ p, n.call = some p ∧ p.takes ∧ p.actual[p.index]? = some w := by
  simp only [policy,existsAny,Bool.and_eq_true,Bool.not_true,
    Bool.false_or,authorizes,ite_true,decide_eq_true_eq] at ok
  obtain ⟨p,found,take,r,hit,_,eq⟩ := ok
  exact ⟨p,found,take,eq.symm ▸ hit⟩

end Practical.Verdicts.Rights
