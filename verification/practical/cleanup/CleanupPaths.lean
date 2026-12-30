import CleanupPairs
import P3GeneralSafety
import P3FlowChecks

namespace Practical.Cleanup.Publication
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false

abbrev Path := List Nat
structure Link where
  path : Path
  sent : Pure.Delivery

abbrev Links := List Link

-- Result index and first reference index, then child indices prepended,
-- in exactly the order used by Safety.At.
def lookup (h : Heap) (vs : List Value) : Path → Option Ref
  | [i,j] => do
    let v ← vs[i]?
    return (← v.references[j]?).2
  | j::i::k::rest => do
    let a ← lookup h vs (i::k::rest)
    let v ← h.shared.objects.lookup (origin a)
    return (← v.references[j]?).2
  | _ => none

theorem reaches {h vs p a} (ok : lookup h vs p = some a) : At h vs p a := by
  induction p using lookup.induct generalizing a with
  | case1 i j =>
    rw [lookup] at ok
    obtain ⟨v,hv,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨off,r⟩,hr,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact .root hv hr
  | case2 j i k rest ih =>
    rw [lookup] at ok
    obtain ⟨r,hr,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,edge⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨off,_⟩,hx,eq⟩ := Option.bind_eq_some_iff.mp edge
    cases eq
    exact .child (ih hr) hv hx
  | case3 => rw [lookup] at ok <;> first | contradiction | assumption

def related (ls : Links) (a b : Ref) :=
  ∃ l ∈ ls, l.sent.original.base = a ∧ l.sent.published.base = b

def cell (h : Heap) (r : Ref) := h.shared.objects.lookup (origin r)

def edge (ls : Links) (idx : Nat → Path) (j : Nat) (a b : Nat × Ref) :=
  a.1 == b.1 && ls.any fun l =>
    l.path == idx j && l.sent.original.base == a.2 && l.sent.published.base == b.2

def image (ls : Links) (idx : Nat → Path) (a b : Value) :=
  a.ty == b.ty && a.bits == b.bits && zipCheck (edge ls idx) 0 a.references b.references

def roots (ls : Links) (i : Nat) := image ls (fun j => [i,j])

def node (h k : Heap) (ls : Links) (l : Link) :=
  match cell h l.sent.original.base, cell k l.sent.published.base with
  | some a, some b => image ls (fun j => j::l.path) a b
  | _,_ => false

theorem bodies {h k ls l} (ok : node h k ls l) :
    ∃ a b, cell h l.sent.original.base = some a ∧ cell k l.sent.published.base = some b ∧
      image ls (fun j => j::l.path) a b := by
  unfold node at ok
  split at ok
  · exact ⟨_,_,by assumption,by assumption,ok⟩
  all_goals contradiction

theorem pairwise {α : Type} {f : Nat → α → α → Bool} {rel : α → α → Prop}
    (each : ∀ i a b, f i a b → rel a b) {n xs ys} (ok : zipCheck f n xs ys) :
    Pairs rel xs ys := by
  induction xs generalizing n ys with
  | nil => cases ys <;> first | exact .nil | contradiction
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      have both : f n a b && zipCheck f (n+1) as bs := ok
      exact .cons (each _ _ _ (Bool.and_eq_true_iff.mp both).1) (ih (Bool.and_eq_true_iff.mp both).2)

theorem preserved {ls idx a b} (ok : image ls idx a b) : payload (related ls) a b := by
  simp only [image,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1,ok.1.2,pairwise ?_ ok.2⟩
  intro i x y pass
  simp only [edge,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at pass
  obtain ⟨eq,l,mem,⟨_,same⟩,other⟩ := pass
  exact ⟨eq,l,mem,same,other⟩

-- Either direction uses the same witness. This prevents compiling one
-- result slot into another even when all allocation counts match.
theorem coveredLeft {ls : Links} {h k vs ws}
    (start : zipCheck (roots ls) 0 vs ws) (nested : ∀ l ∈ ls, node h k ls l)
    {p a} (reach : At h vs p a) :
    ∃ l ∈ ls, l.path = p ∧ l.sent.original.base = a := by
  induction reach with
  | @root i v j off r slot field =>
    obtain ⟨z,_,agree⟩ := atLeft start slot
    simp only [roots,image,Bool.and_eq_true,Nat.zero_add] at agree
    obtain ⟨b,_,hit⟩ := atLeft agree.2 field
    simp only [edge,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Nat.zero_add] at hit
    obtain ⟨l,mem,pair,_⟩ := hit.2
    exact ⟨l,mem,pair⟩
  | @child p r v j off a parent value field ih =>
    obtain ⟨l,mem,path,base⟩ := ih
    obtain ⟨x,y,seen,_,agree⟩ := bodies (nested l mem)
    rw [cell,base,value] at seen
    cases seen
    obtain ⟨b,_,hit⟩ := atLeft (Bool.and_eq_true_iff.mp agree).2 field
    simp only [edge,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Nat.zero_add,path] at hit
    obtain ⟨z,inside,pair,_⟩ := hit.2
    exact ⟨z,inside,pair⟩

theorem coveredRight {ls : Links} {h k vs ws}
    (start : zipCheck (roots ls) 0 vs ws) (nested : ∀ l ∈ ls, node h k ls l)
    {p b} (reach : At k ws p b) :
    ∃ l ∈ ls, l.path = p ∧ l.sent.published.base = b := by
  induction reach with
  | @root i v j off r slot field =>
    obtain ⟨z,_,agree⟩ := atRight start slot
    simp only [roots,image,Bool.and_eq_true,Nat.zero_add] at agree
    obtain ⟨a,_,hit⟩ := atRight agree.2 field
    simp only [edge,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Nat.zero_add] at hit
    obtain ⟨l,mem,⟨path,_⟩,same⟩ := hit.2
    exact ⟨l,mem,path,same⟩
  | @child p r v j off b parent value field ih =>
    obtain ⟨l,mem,path,base⟩ := ih
    obtain ⟨x,y,_,seen,agree⟩ := bodies (nested l mem)
    rw [cell,base,value] at seen
    cases seen
    obtain ⟨a,_,hit⟩ := atRight (Bool.and_eq_true_iff.mp agree).2 field
    simp only [edge,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Nat.zero_add,path] at hit
    obtain ⟨z,inside,⟨matched,_⟩,same⟩ := hit.2
    exact ⟨z,inside,matched,same⟩

end Practical.Cleanup.Publication
