import Std

/- A projection of the checked fn join. Owners are stable identities (including
   their allocation generation). A fact describes ONE selected header. Other
   headers referring to the same storage do not inherit its read evidence. -/
namespace Practical.Own
set_option autoImplicit false

inductive Life where
  | absent | live | dead
  deriving DecidableEq, Repr

abbrev Owner := Nat

structure Path where
  life : Owner → Life
  chosen : Option Owner
  view : Bool

structure Facts where
  life : Owner → Life → Bool
  refs : Owner → Bool
  conditional : Owner → Bool
  view : Bool
  unknown : Bool
  version : Owner → Nat
  ticket : Owner → Option Nat

def limit : Nat := 4294967295

def Facts.stamped (f : Facts) (o : Owner) : Bool :=
  f.ticket o == some (f.version o)

def Facts.permits (f : Facts) (o : Owner) : Bool :=
  !f.refs o || (f.life o .live && !f.life o .dead) || f.stamped o

-- In a selected concrete path, a reference can be dead but cannot be
-- absent. If it is live but not selected the merged header cannot claim it.
structure Covers (f : Facts) (p : Path) : Prop where
  life : ∀ o, f.life o (p.life o)
  refs : ∀ o, p.chosen = some o → f.refs o
  present : ∀ o, p.chosen = some o → p.life o ≠ .absent
  view : p.view → f.view
  conditional : ∀ o, f.refs o → p.life o = .live → p.chosen ≠ some o → f.conditional o
  certified : ∀ o, f.stamped o → p.chosen = some o → p.life o = .live

theorem permits_live {f : Facts} {p : Path} {o : Owner} (cover : Covers f p)
    (choice : p.chosen = some o) (ok : f.permits o) : p.life o = .live := by
  have ref := cover.refs o choice
  simp [Facts.permits, ref] at ok
  rcases ok with ⟨_,hd⟩ | cert
  · cases h : p.life o with
    | absent => exact absurd h (cover.present o choice)
    | live => rfl
    | dead => have seen := cover.life o; simp [h, hd] at seen
  · exact cover.certified o cert choice

-- 'issue' allows dropping a certificate for precision/fast-path reasons.
-- The pair of positive predicates may never be weakened when issuing one.
def widen (issue : Owner → Bool) (a b : Facts) : Facts where
  life o l := a.life o l || b.life o l
  refs o := a.refs o || b.refs o
  conditional o := a.conditional o || b.conditional o ||
    (a.refs o && !b.refs o && b.life o .live) ||
    (b.refs o && !a.refs o && a.life o .live)
  view := a.view || b.view
  unknown := a.unknown || b.unknown
  version o := max (a.version o) (b.version o)
  ticket o :=
    let v := max (a.version o) (b.version o)
    if issue o && !a.unknown && !b.unknown && (a.refs o || b.refs o) &&
       (a.life o .dead || b.life o .dead) && a.permits o && b.permits o && v < limit
    then some v else none

theorem issued {issue a b o} (ok : (widen issue a b).stamped o) :
    a.permits o ∧ b.permits o ∧ (widen issue a b).version o < limit := by
  simp only [Facts.stamped, widen, beq_iff_eq] at ok
  split at ok
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact ⟨test.1.1.2,test.1.2,test.2⟩
  · contradiction

theorem widen_covers {a b : Facts} {p : Path} (issue : Owner → Bool)
    (h : Covers a p ∨ Covers b p) : Covers (widen issue a b) p := by
  constructor
  · intro o
    exact Bool.or_eq_true_iff.mpr (h.imp (·.life o) (·.life o))
  · intro o e
    exact Bool.or_eq_true_iff.mpr (h.imp (·.refs o e) (·.refs o e))
  · intro o e; exact h.elim (·.present o e) (·.present o e)
  · intro e; exact Bool.or_eq_true_iff.mpr (h.imp (·.view e) (·.view e))
  · intro o ref live miss
    change (a.refs o || b.refs o) = true at ref
    rcases h with h | h
    · cases l : a.refs o with
      | true => simp [widen, h.conditional o l live miss]
      | false =>
        have seen := h.life o
        simp [l] at ref
        simp [live] at seen
        simp [widen, l, ref, seen]
    · cases r : b.refs o with
      | true => simp [widen, h.conditional o r live miss]
      | false =>
        have seen := h.life o
        simp [r] at ref
        simp [live] at seen
        simp [widen, r, ref, seen]
  · intro o t chosen
    exact h.elim (fun ha => permits_live ha chosen (issued t).1)
      (fun hb => permits_live hb chosen (issued t).2.1)

-- Ending or moving an owner requires its whole header on the actual
-- live path. A selected read ticket is deliberately irrelevant here.
def Facts.whole (f : Facts) (o : Owner) : Bool :=
  f.refs o && !f.view && !f.unknown && !f.conditional o && !f.life o .dead

theorem transfer {f : Facts} {p : Path} {o : Owner}
    (cover : Covers f p) (ok : f.whole o) (live : p.life o = .live) :
    p.chosen = some o ∧ p.view = false := by
  simp [Facts.whole] at ok
  constructor
  · apply Classical.byContradiction
    intro h
    have bad := cover.conditional o ok.1.1.1.1 live h
    simp [ok.1.2] at bad
  · cases e : p.view
    · rfl
    · have bad := cover.view e
      simp [ok.1.1.1.2] at bad

theorem whole_live {f : Facts} {p : Path} {o : Owner}
    (cover : Covers f p) (ok : f.whole o) (chosen : p.chosen = some o) :
    p.life o = .live := by
  have seen := cover.life o
  have present := cover.present o chosen
  simp [Facts.whole] at ok
  cases h : p.life o <;> simp_all

def bump (v : Nat) := min (v + 1) limit

theorem cannot_replay {a b issue o} (was : (widen issue a b).stamped o)
    {later : Nat} (released : bump ((widen issue a b).version o) ≤ later) :
    (widen issue a b).ticket o ≠ some later := by
  have bound := (issued was).2.2
  rw [show (widen issue a b).ticket o = _ from beq_iff_eq.mp was]
  unfold bump at released
  simp only [ne_eq, Option.some.injEq]
  omega

end Practical.Own
