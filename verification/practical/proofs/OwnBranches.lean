import OwnJoin

namespace Practical.Own
set_option autoImplicit false

-- Site identifiers stand for (file,node) pairs. Only Return distinguishes
-- its return location and the stack of registrations yet to be run.
inductive Control where
  | next | continueAt (target : Nat) | breakAt (target : Nat)
  | ret | fallthrough | stop
  deriving DecidableEq, Repr

structure Exit (α : Type) where
  control : Control
  site : Nat
  pending : List Nat
  state : α

abbrev Key := Control × Option (Nat × List Nat)
def Exit.key {α : Type} (e : Exit α) : Key :=
  (e.control, if e.control == .ret then some (e.site, e.pending) else none)

theorem return_key {α β} {x : Exit α} {y : Exit β} (r : x.control = .ret) :
    x.key = y.key ↔ y.control = .ret ∧ x.site = y.site ∧ x.pending = y.pending := by
  cases h : y.control <;> simp [Exit.key, r, h]

inductive Slots (α : Type) where
  | empty
  | one (a : α)
  | two (a b : α)

variable {α β : Type}

def Slots.holds (test : α → Prop) : Slots α → Prop
  | .empty => False
  | .one a => test a
  | .two a b => test a ∨ test b

def Slots.add (join : α → α → α) (split : α → α → Bool)
    (s : Slots α) (x : α) : Slots α :=
  match s with
  | .empty => .one x
  | .one a => if split a x then .two a x else .one (join a x)
  | .two a b => if split a x then .two a (join b x) else .two (join a x) b

-- No promise about how precise the separation heuristic is. Both choices
-- must preserve every witness, even on an already occupied second slot.
theorem add_keeps {join : α → α → α} {test : α → Prop}
    (preserve : ∀ a b, test a ∨ test b → test (join a b))
    (split : α → α → Bool) (s : Slots α) (x : α)
    (member : s.holds test ∨ test x) : (s.add join split x).holds test := by
  cases s with
  | empty => exact member.resolve_left id
  | one a =>
    by_cases h : split a x
    · simpa [Slots.add, h, Slots.holds] using member
    · simpa [Slots.add, h, Slots.holds] using preserve a x member
  | two a b =>
    change (test a ∨ test b) ∨ test x at member
    by_cases h : split a x
    · simp only [Slots.add, h, ↓reduceIte, Slots.holds]
      exact (or_assoc.mp member).imp_right (preserve b x)
    · simp only [Slots.add, h, Slots.holds]
      rcases member with (l | r) | new
      · exact Or.inl (preserve a x (.inl l))
      · exact Or.inr r
      · exact Or.inl (preserve a x (.inr new))

abbrev Groups (α : Type) := Key → Slots α

def enter (join : α → α → α) (split : Key → α → α → Bool)
    (groups : Groups α) (e : Exit α) : Groups α := fun k =>
  if k = e.key then (groups k).add join (split k) e.state else groups k

theorem grouped {join : α → α → α} {test : α → Prop}
    (preserve : ∀ a b, test a ∨ test b → test (join a b))
    (split : Key → α → α → Bool) (es : List (Exit α)) (k : Key) (groups : Groups α)
    (prior : (groups k).holds test ∨ ∃ e ∈ es, e.key = k ∧ test e.state) :
    (es.foldl (enter join split) groups k).holds test := by
  induction es generalizing groups with
  | nil => simpa using prior
  | cons e tail ih =>
    apply ih
    by_cases same : k = e.key
    · simp only [enter, same, ↓reduceIte]
      rcases prior with old | ⟨x,hx,matchKey,ok⟩
      · exact .inl (add_keeps preserve _ _ _ (.inl (same ▸ old)))
      · rcases List.mem_cons.mp hx with rfl | rest
        · exact .inl (add_keeps preserve _ _ _ (.inr ok))
        · exact .inr ⟨_,rest,matchKey.trans same,ok⟩
    · simp only [enter, same, ↓reduceIte]
      rcases prior with old | ⟨x,hx,matchKey,ok⟩
      · exact .inl old
      · rcases List.mem_cons.mp hx with rfl | rest
        · exact absurd matchKey.symm same
        · exact .inr ⟨_,rest,matchKey,ok⟩

def collect (issue : Owner → Bool) (split : Key → Facts → Facts → Bool)
    (es : List (Exit Facts)) : Groups Facts :=
  es.foldl (enter (widen issue) split) (fun _ => .empty)

theorem all_paths {es : List (Exit Facts)} {e : Exit Facts} {p : Path}
    (mem : e ∈ es) (cover : Covers e.state p) (issue split) :
    (collect issue split es e.key).holds (fun f => Covers f p) :=
  grouped (fun _ _ => widen_covers issue) split es _ _ (.inr ⟨e,mem,rfl,cover⟩)

-- A real checker needs each remaining alternative to pass. Checking only
-- the first one cannot establish this premise.
def Slots.all (test : α → Prop) : Slots α → Prop
  | .empty => True
  | .one a => test a
  | .two a b => test a ∧ test b

theorem Slots.use {t u : α → Prop} {s : Slots α} (w : s.holds t)
    (verified : s.all u) : ∃ a, t a ∧ u a := by
  cases s with
  | empty => exact False.elim w
  | one a => exact ⟨a,w,verified⟩
  | two a b => exact Or.elim w (fun h => ⟨a,h,verified.1⟩) (fun h => ⟨b,h,verified.2⟩)

theorem group_read {es : List (Exit Facts)} {e : Exit Facts} {p : Path}
    {issue split o} (mem : e ∈ es) (cover : Covers e.state p) (chosen : p.chosen = some o)
    (ok : (collect issue split es e.key).all (fun f => f.permits o)) :
    p.life o = .live := by
  obtain ⟨_,c,yes⟩ := Slots.use (all_paths mem cover issue split) ok
  exact permits_live c chosen yes

end Practical.Own
