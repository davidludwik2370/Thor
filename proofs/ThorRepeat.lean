import VetCompose

/- In a memory-stable loop only checked scalar accesses repeat. No binding,
   generation, release or cleanup stack changes between two visits. The same
   invariant covers a decreasing tail call passing the identical borrow. -/
namespace ThorRepeat
open VetFn VetAccess VetStorage

abbrev Step := List (Place × Bool)

def visit : Step → Actions
  | [] => .done
  | (p,w)::xs => .use p w (visit xs)

def iterate (xs : Step) : Nat → Actions
  | 0 => .done
  | n+1 => .block (visit xs) (iterate xs n)

theorem exact_step (xs : Step) (c : Caller) (q : Post) (h : Extent) (n : Nat) :
    (visit xs).Pre c q h n ↔
    (∀ p w, (p,w) ∈ xs → CanAccess c h p w) ∧ q h n := by
  induction xs with
  | nil => simp [visit, Actions.Pre]
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    simp only [visit, Actions.Pre, ih, List.mem_cons]
    constructor
    · rintro ⟨hp,all,post⟩
      refine ⟨?_,post⟩
      rintro a b (eq|mem)
      · cases eq; exact hp
      · exact all a b mem
    · exact fun ⟨all,post⟩ => ⟨all p w (.inl rfl),fun a b mem => all a b (.inr mem),post⟩

theorem arbitrary_trips {xs : Step} {c : Caller} {q : Post} {h : Extent} {n : Nat}
    (checked : (visit xs).Pre c q h n) (trips : Nat) :
    (iterate xs trips).Pre c q h n := by
  obtain ⟨safe,after⟩ := (exact_step ..).mp checked
  induction trips with
  | zero => exact after
  | succ _ ih => exact (exact_step ..).mpr ⟨safe,ih⟩

-- Passing the unchanged input and one fewer unit of fuel in tail position
-- is safe at all depths. The base continuation can itself produce an owner.
theorem countdown {p : Place} {c : Caller} {q : Post} {h : Extent} {n : Nat}
    (checked : (visit [(p,false)]).Pre c q h n) (depth : Nat) :
    (iterate [(p,false)] depth).Pre c q h n :=
  arbitrary_trips checked depth


-- An expanded execution chooses its own count independently at each
-- stable block. Calls, cleanup registration and owner-changing steps cannot
-- be multiplied. In particular a release remains in its original scope.
inductive Expands : Actions → Actions → Prop where
  | done : Expands .done .done
  | use : Expands a b → Expands (.use p w a) (.use p w b)
  | alloc : Expands a b → Expands (.alloc a) (.alloc b)
  | free : Expands a b → Expands (.free p a) (.free p b)
  | later : Expands a b → Expands (.later p a) (.later p b)
  | call : Expands a b → Expands (.call l a) (.call l b)
  | block : Expands a b → Expands x y → Expands (.block a x) (.block b y)
  | trips (visitCount : Nat) (xs : Step) : Expands (visit xs) (iterate xs visitCount)

theorem expand_frame {a b : Actions} (h : Expands a b) (c : Caller)
    {q r : Post} (strength : ∀ s n, q s n → r s n)
    {s n} (safe : a.Pre c q s n) : b.Pre c r s n := by
  induction h generalizing q r s n with
  | done => exact strength s n safe
  | use _ ih => exact ⟨safe.1,ih strength safe.2⟩
  | alloc _ ih => exact ⟨safe.1,fun size pos => ih strength (safe.2 size pos)⟩
  | free _ ih =>
    intro v seen
    obtain ⟨localOwner,whole,after⟩ := safe v seen
    exact ⟨localOwner,whole,ih strength after⟩
  | later _ ih =>
    refine ih (fun t j ok v seen => ?_) safe
    obtain ⟨localOwner,whole,after⟩ := ok v seen
    exact ⟨localOwner,whole,strength _ _ after⟩
  | call _ ih =>
    simp only [Actions.Pre,callPre] at safe ⊢
    refine ⟨safe.1,?_⟩
    have step := safe.2
    split at step <;> rename_i cond
    · rw [ite_eq_left cond]
      exact ⟨step.1,fun size pos => ih strength (step.2 size pos)⟩
    · rw [ite_eq_right cond]
      exact ih strength step
  | block _ _ first second => exact first (fun _ _ ok => second strength ok) safe
  | trips visits xs =>
    apply arbitrary_trips
    obtain ⟨access,post⟩ := (exact_step ..).mp safe
    exact (exact_step ..).mpr ⟨access,strength _ _ post⟩

inductive Unroll : Routes → Routes → Prop where
  | path : Expands a b → Unroll (.path a r) (.path b r)
  | branch : Unroll a b → Unroll x y → Unroll (.branch a x) (.branch b y)

theorem all_depths {graph : List Entry} (verified : Verified graph)
    (e : Entry) (member : e ∈ graph) (actual : Routes) (steps : Unroll e.body actual)
    (c : Caller) : actual.Pre c := by
  have ok : e.body.Pre c := (member_safe verified member).1.2 c
  suffices ∀ before after, Unroll before after → before.Pre c → after.Pre c from
    this e.body actual steps ok
  intro before after expanded pre
  induction expanded with
  | path h => exact expand_frame h c (fun _ _ => id) pre
  | branch _ _ left right => exact ⟨left pre.1,right pre.2⟩
end ThorRepeat
