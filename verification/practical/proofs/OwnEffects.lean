import OwnIteration

namespace Practical.Own
set_option autoImplicit false

def snapshot (p : Path) : Facts where
  life o l := p.life o == l
  refs o := p.chosen == some o
  conditional _ := false
  view := p.view
  unknown := false
  version _ := 0
  ticket _ := none

theorem exact_path {p : Path} (formed : ∀ o, p.chosen = some o → p.life o ≠ .absent) :
    Covers (snapshot p) p := by
  constructor
  · simp [snapshot]
  · simp [snapshot]
  · exact formed
  · exact id
  · intro o ref _ miss; exact False.elim (miss (beq_iff_eq.mp ref))
  · simp [snapshot,Facts.stamped]

def Path.project (p : Path) : Path := { p with view := true }
def Facts.project (f : Facts) : Facts := { f with view := true }

theorem borrow {p : Path} {f : Facts} (cover : Covers f p) (o : Owner) :
    Covers f.project p.project ∧ f.project.permits o = f.permits o ∧
    f.project.whole o = false := by
  exact ⟨⟨cover.life,cover.refs,cover.present,fun _ => rfl,cover.conditional,cover.certified⟩,
    rfl,by simp [Facts.whole,Facts.project]⟩

-- Actions refer to a resolved owner, not the location that once held it.
def Path.kill (target : Owner) (p : Path) : Path :=
  {p with life := fun o => if o = target then .dead else p.life o}

def Facts.kill (target : Owner) (f : Facts) : Facts :=
  {f with
    life := fun o => if o = target then fun l => l == .dead else f.life o
    version := fun o => if o = target then bump (f.version o) else f.version o}

def Bounded (f : Facts) := ∀ o v, f.ticket o = some v → v < limit

theorem ticket_bound (a b issue) : Bounded (widen issue a b) := by
  intro o v eq
  simp only [widen] at eq
  split at eq
  · rename_i test
    cases eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    exact test.2
  · contradiction

-- A past token with an arbitrary smaller number cannot become current by
-- wrapping the counter. This stronger invariant excludes future-dated tokens.
def InOrder (f : Facts) :=
  Bounded f ∧ ∀ o v, f.ticket o = some v → v ≤ f.version o

theorem ordered_widen (a b issue) : InOrder (widen issue a b) := by
  refine ⟨ticket_bound a b issue,?_⟩
  intro o v eq
  simp only [widen] at eq ⊢
  split at eq
  · cases eq; exact Nat.le_refl _
  · contradiction

theorem released {f : Facts} (ordered : InOrder f) (o : Owner) :
    InOrder (f.kill o) ∧ (f.kill o).stamped o = false := by
  constructor
  · refine ⟨ordered.1,?_⟩
    intro t v eq
    have le := ordered.2 t v eq
    have lt := ordered.1 t v eq
    simp only [Facts.kill,bump]
    split <;> omega
  · simp only [Facts.stamped, beq_eq_false_iff_ne, Facts.kill, ↓reduceIte]
    intro eq
    have lt := ordered.1 _ _ eq
    have le := ordered.2 _ _ eq
    unfold bump at lt le
    omega

def Tracks (p : Path) (f : Facts) := Covers f p ∧ InOrder f

theorem cleanup_step (target : Nat) (p f) (h : Tracks p f) :
    Tracks (p.kill target) (f.kill target) := by
  obtain ⟨cover,ordered⟩ := h
  obtain ⟨fresh,invalid⟩ := released ordered target
  refine ⟨⟨?_,cover.refs,?_,cover.view,?_,?_⟩,fresh⟩
  · intro o
    by_cases eq : o = target
    · simp [Path.kill, Facts.kill, eq]
    · simpa [Path.kill, Facts.kill, eq] using cover.life o
  · intro o sel
    simp only [Path.kill]
    split
    · decide
    · exact cover.present o sel
  · intro o ref live miss
    unfold Path.kill at live
    simp only at live
    split at live
    · contradiction
    · exact cover.conditional o ref live miss
  · intro o cert sel
    by_cases eq : o = target
    · subst o; simp [invalid] at cert
    · have old : f.stamped o := by simpa [Facts.stamped,Facts.kill,eq] using cert
      simpa [Path.kill,eq] using cover.certified o old sel

theorem cleaned {p : Raw Path} {f : Raw Facts} (m : Aligned Tracks p.exit f.exit)
    (stack : p.localStack = f.localStack) :
    Aligned Tracks (unwind Path.kill p) (unwind Facts.kill f) :=
  after_cleanup cleanup_step m stack

theorem final_owner {p : Raw Path} {f : Raw Facts} {o : Owner}
    (m : Aligned Tracks p.exit f.exit) (stack : p.localStack = f.localStack)
    (selected : (unwind Path.kill p).state.chosen = some o)
    (whole : (unwind Facts.kill f).state.whole o) :
    (unwind Path.kill p).state.life o = .live ∧
    (unwind Path.kill p).state.view = false := by
  have cover := (cleaned m stack).related.1
  have live := whole_live cover whole selected
  exact ⟨live,(transfer cover whole live).2⟩

end Practical.Own
