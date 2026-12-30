namespace Practical.Calls.Targets
set_option autoImplicit false

-- Keys include the captured substitution. Slots are lexical positions, so
-- copying a slot takes its current value even under a later shadowing bind.
inductive Expr (K : Type) where
  | literal (v : Option K)
  | slot (i : Nat)
  | choose (a b : Expr K)
  | bind (value rest : Expr K)
  | unknown

variable {K : Type}
abbrev Env (K : Type) := List (Option K)

inductive Eval : Env K → Expr K → Option K → Prop where
  | value {s v} : Eval s (.literal v) v
  | read {s : Env K} {i v} : s[i]? = some v → Eval s (.slot i) v
  | left {s x y v} : Eval s x v → Eval s (.choose x y) v
  | right {s x y v} : Eval s y v → Eval s (.choose x y) v
  | save {s x y v w} : Eval s x v → Eval (v::s) y w → Eval s (.bind x y) w
  | any {s v} : Eval s .unknown v

-- Keep each choice paired with its own continuation. Missing information
-- is distinct from a known nil and from a statically skipped invocation.
def walk (s : Env K) (x : Expr K) (accept : Option K → Bool) : Bool :=
  match x with
  | .literal v => accept v
  | .slot i => s[i]?.any accept
  | .choose l r => walk s l accept && walk s r accept
  | .bind a b => walk s a fun v => walk (v::s) b accept
  | .unknown => false

variable {s : Env K} {x : Expr K} {accept : Option K → Bool}

theorem every {v} (actual : Eval s x v) (ok : walk s x accept) : accept v := by
  induction actual generalizing accept with
  | value => exact ok
  | read h => simpa [walk,h] using ok
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2
  | save _ _ ia ib =>
    rw [walk] at ok
    exact ib (ia ok)
  | any => contradiction

theorem inhabited (ok : walk s x accept) : ∃ v, Eval s x v := by
  induction x generalizing s accept with
  | literal v => exact ⟨_,.value⟩
  | slot i =>
    cases h : s[i]? with
    | none => simp [walk,h] at ok
    | some v => exact ⟨v,.read h⟩
  | choose a b ia _ =>
    obtain ⟨v,h⟩ := ia (Bool.and_eq_true_iff.mp ok).1
    exact ⟨v,.left h⟩
  | bind a b ia ib =>
    rw [walk] at ok
    obtain ⟨v,h⟩ := ia ok
    obtain ⟨w,k⟩ := ib (every h ok)
    exact ⟨w,.save h k⟩
  | unknown => contradiction

theorem monotone {other : Option K → Bool} (ok : walk s x accept)
    (more : ∀ v, Eval s x v → accept v → other v) : walk s x other := by
  induction x generalizing s accept other with
  | literal v => exact more v .value ok
  | slot i =>
    obtain ⟨v,h⟩ := inhabited ok
    cases h with | read hit => simpa [walk,hit] using more v (.read hit) (every (.read hit) ok)
  | choose a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨ia l (fun _ h => more _ (.left h)),
      ib r (fun _ h => more _ (.right h))⟩
  | bind a b ia ib =>
    simp only [walk] at ok ⊢
    exact ia ok fun v ev h => ib h fun _ ew => more _ (.save ev ew)
  | unknown => contradiction

-- Backward direction for a fully enumerated expression. In particular a
-- target outside the image cannot be required by a successful traversal.
theorem sufficient (known : walk s x (fun _ => true))
    (all : ∀ v, Eval s x v → accept v) : walk s x accept := by
  induction x generalizing s accept with
  | literal v => exact all v .value
  | slot i =>
    obtain ⟨v,h⟩ := inhabited known
    cases h with | read hit => simpa [walk,hit] using all v (.read hit)
  | choose a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp known
    exact Bool.and_eq_true_iff.mpr ⟨ia l (fun _ h => all _ (.left h)),
      ib r (fun _ h => all _ (.right h))⟩
  | bind a b ia ib =>
    simp only [walk] at known ⊢
    have base : walk s a (fun _ => true) := by
      -- Drop only the continuation, retaining the knowledge check.
      exact monotone known (fun _ _ _ => rfl)
    exact ia base fun v ev => ib (every ev known) fun w ew => all w (.save ev ew)
  | unknown => contradiction

def verify (active guard : Bool) (s : Env K) (x : Expr K) (check : K → Bool) :=
  !active || walk s x (fun v => v.elim guard check)

theorem invoke {guard check k} (ok : verify true guard s x check)
    (e : Eval s x (some k)) : check k := every e (show walk s x
    (fun v => v.elim guard check) from ok)

theorem nil {guard check} (ok : verify true guard s x check)
    (e : Eval s x none) : guard := every e (show walk s x
    (fun v => v.elim guard check) from ok)

end Practical.Calls.Targets
