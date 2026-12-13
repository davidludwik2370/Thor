/-
Executable ownership obligations and a relational interpretation that can
also finish in fault. Loop execution is inductive, without an unrolling bound.
-/
import VetGenerations

namespace VetFlow
open VetGenerations

inductive Exit where
  | fall | next | stop | ret (value : Option Header)

abbrev Outcome := Option (State × Exit)
abbrev Post := State → Exit → Bool

def holds (k : Post) : Outcome → Prop
  | none => False
  | some (s,e) => k s e

-- A checker must rule out *all* fault derivations. A sufficient check may
-- reject a safe program, but may never discard an unsuccessful execution.
structure Code where
  run : State → Outcome → Prop
  check : State → Post → Bool
  total : ∀ s, ∃ r, run s r
  sound : ∀ s k r, check s k → run s r → holds k r

def finish (e : Exit) : Code where
  run s r := r = some (s,e)
  check s k := k s e
  total _ := ⟨_,rfl⟩
  sound _ _ _ ok same := same.symm ▸ ok

def done := finish .fall
def leave := finish (.ret none)
def stop := finish .stop
def next := finish .next

def fault : Code where
  run _ r := r = none
  check _ _ := false
  total _ := ⟨_,rfl⟩
  sound _ _ _ ok := by contradiction

def act (a : VetSource.Action) : Code where
  run s r := (¬required a s ∧ r = none) ∨
    ∃ t, applyOp a s = some t ∧ r = some (t,.fall)
  check s k := match applyOp a s with
    | none => false
    | some t => k t .fall
  total s := by
    cases eq : applyOp a s with
    | none => exact ⟨none,.inl ⟨fun pre => by simpa [eq] using (access_exact _ _).mpr pre,rfl⟩⟩
    | some t => exact ⟨_,.inr ⟨t,rfl,rfl⟩⟩
  sound s k r ok trace := by
    cases eq : applyOp a s with
    | none => simp [eq] at ok
    | some t =>
      have pre := (access_exact a s).mp (by simp [eq])
      simp [eq,pre] at trace
      subst r
      simpa [eq,holds] using ok

def indexed (x : Nat) := act (.touch x 0)

def fork (a b : Code) : Code where
  run s r := a.run s r ∨ b.run s r
  check s k := a.check s k && b.check s k
  total s := by
    obtain ⟨r,h⟩ := a.total s
    exact ⟨r,.inl h⟩
  sound s k r ok h := by
    obtain ⟨l,r'⟩ := Bool.and_eq_true_iff.mp ok
    exact h.elim (a.sound s k r l) (b.sound s k r r')

-- Continuations receive the actual state on every exit. The first
-- component of a sequence may fail before reaching its continuation.
def bind (a : Code) (b : State → Exit → Code) : Code where
  run s r := (a.run s none ∧ r = none) ∨
    ∃ t e, a.run s (some (t,e)) ∧ (b t e).run t r
  check s k := a.check s fun t e => (b t e).check t k
  total s := by
    obtain ⟨r,first⟩ := a.total s
    match r with
    | none => exact ⟨none,.inl ⟨first,rfl⟩⟩
    | some (t,e) =>
      obtain ⟨last,h⟩ := (b t e).total t
      exact ⟨last,.inr ⟨t,e,first,h⟩⟩
  sound s k r ok h := by
    rcases h with ⟨bad,_⟩ | ⟨t,e,first,last⟩
    · exact False.elim (a.sound _ _ _ ok bad)
    · exact (b t e).sound _ k _ (a.sound _ _ _ ok first) last

def seq (a b : Code) := bind a fun _ e => match e with
  | .fall => b
  | _ => finish e

def restore (t : State) (e : Exit) : Code where
  run _ r := r = some (t,e)
  check _ k := k t e
  total _ := ⟨_,rfl⟩
  sound _ _ _ ok eq := eq.symm ▸ ok

def scope (x : Nat) (body : Code) := bind body fun t e => restore (t.hide x) e
def unwind (x : Nat) (body : Code) :=
  bind body fun _ e => seq (act (.free x)) (finish e)

theorem return_bypasses (c : Code) (s : State) (k : Post) :
    (seq leave c).check s k = k s (.ret none) := rfl

theorem defer_order (x y : Nat) (c : Code) (s : State) (k : Post) :
    (unwind x (unwind y c)).check s k =
    c.check s (fun t e => match applyOp (.free y) t with
      | none => false
      | some u => match applyOp (.free x) u with
        | none => false
        | some w => k w e) := by
  simp only [unwind, bind, seq, act, finish]

inductive Repeat (body : Code) : State → Outcome → Prop where
  | zero (s) : Repeat body s (some (s,.fall))
  | fail : body.run s none → Repeat body s none
  | brk : body.run s (some (t,.stop)) → Repeat body s (some (t,.fall))
  | ret : body.run s (some (t,.ret v)) → Repeat body s (some (t,.ret v))
  | more : body.run s (some (t,e)) → (e = .fall ∨ e = .next) →
      Repeat body t r → Repeat body s r

def back (s : State) (k : Post) (t : State) : Exit → Bool
  | .fall | .next => decide (s = t)
  | .stop => k t .fall
  | .ret v => k t (.ret v)

theorem repeat_safe (body : Code) (s : State) (k : Post) (r : Outcome)
    (trace : Repeat body s r) (zero : k s .fall) (bodyOK : body.check s (back s k)) :
    holds k r := by
  induction trace with
  | zero => exact zero
  | fail bad => have h := body.sound _ _ _ bodyOK bad; exact h
  | brk b => have h := body.sound _ _ _ bodyOK b; exact h
  | ret b => have h := body.sound _ _ _ bodyOK b; exact h
  | more step edge _ ih =>
    have same := body.sound _ _ _ bodyOK step
    rcases edge with rfl | rfl <;> simp [holds,back] at same <;>
      subst_vars <;> exact ih zero bodyOK

def loop (body : Code) : Code where
  run := Repeat body
  check s k := k s .fall && body.check s (back s k)
  total s := ⟨_,.zero s⟩
  sound s k r ok trace := by
    obtain ⟨z,b⟩ := Bool.and_eq_true_iff.mp ok
    exact repeat_safe body s k r trace z b

def closed (s : State) : Exit → Bool
  | .fall | .ret none => s.live.all (!·)
  | _ => false

def accepts (c : Code) := c.check {} closed

theorem no_fault (c : Code) (ok : accepts c) : ¬ c.run {} none :=
  fun bad => c.sound {} closed none ok bad

theorem clean_exit (c : Code) (ok : accepts c) {t e} (trace : c.run {} (some (t,e))) :
    (e = .fall ∨ e = .ret none) ∧ ∀ i, t.alive i = false := by
  have finishOk : closed t e := c.sound {} closed _ ok trace
  have facts : (e = .fall ∨ e = .ret none) ∧ t.live.all (!·) := by
    cases e with
    | ret v => cases v <;> simp_all [closed]
    | _ => simp_all [closed]
  refine ⟨facts.1, fun i => ?_⟩
  unfold State.alive
  cases hi : t.live[i]? with
  | none => rfl
  | some b => simpa using List.all_eq_true.mp facts.2 b (List.mem_of_getElem? hi)

end VetFlow
