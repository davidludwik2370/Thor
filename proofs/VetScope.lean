import VetCall

/- Keep registration at its original point. Each path has already selected
   its result binding and stopped at its first return. Its entered scopes,
   including nested scopes, still have to unwind. Bindings cannot change. -/
namespace VetFn
open VetAccess VetStorage

inductive Actions where
  | done
  | use (p : Place) (write : Bool) (rest : Actions)
  | alloc (rest : Actions)
  | free (p : Place) (rest : Actions)
  | later (p : Place) (rest : Actions)
  | block (inside rest : Actions)
  | call (link : Link) (rest : Actions)


def releaseThen (c : Caller) (p : Place) (q : Post) : Post :=
  fun h n => ∀ v, Select c h p v → c.high ≤ v.id ∧ Whole h v ∧ q (drop h v.id) n

-- The specification passes a postcondition through each lexical block.
def Actions.Pre (c : Caller) : Actions → Post → Post
  | .done, q => q
  | .use p w rest, q => fun h n => CanAccess c h p w ∧ rest.Pre c q h n
  | .alloc rest, q => fun h n => h (c.high+n) = 0 ∧
      ∀ size, 0 < size → rest.Pre c q (install h (c.high+n) size) (n+1)
  | .free p rest, q => releaseThen c p (rest.Pre c q)
  | .later p rest, q => rest.Pre c (releaseThen c p q)
  | .call l rest, q => callPre c l (rest.Pre c q)
  | .block a rest, q => a.Pre c (rest.Pre c q)

def expand : Actions → Body → Body
  | .done, k => k
  | .use p w rest, k => .use p w (expand rest k)
  | .alloc rest, k => .alloc (expand rest k)
  | .free p rest, k => .free p (expand rest k)
  | .later p rest, k => expand rest (.free p k)
  | .call l rest, k => invoke l (expand rest k)
  | .block a rest, k => expand a (expand rest k)

theorem lifo (p q : Place) (inner suffix : Actions) (k : Body) :
    expand (.block (.later p (.later q inner)) suffix) k =
    expand inner (.free q (.free p (expand suffix k))) := rfl

def requires (c : Caller) (b : Body) : Post := fun h n => Pre c h n b

theorem expansion (c : Caller) (a : Actions) (k : Body) :
    requires c (expand a k) = a.Pre c (requires c k) := by
  induction a generalizing k with
  | done => rfl
  | block a b ia ib => rw [expand, ia, ib]; rfl
  | call l b ih =>
    rw [expand, Actions.Pre, ← ih]
    funext h n
    exact propext (invoke_exact ..)
  | later p b ih => rw [expand, ih]; rfl
  | use _ _ _ ih | alloc _ ih | free _ _ ih =>
    rw [expand]
    funext h n
    simp only [Actions.Pre, releaseThen, ← ih]
    rfl

inductive Result where
  | scalar
  | give (p : Place)

inductive Routes where
  | path (actions : Actions) (result : Result)
  | branch (left right : Routes)

def terminal : Result → Body
  | .scalar => .scalar
  | .give p => .give p

def Routes.Pre (c : Caller) : Routes → Prop
  | .path a r => a.Pre c (requires c (terminal r)) c.initial 0
  | .branch a b => a.Pre c ∧ b.Pre c

def normalize : Routes → Body
  | .path a r => expand a (terminal r)
  | .branch a b => .branch (normalize a) (normalize b)

theorem paths (c : Caller) (r : Routes) :
    Pre c c.initial 0 (normalize r) ↔ r.Pre c := by
  induction r with
  | path a r =>
    change requires c (expand a (terminal r)) c.initial 0 ↔ _
    rw [expansion]; rfl
  | branch a b ia ib => simp [normalize, Pre, Routes.Pre, ia, ib]

theorem scoped_floor (budget : Nat) (r : Routes) :
    admitBody budget (normalize r) = true ↔
    cost (normalize r) ≤ budget ∧ ∀ c : Caller, r.Pre c := by
  simp only [floor, paths]

-- An early return does not transfer an owner that is still scheduled for release.
example : admitBody 4096 (normalize
    (.path (.alloc (.later (.owned 0) .done)) (.give (.owned 0)))) = false := by decide
example : admitBody 2 (normalize
    (.path (.alloc (.later (.owned 0) .done)) .scalar)) = false := by decide
example : admitBody 3 (normalize
    (.path (.alloc (.later (.owned 0) .done)) .scalar)) = true := by decide

end VetFn
