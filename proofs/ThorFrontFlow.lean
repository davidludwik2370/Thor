import ThorFrontFiles

/- Runtime callback origins, separate from the resolver's stable signature
   site. A formal denotes its actual value on entry. Branches may take either
   arm. A loop result requires a checked invariant, even when fuel runs out. -/
namespace ThorFrontFlow
open ThorFrontFiles

inductive Slot where
  | localAt (site : Location)
  | call (site : Location)
  | direct (site : Location)
  | argument (site : Location) (index : Nat)
  deriving DecidableEq, Repr

inductive Origin where
  | fixed (site : Location)
  | formal (site : Location)
  deriving DecidableEq, Repr

inductive Source where
  | value (o : Origin)
  | read (site : Location)
  deriving DecidableEq, Repr

abbrev Store := List (Slot × Origin)
abbrev Writes := List (Slot × Source)

def fetch (s : Store) (k : Slot) : List Origin :=
  s.filterMap fun p => if p.1 = k then some p.2 else none

theorem member {s k o} : o ∈ fetch s k ↔ (k,o) ∈ s := by
  simp [fetch,List.mem_filterMap]

def read (s : Store) : Source → List Origin
  | .value o => [o]
  | .read p => fetch s (.localAt p)

def remains (ws : Writes) (k : Slot) : Bool :=
  match k with
  | .localAt _ => !(ws.any (·.1 == k))
  | _ => true

-- All operands read the same pre-state, even for swaps. Only writes to
-- locals kill an old entry. Observations accumulate across loop iterations.
def batch (ws : Writes) (s : Store) : Store :=
  (ws.flatMap fun (k,r) => (read s r).map (k,·)) ++ s.filter (remains ws ·.1)

theorem assigned {ws s k o} : (k,o) ∈ batch ws s ↔
    (∃ r, (k,r) ∈ ws ∧ o ∈ read s r) ∨ (k,o) ∈ s ∧ remains ws k := by
  simp [batch,List.mem_flatMap]
  constructor
  · rintro (⟨a,b,h,g⟩|h)
    · obtain ⟨_,rfl⟩ := g
      exact .inl ⟨b,h,by assumption⟩
    · exact .inr h
  · rintro (⟨r,h,g⟩|h)
    · exact .inl ⟨k,r,h,g,rfl⟩
    · exact .inr h

theorem monotone {s t : Store} (h : s ⊆ t) (ws) : batch ws s ⊆ batch ws t := by
  rintro ⟨k,o⟩ m
  rw [assigned] at m ⊢
  rcases m with ⟨r,p,q⟩|⟨p,q⟩
  · refine .inl ⟨r,p,?_⟩
    cases r with
    | value => exact q
    | read => exact member.mpr (h (member.mp q))
  · exact .inr ⟨h p,q⟩

inductive Code where
  | skip
  | write (ws : Writes)
  | seq (a b : Code)
  | branch (a b : Code)
  | loop (a : Code)
  | leave
  | again
  | done
  | unsupported
  deriving DecidableEq, Repr

def thenDo (a b : Code) : Code :=
  match a,b with
  | .skip,x | x,.skip => x
  | x,y => .seq x y

inductive Exit where
  | normal | leave | again | done
  deriving DecidableEq, Repr

-- One path through the projected statements. Returning from inside a
-- nested loop escapes it, whereas break and continue affect one loop.
inductive Runs : Code → Store → Exit → Store → Prop where
  | skip : Runs .skip s .normal s
  | write : Runs (.write ws) s .normal (batch ws s)
  | leave : Runs .leave s .leave s
  | again : Runs .again s .again s
  | done : Runs .done s .done s
  | seq : Runs a s .normal t → Runs b t e u → Runs (.seq a b) s e u
  | stop : Runs a s e t → e ≠ .normal → Runs (.seq a b) s e t
  | left : Runs a s e t → Runs (.branch a b) s e t
  | right : Runs b s e t → Runs (.branch a b) s e t
  | zero : Runs (.loop a) s .normal s
  | step : Runs a s e t → (e = .normal ∨ e = .again) → Runs (.loop a) t f u → Runs (.loop a) s f u
  | breakOut : Runs a s .leave t → Runs (.loop a) s .normal t
  | returnOut : Runs a s .done t → Runs (.loop a) s .done t

abbrev Post := Exit → Store

def one (e : Exit) (s : Store) : Post := fun x => if x = e then s else []
def either (x y : Post) : Post := fun e => (x e ++ y e).eraseDups
def chain (x y : Post) : Post := fun e => if e = .normal then y e else (x e ++ y e).eraseDups

def back (x : Post) := x .normal ++ x .again
def leaveLoop (s : Store) (x : Post) : Post
  | .normal => s ++ x .leave
  | .done => x .done
  | _ => []

def invariantFor (run : Store → Option Post) : Nat → Store → Option (Store × Post)
  | 0,_ => none
  | n+1,s => do
    let x ← run s
    if (back x).all (s.contains ·) then return (s,x)
    invariantFor run n (s ++ (back x).filter fun p => !s.contains p)

theorem closed {run n s a x} (ok : invariantFor run n s = some (a,x)) :
    s ⊆ a ∧ run a = some x ∧ back x ⊆ a := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    simp only [invariantFor,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨p,h,q⟩ := ok
    split at q
    · rename_i sub
      cases q
      exact ⟨List.Subset.refl _,h,fun _ m => by simpa using List.all_eq_true.mp sub _ m⟩
    · obtain ⟨r,f,g⟩ := ih q
      exact ⟨fun _ m => r (List.mem_append_left _ m),f,g⟩

-- Do not materialize targets in an unreachable suffix, even if
-- that suffix assigns fresh literals.
def resumes : Code → Bool
  | .leave | .again | .done | .unsupported => false
  | .seq a b => resumes a && resumes b
  | .branch a b => resumes a || resumes b
  | _ => true

theorem continues {a s t} (run : Runs a s .normal t) : resumes a := by
  generalize e : Exit.normal = result at run
  induction run <;> simp_all [resumes]

def check (limit : Nat) : Code → Store → Option Post
  | .unsupported,_ => none
  | .skip,s => some (one .normal s)
  | .write ws,s => some (one .normal (batch ws s))
  | .leave,s => some (one .leave s)
  | .again,s => some (one .again s)
  | .done,s => some (one .done s)
  | .seq a b,s => do
    let x ← check limit a s
    if resumes a then
      let y ← check limit b (x .normal)
      return chain x y
    return x
  | .branch a b,s => do
    let x ← check limit a s
    let y ← check limit b s
    return either x y
  | .loop a,s => do
    let (i,x) ← invariantFor (check limit a) limit s
    return leaveLoop i x

def Covers (code : Code) (s : Store) (x : Post) :=
  ∀ ⦃c e t⦄, c ⊆ s → Runs code c e t → t ⊆ x e

theorem iterations {a i x} (step : Covers a i x) (inv : back x ⊆ i) :
    Covers (.loop a) i (leaveLoop i x) := by
  intro c e t sub path
  generalize eq : Code.loop a = p at path
  induction path with
  | zero => exact fun _ m => List.mem_append_left _ (sub m)
  | step run side _ _ ih =>
    cases eq
    apply ih _ rfl
    have h := step sub run
    rcases side with rfl|rfl
    · exact fun _ m => inv (List.mem_append_left _ (h m))
    · exact fun _ m => inv (List.mem_append_right _ (h m))
  | breakOut run _ =>
    cases eq
    exact fun _ m => List.mem_append_right _ (step sub run m)
  | returnOut run _ => cases eq; exact step sub run
  | _ => contradiction

theorem sound {n code s x} (ok : check n code s = some x) : Covers code s x := by
  induction code generalizing s x with
  | unsupported => contradiction
  | seq a b l r =>
    by_cases hc : resumes a = true
    · simp [check,hc,Option.bind_eq_some_iff] at ok
      obtain ⟨p,h,q,g,rfl⟩ := ok
      intro c e t sub path
      cases path with
      | seq first last =>
        have v := r g (l h sub first) last
        by_cases he : e = .normal
        · simpa [chain,he] using v
        · simp only [chain,ite_eq_right he]
          exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ (v m))
      | stop first abrupt =>
        simp only [chain,ite_eq_right abrupt]
        exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ (l h sub first m))
    · simp [check,hc] at ok
      intro c e t sub path
      cases path with
      | seq first _ => exact False.elim (hc (continues first))
      | stop first _ => exact l ok sub first
  | branch a b l r =>
    simp [check,Option.bind_eq_some_iff] at ok
    obtain ⟨p,h,q,g,rfl⟩ := ok
    intro c e t sub path
    cases path with
    | left run => exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ (l h sub run m))
    | right run => exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ (r g sub run m))
  | loop a ih =>
    simp [check,Option.bind_eq_some_iff] at ok
    obtain ⟨i,q,h,rfl⟩ := ok
    obtain ⟨sub,run,inv⟩ := closed h
    intro c e t he path
    exact iterations (ih run) inv (List.Subset.trans he sub) path
  | write ws =>
    cases ok
    intro c e t sub path
    cases path
    exact monotone sub _
  | _ =>
    cases ok
    intro c e t sub path
    cases path
    exact sub

def summary (limit : Nat) (code : Code) : Option Store := do
  let x ← check limit code []
  return (x .normal ++ x .done).eraseDups

theorem covered {n code output} (ok : summary n code = some output)
    {e t} (run : Runs code [] e t) (exit : e = .normal ∨ e = .done) :
    t ⊆ output := by
  simp [summary,Option.bind_eq_some_iff] at ok
  obtain ⟨x,h,rfl⟩ := ok
  have sub := sound h (List.Subset.refl _) run
  rcases exit with rfl|rfl
  · exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ (sub m))
  · exact fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ (sub m))

end ThorFrontFlow
