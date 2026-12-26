import ThorShipReads

/- Each layer gets a separate address space. A slot models the physical
   filename only. A displaced complete packet can still be read there. -/
namespace ThorShipStore
open ThorShipReads

inductive Layer where
  | parser | arena | scope | permissions | lifetime | evaluation | helper | scalar
  deriving DecidableEq, Repr
abbrev Key := Layer × String
abbrev Packet (α : Type) := Key × α × Trace
abbrev Store (α : Type) := List (Nat × Packet α)
abbrev Program (α : Type) := Key → ThorShipReads.Task α

inductive Event where
  | write (slot : Nat) (key : Key) (inputs : World) (complete : Bool)
  | relocate (slot origin : Nat)
  | evict (slot : Nat)
  | pending
  | interrupt
  | clear

def remove (s : Store α) (i : Nat) := s.filter (fun p => p.1 != i)
def step (f : Program α) (s : Store α) : Event → Store α
  | .pending | .interrupt => s
  | .clear => []
  | .evict i => remove s i
  | .relocate i j =>
    match s.lookup j with
    | none => remove s i
    | some packet => (i,packet) :: remove s i
  | .write i k w complete =>
    match complete,capture w (f k) with
    | true,some pair => (i,k,pair)::remove s i
    | _,_ => remove s i

def Origin (f : Program α) (p : Packet α) :=
  ∃ w, capture w (f p.1) = some p.2

def Sound (f : Program α) (s : Store α) := ∀ i p, (i,p) ∈ s → Origin f p

theorem lookup {s : Store α} {f i p} (inv : Sound f s) (hit : s.lookup i = some p) :
    Origin f p := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    obtain ⟨j,v⟩ := x
    by_cases eq : i = j
    · subst j
      have : v = p := by simpa using hit
      exact inv i p (by simp [this])
    · apply ih (fun n q h => inv n q (List.mem_cons_of_mem _ h))
      simpa [beq_eq_false_iff_ne.mpr eq,List.lookup] using hit

theorem removeSound {f : Program α} {s} (ok : Sound f s) (i) : Sound f (remove s i) :=
  fun j p h => ok j p (List.mem_filter.mp h).1

theorem push {f : Program α} {s i p} (ok : Sound f s) (h : Origin f p) :
    Sound f ((i,p)::remove s i) := by
  intro j q mem
  rcases List.mem_cons.mp mem with eq|rest
  · cases eq; exact h
  · exact removeSound ok i j q rest

theorem transition {f : Program α} {s} (ok : Sound f s) (e) : Sound f (step f s e) := by
  cases e with
  | pending | interrupt => exact ok
  | clear => simp [step,Sound]
  | evict i => exact removeSound ok i
  | relocate i j =>
    cases h : s.lookup j with
    | none => simpa [step,h] using removeSound ok i
    | some p => simpa [step,h] using push (i:=i) ok (lookup ok h)
  | write i k w complete =>
    cases complete with
    | false => exact removeSound ok i
    | true =>
      cases h : capture w (f k) with
      | none => simpa [step,h] using removeSound ok i
      | some pair =>
        simp only [step,h]
        exact push ok ⟨w,h⟩

theorem history (f : Program α) (events : List Event) {s} (ok : Sound f s) :
    Sound f (events.foldl (step f) s) := by
  induction events generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (transition ok e)

def probe (s : Store α) (i : Nat) (k : Key) (w : World) : Option α := do
  let (stored,x,rs) ← s.lookup i
  guard (stored == k && valid w rs)
  return x

theorem checked {s : Store α} {i k w x} :
    probe s i k w = some x ↔ ∃ rs, s.lookup i = some (k,x,rs) ∧ valid w rs = true := by
  simp [probe,guard,Option.bind_eq_some_iff]
  grind

theorem hit {f : Program α} {s i k w x} (inv : Sound f s) (ok : probe s i k w = some x) :
    run w (f k) = some x := by
  obtain ⟨rs,l,v⟩ := checked.mp ok
  obtain ⟨_,r⟩ := lookup inv l
  exact usable r v

def fetch (f : Program α) (es : List Event) (i : Nat) (k : Key) (w : World) :=
  (probe (es.foldl (step f) []) i k w).orElse fun _ => run w (f k)

theorem fresh (f : Program α) (es i k w) : fetch f es i k w = run w (f k) := by
  unfold fetch
  cases h : probe (es.foldl (step f) []) i k w with
  | none => rfl
  | some x => exact (hit (history f es (by simp [Sound])) h).symm

theorem mismatch {s : Store α} {i other x rs} (atSlot : s.lookup i = some (other,x,rs))
    (k w) (bad : other ≠ k ∨ valid w rs = false) : probe s i k w = none := by
  rcases bad with h|h <;> simp [probe,atSlot,h,guard]

theorem warm {f : Program α} {w k x} (ok : run w (f k) = some x) (s i) :
    probe (step f s (.write i k w true)) i k w = some x := by
  rw [← agreement] at ok
  obtain ⟨⟨_,rs⟩,got,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact checked.mpr ⟨rs,by simp [step,got],exactReads got⟩

end ThorShipStore
