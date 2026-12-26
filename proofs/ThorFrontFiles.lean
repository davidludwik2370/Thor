import ThorFrontBytes

/- Name lookup in an ordered set of files. A package key is the resolved
   directory identity. The source reader below uses flat relative imports.
   Unknown conditions retain both arms for later specialization. -/
namespace ThorFrontFiles

abbrev Location := Nat × Nat
abbrev Flags := List (String × Bool)

inductive Cond where
  | lit (b : Bool)
  | config (key : String) (fallback : Bool)
  | pending
  | neg (c : Cond)
  deriving Repr, DecidableEq

def value (flags : Flags) : Cond → Option Bool
  | .lit b => some b
  | .config k d => some ((flags.reverse.lookup k).getD d)
  | .pending => none
  | .neg c => (value flags c).map (!·)

theorem lastFlag (flags k b d) :
    value (flags ++ [(k,b)]) (.config k d) = some b := by
  simp [value]

abbrev Path := List (Cond × Bool)

def active (f : Flags) (path : Path) : Bool :=
  path.all fun (c,b) => (value f c).all (· == b)

theorem branch {f : Flags} {c : Cond} {b : Bool} (h : value f c = some b) (rest : Path) :
    active f ((c,b)::rest) = active f rest ∧ active f ((c,!b)::rest) = false := by
  cases b <;> simp [active,h]

theorem pending {f : Flags} {c : Cond} (h : value f c = none) (b : Bool) (rest : Path) :
    active f ((c,b)::rest) = active f rest := by simp [active,h]

theorem pathExact (f path) : active f path = true ↔
    ∀ c b, (c,b) ∈ path → ∀ v, value f c = some v → v = b := by
  simp [active, List.all_eq_true, Option.all_eq_true]

structure Decl (α : Type) where
  site : Location
  pkg : String
  name : String
  localOnly : Bool
  path : Path
  payload : α
  deriving Repr, DecidableEq

structure Request where
  file : Nat
  pkg : String
  name : String
  qualified : Bool
  deriving Repr, DecidableEq

def named (f : Flags) (q : Request) (d : Decl α) :=
  d.pkg == q.pkg && d.name == q.name && active f d.path

def here (f : Flags) (q : Request) (d : Decl α) :=
  !q.qualified && d.site.1 == q.file && named f q d

def shared (f : Flags) (q : Request) (d : Decl α) :=
  !d.localOnly && named f q d

def lookup (f : Flags) (q : Request) (ds : List (Decl α)) :=
  (ds.find? (here f q)).or (ds.find? (shared f q))

def First (p : α → Bool) (ds : List α) (d : α) : Prop :=
  p d = true ∧ ∃ pre post, ds = pre ++ d::post ∧ ∀ x ∈ pre, p x = false

theorem earliest {p : α → Bool} {ds d} : ds.find? p = some d ↔ First p ds d := by
  simp [First,List.find?_eq_some_iff_append]

theorem precedence {f q} {ds : List (Decl α)} {d} :
    lookup f q ds = some d ↔ First (here f q) ds d ∨
      ((∀ x ∈ ds, here f q x = false) ∧ First (shared f q) ds d) := by
  have absent : ds.find? (here f q) = none ↔ ∀ x ∈ ds, here f q x = false := by simp [List.find?_eq_none]
  rw [← earliest,← earliest,← absent]
  unfold lookup
  cases ds.find? (here f q) <;> simp

theorem visible {f q} {ds : List (Decl α)} {d} (h : lookup f q ds = some d) :
    d.pkg = q.pkg ∧ d.name = q.name ∧ active f d.path = true ∧
      (d.localOnly = true → q.qualified = false ∧ d.site.1 = q.file) := by
  rcases precedence.mp h with h|⟨_,h⟩
  · have ok := h.1
    simp [here,named] at ok
    exact ⟨ok.2.1.1,ok.2.1.2,ok.2.2,fun _ => ok.1⟩
  · have ok := h.1
    simp [shared,named] at ok
    exact ⟨ok.2.1.1,ok.2.1.2,ok.2.2,by simp [ok.1]⟩

theorem hidden {f q} {ds : List (Decl α)} {d} (priv : d.localOnly = true)
    (outside : d.site.1 ≠ q.file ∨ q.qualified = true) :
    lookup f q ds ≠ some d := by
  intro got
  obtain ⟨a,b⟩ := (visible got).2.2.2 priv
  simp [a,b] at outside

end ThorFrontFiles
