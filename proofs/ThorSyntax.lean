/-
A source position is a UTF-8 byte offset. Trivia is retained. The producer
supplies the lexeme boundaries and node indices, never the source bytes.
This model checks continuity and the uniqueness of ownership of each byte.
It assumes UTF-8 decoding and lexical classification at the input boundary.
-/
namespace ThorSyntax

structure Piece where
  start : Nat
  stop : Nat
  bytes : List Nat
  node : Option Nat
  deriving DecidableEq

def layout (nodes : Nat) (pos : Nat) : List Piece → Bool
  | [] => true
  | p :: ps =>
    p.start == pos && p.stop == pos + p.bytes.length && 0 < p.bytes.length &&
    (p.node.getD 0 < nodes) && layout nodes p.stop ps

def accepts (raw : List Nat) (nodes : Nat) (parts : List Piece) : Bool :=
  layout nodes 0 parts && parts.flatMap Piece.bytes == raw

def owners (offset : Nat) : List Piece → Nat
  | [] => 0
  | p :: ps => (if p.start ≤ offset ∧ offset < p.stop then 1 else 0) + owners offset ps

theorem layout_count (ps : List Piece) (n pos i : Nat) (h : layout n pos ps = true) :
    owners i ps = if pos ≤ i ∧ i < pos + (ps.flatMap Piece.bytes).length then 1 else 0 := by
  induction ps generalizing pos with
  | nil => simp [owners]
  | cons p ps ih =>
    simp only [layout, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs, he⟩, _⟩, _⟩, ht⟩ := h
    simp only [owners, ih _ ht, List.flatMap_cons, List.length_append, hs, he]
    split <;> split <;> split <;> omega

theorem exactly_one (raw : List Nat) (n : Nat) (ps : List Piece)
    (h : accepts raw n ps = true) (i : Nat) (hi : i < raw.length) : owners i ps = 1 := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  rw [layout_count ps n 0 i h.1, h.2]
  simp [hi]

theorem original (raw : List Nat) (n : Nat) (ps : List Piece)
    (h : accepts raw n ps = true) : ps.flatMap Piece.bytes = raw := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/- Binary operator classes of the unparenthesized Thor grammar. A parenthesized
term starts another tree. Prefix operands are parsed before ordinary binary
operators, but a power may have a prefix operand only on its right.
Membership allows a specially parsed bare interval with additive endpoints. -/
inductive Op where
  | interval | disjunction | conjunction | comparison | additive | membership
  | multiplicative | power
  deriving DecidableEq, Repr

def rank : Op → Nat
  | .interval => 2
  | .disjunction => 3
  | .conjunction => 4
  | .comparison => 5
  | .additive | .membership => 6
  | .multiplicative => 7
  | .power => 8

def edge (outer inner : Op) (right : Bool) : Bool :=
  (right && outer == .membership && inner == .interval) ||
  rank outer < rank inner ||
  (rank outer == rank inner && right == (outer == .power))

theorem power_chain (right : Bool) : edge .power .power right = right := by
  cases right <;> decide

theorem left_chain (op : Op) (h : op ≠ .power) :
    edge op op false = true ∧ edge op op true = false := by
  cases op <;> first | decide | contradiction

theorem precedence (a b : Op) (right : Bool)
    (h : edge a b right = true) (lo : rank b < rank a) :
    a = .membership ∧ b = .interval ∧ right = true := by
  simp only [edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨⟨r,ha⟩,hb⟩ | gt) | ⟨eq,_⟩
  · exact ⟨ha,hb,r⟩
  · omega
  · omega

-- File selectors use disjunction within an axis and intersection between
-- axes. A negative selector excludes even an explicitly included value.
structure Axis where
  includeNames : List String
  excludeNames : List String

def Axis.admits (axis : Axis) (v : String) : Bool :=
  (axis.includeNames.isEmpty || axis.includeNames.contains v) && !(axis.excludeNames.contains v)

structure Target where
  system : String
  arch : String

structure Group where
  systems : Axis
  arches : Axis

def Group.admits (g : Group) (t : Target) :=
  g.systems.admits t.system && g.arches.admits t.arch

def selected (t : Target) (lines : List (List Group)) :=
  lines.all fun alternatives => alternatives.any (fun g => g.admits t)

theorem all_lines (t : Target) (lines : List (List Group)) :
    selected t lines = true ↔ ∀ line ∈ lines, ∃ g ∈ line, g.admits t = true := by
  simp [selected, List.all_eq_true, List.any_eq_true]

theorem exclusion (a : Axis) (v : String) (h : v ∈ a.excludeNames) :
    a.admits v = false := by simp [Axis.admits,h]

end ThorSyntax
