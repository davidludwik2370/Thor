/- Byte tokens and cursor invariants shared by all frontend readers. -/
namespace ThorInput

abbrev Bytes := List Nat
def word (s : String) : Bytes := s.toList.map Char.toNat
def digit (c : Nat) := 48 ≤ c && c ≤ 57
def letter (c : Nat) := c == 95 || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def part (c : Nat) := letter c || digit c
-- bool and unreachable are shadowable predeclared names. The scalar
-- readers reserve int because it is the fixed signature type.
def identifier (s : Bytes) :=
  (s.head?.any letter) && s.all part && s != word "_" &&
  !["package","proc","fn","return","int","true","false","if","else","for",
    "in","defer","when","do","switch","case","break","continue","fallthrough",
    "import","using","foreign","struct","enum","union","distinct","map","dynamic",
    "typeid","or_else","or_return","not_in","or_break","or_continue","or_panic",
    "where","context","nil","cast","transmute","auto_cast","asm","bit_field",
    "bit_set","matrix"].any (word · == s)

structure Token where
  text : Bytes
  pos : Nat
  deriving DecidableEq, Repr

abbrev Tokens := List Token
-- A word ends a line like an identifier unless it is a nonterminal keyword.
-- The production keyword inventory is checked in ThorFrontParser.
def continuingWords := ["import", "foreign", "package", "when", "where", "if",
    "else", "for", "switch", "in", "not_in", "do",
    "case", "defer", "proc", "struct", "union", "enum",
    "bit_set", "bit_field", "map", "dynamic", "auto_cast", "cast",
    "transmute", "distinct", "using", "or_else", "asm", "matrix"]

def terminal (t : Token) : Bool :=
  t.text == [41] || t.text == [93] || t.text == [125] || t.text == [94] ||
  t.text == [63] || t.text.head? == some 34 ||
  (t.text.head?.any part && !continuingWords.any (word · == t.text))

def newline (pos : Nat) : Tokens → Tokens
  | [] => []
  | t::ts => if terminal t then ⟨[59],pos⟩::t::ts else t::ts

def flush (pos : Nat) (rev : Bytes) (ts : Tokens) : Tokens :=
  if rev.isEmpty then ts else ⟨rev.reverse,pos-rev.length⟩::ts

end ThorInput

namespace ThorFrontBytes
open ThorInput

-- ASI can synthesize ';'. Every other token has exactly these bytes at
-- exactly this offset, even after line endings and nested block comments.
def Spelled (raw : Bytes) (t : Token) : Prop :=
  ∃ pre post : Bytes, raw = pre ++ t.text ++ post ∧ t.pos = pre.length

def Valid (raw : Bytes) (ts : Tokens) : Prop :=
  ∀ t ∈ ts, t.text = [59] ∨ Spelled raw t

def Cursor (raw rest : Bytes) (p : Nat) (w : Bytes) : Prop :=
  ∃ pre : Bytes, raw = pre ++ w.reverse ++ rest ∧ p = pre.length + w.length

variable {raw cs w : Bytes} {ts : Tokens} {p c d : Nat}

theorem Cursor.consume (h : Cursor raw (c::cs) p w) :
    Cursor raw cs (p+1) (c::w) := by
  obtain ⟨pre,rfl,rfl⟩ := h
  exact ⟨pre,by simp [Nat.add_assoc]⟩

theorem Cursor.reset (h : Cursor raw cs p w) : Cursor raw cs p [] := by
  obtain ⟨pre,rfl,rfl⟩ := h
  exact ⟨pre ++ w.reverse, by simp⟩

theorem Cursor.step (h : Cursor raw (c::cs) p w) : Cursor raw cs (p+1) [] :=
  h.consume.reset

theorem Cursor.pair (h : Cursor raw (c::d::cs) p w) : Cursor raw cs (p+2) [] :=
  h.step.step

theorem Cursor.token (h : Cursor raw cs p w) : Spelled raw ⟨w.reverse,p-w.length⟩ := by
  obtain ⟨pre,rfl,rfl⟩ := h
  exact ⟨pre,cs,by simp⟩

theorem Valid.add {t : Token} (v : Valid raw ts) (s : Spelled raw t) : Valid raw (t::ts) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact .inr s
  exact v a ha

theorem Valid.line (v : Valid raw ts) : Valid raw (newline p ts) := by
  cases ts with
  | nil => exact v
  | cons t rest =>
    rw [newline]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl rfl
      exact v a ha
    exact v

theorem Valid.word (v : Valid raw ts) (h : Cursor raw cs p w) : Valid raw (flush p w ts) := by
  unfold flush
  split
  · exact v
  exact v.add h.token

theorem Valid.char (v : Valid raw ts) (h : Cursor raw (c::cs) p w) :
    Valid raw (⟨[c],p⟩ :: flush p w ts) := by
  apply (v.word h).add
  simpa using h.reset.consume.token

theorem Valid.quote (v : Valid raw ts) (h : Cursor raw (34::cs) p w) :
    Valid raw (⟨(34::w).reverse,p-w.length⟩ :: ts) := by
  apply v.add
  simpa using h.consume.token

theorem Valid.rev (v : Valid raw ts) : Valid raw ts.reverse :=
  fun t ht => v t (List.mem_reverse.mp ht)

end ThorFrontBytes
