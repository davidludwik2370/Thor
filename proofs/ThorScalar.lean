/- Closed scalar file grammar. Byte strings retain both the name spellings
   and the decimal literals. No AST, name lookup or cached facts are inputs. -/
namespace ThorScalar

abbrev Bytes := List UInt8
def ascii (s : String) : Bytes := s.toList.map (fun c => c.toNat.toUInt8)
def digit (b : UInt8) := 48 ≤ b && b ≤ 57
def letter (b : UInt8) := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
def atom (b : UInt8) := digit b || letter b || b == 95

-- Exclude the union of Thor and Odin keywords and names with a special
-- meaning for this module. The fallback remains responsible for those.
def reserved : List String :=
  ["import", "foreign", "package", "typeid", "when", "where", "if", "else",
   "for", "switch", "in", "not_in", "do", "case", "break", "continue",
   "fallthrough", "defer", "return", "proc", "struct", "union", "enum",
   "bit_set", "bit_field", "map", "dynamic", "auto_cast", "cast", "transmute",
   "distinct", "using", "context", "or_else", "or_return", "or_break",
   "or_continue", "asm", "matrix", "or_panic", "fn", "int", "main", "init",
   "true", "false", "nil", "runtime", "builtin", "intrinsics", "base", "core"]

def name (x : Bytes) : Bool :=
  x.head?.any letter && x.all atom && !(reserved.map ascii).contains x

def number (n : Bytes) : Bool :=
  !n.isEmpty && n.length ≤ 9 && n.all digit && (n.length == 1 || n.head? != some 48)

structure Step where
  localName : Bytes
  literal : Bytes
  op : UInt8
  deriving DecidableEq, Repr

structure File where
  pkg : Bytes
  symbol : Bytes
  param : Bytes
  steps : List Step
  deriving DecidableEq, Repr

def supported (b : UInt8) : Bool := b == 42 || b == 43 || b == 45

def well (used : List Bytes) : List Step → Bool
  | [] => true
  | a :: rest => name a.localName && !used.contains a.localName &&
      number a.literal && supported a.op && well (a.localName :: used) rest

def admissible (library : Bool) (f : File) : Bool :=
  (if library then name f.pkg else f.pkg == ascii "main") &&
  name f.symbol && name f.param && f.symbol != f.param && !f.steps.isEmpty &&
  well [f.param, f.symbol] f.steps

inductive Syntax where | thor | odin deriving DecidableEq

def introText (d : Syntax) := ascii (if d = .thor then " :: fn(" else " :: proc(")
def assignText (d : Syntax) := ascii (if d = .thor then " :> " else " := ")
def exitText (d : Syntax) := ascii (if d = .thor then "    " else "    return ")
def afterPackage (library : Bool) := ascii (if library then "\n@(export)\n" else "\n")
def suffixText (library : Bool) := ascii (if library then "\n}\n" else "\n}\nmain :: proc() {}\n")

def rows (d : Syntax) (lib : Bool) (x : Bytes) : List Step → Bytes
  | [] => exitText d ++ x ++ suffixText lib
  | a::rest => ascii "    " ++ a.localName ++ assignText d ++ a.literal ++
      [32, a.op, 32] ++ x ++ [10] ++ rows d lib a.localName rest

def text (d : Syntax) (lib : Bool) (f : File) : Bytes :=
  ascii "package " ++ f.pkg ++ afterPackage lib ++ f.symbol ++ introText d ++
    f.param ++ ascii ": int) -> int {\n" ++ rows d lib f.param f.steps

-- Cursor discovery is deliberately insufficient to accept a file. The
-- full source must match, including every predecessor read and the exit.
def headWord (s : Bytes) := s.takeWhile atom
def tailWord (s : Bytes) := s.dropWhile atom

def scan (d : Syntax) : Nat → Bytes → List Step
  | 0, _ => []
  | n+1, s =>
    let start := s.drop 4
    let id := headWord start
    let tail := tailWord start
    if tail.head? == some 10 || id == ascii "return" then [] else
      let value := tail.drop 4
      let stop := tailWord value
      let prev := stop.drop 3
      ⟨id, headWord value, (stop[1]?).getD 0⟩ ::
        scan d n ((tailWord prev).drop 1)

def capture (d : Syntax) (lib : Bool) (s : Bytes) : File :=
  let p := s.drop 8
  let f := (tailWord p).drop (afterPackage lib).length
  let x := (tailWord f).drop (introText d).length
  let body := (tailWord x).drop 16
  ⟨headWord p, headWord f, headWord x, scan d s.length body⟩

def read (d : Syntax) (lib : Bool) (s : Bytes) : Option File :=
  let f := capture d lib s
  if admissible lib f && text d lib f == s then some f else none

theorem name_letters {x} (h : name x) : x.all atom := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem not_return {x} (h : name x) : x ≠ ascii "return" := by
  rintro rfl
  revert h
  decide +kernel

theorem digits {x} (h : number x) : x.all atom := by
  have d : x.all digit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact List.all_eq_true.mpr fun a ha => by simp [atom, List.all_eq_true.mp d a ha]

theorem split_head {x : Bytes} (ok : x.all atom) (b : UInt8) (tail : Bytes) (stop : atom b = false) :
    headWord (x ++ b :: tail) = x := by
  simp [headWord, List.takeWhile_append_of_pos (List.all_eq_true.mp ok), stop]

theorem split_tail {x : Bytes} (ok : x.all atom) (b : UInt8) (tail : Bytes) (stop : atom b = false) :
    tailWord (x ++ b :: tail) = b :: tail := by
  simp [tailWord, List.dropWhile_append_of_pos (List.all_eq_true.mp ok), stop]

theorem bodySize d lib x steps : steps.length ≤ (rows d lib x steps).length := by
  induction steps generalizing x with
  | nil => simp
  | cons a tl ih =>
    specialize ih a.localName
    simp only [rows,List.length_append,List.length_cons,List.length_nil]
    omega

theorem captured_rows {used steps x} (ok : well used steps) (hx : x.all atom)
    (d : Syntax) (lib : Bool) (fuel : Nat) (len : steps.length ≤ fuel) :
    scan d fuel (rows d lib x steps) = steps := by
  induction steps generalizing used x fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ n =>
      cases d with
      | odin => rfl
      | thor =>
        change scan .thor (n+1) ([32,32,32,32] ++ x ++ suffixText lib) = []
        have endByte : (tailWord (x ++ suffixText lib)).head? = some 10 := by
          cases lib <;> exact congrArg List.head? (split_tail hx 10 _ (by decide))
        simp [scan, endByte]
  | cons a rest ih =>
    cases fuel with
    | zero => simp at len
    | succ n =>
      simp only [well,Bool.and_eq_true_iff] at ok
      obtain ⟨⟨⟨⟨hn,_⟩,hc⟩,_⟩,ht⟩ := ok
      have nameOk := name_letters hn
      have numOk := digits hc
      have h := ih ht nameOk n (Nat.le_of_succ_le_succ len)
      have ns := not_return hn
      have eq : assignText d = [32,58,if d = .thor then 62 else 61,32] := by cases d <;> rfl
      have pad : ascii "    " = [32,32,32,32] := rfl
      have s32 : atom 32 = false := by decide
      have s10 : atom 10 = false := by decide
      rw [rows,eq,pad]
      simp [scan, List.append_assoc,split_head nameOk 32 _ s32,split_tail nameOk 32 _ s32,
        ns,split_head numOk 32 _ s32,split_tail numOk 32 _ s32,split_tail hx 10 _ s10,h]


theorem captured {f lib} (ok : admissible lib f) (d) :
    capture d lib (text d lib f) = f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,hx⟩,_⟩,_⟩,wellFormed⟩ := ok
  have pkg : f.pkg.all atom := by
    split at hp
    · exact name_letters hp
    · rw [beq_iff_eq.mp hp]; decide
  have len : f.steps.length ≤ (text d lib f).length := by
    simp only [text,List.length_append]
    have := bodySize d lib f.param f.steps
    omega
  have body := captured_rows wellFormed (name_letters hx) d lib _ len
  have p : ascii "package " = [112,97,99,107,97,103,101,32] := rfl
  have tail : ascii ": int) -> int {\n" =
      [58,32,105,110,116,41,32,45,62,32,105,110,116,32,123,10] := rfl
  have delim : afterPackage lib = 10 :: (afterPackage lib).tail := by cases lib <;> rfl
  have introD : introText d = 32 :: (introText d).tail := by cases d <;> rfl
  have h32 : atom 32 = false := by decide
  have h58 : atom 58 = false := by decide
  have h10 : atom 10 = false := by decide
  generalize hh : text d lib f = whole at body ⊢
  unfold capture
  generalize he : whole.length = n at body ⊢
  rw [← hh, text,p,tail]
  have cut {x : Bytes} (ok : x.all atom) {q : Bytes} {b : UInt8}
      (de : q = b :: q.tail) (bad : atom b = false) (rest : Bytes) :
      headWord (x ++ (q ++ rest)) = x ∧
      (tailWord (x ++ (q ++ rest))).drop q.length = rest := by
    have eq : q ++ rest = b :: (q.tail ++ rest) := by rw [de] <;> rfl
    refine ⟨by rw [eq,split_head ok _ _ bad], ?_⟩
    rw [eq,split_tail ok _ _ bad,← eq,List.drop_left]
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero, (cut pkg delim h10 _).1,(cut pkg delim h10 _).2,
    (cut (name_letters hf) introD h32 _).1,(cut (name_letters hf) introD h32 _).2,
    split_head (name_letters hx) 58 _ h58, split_tail (name_letters hx) 58 _ h58, body]

theorem exact_read {d lib s f} :
    read d lib s = some f ↔ admissible lib f = true ∧ text d lib f = s := by
  constructor
  · simp only [read]
    split
    · next h =>
      rintro eq
      cases eq
      exact ⟨(Bool.and_eq_true_iff.mp h).1, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩
    · simp
  · rintro ⟨ok,rfl⟩
    simp [read,captured ok,ok]

theorem unique {d lib f g} (a : admissible lib f) (b : admissible lib g)
    (same : text d lib f = text d lib g) : f = g := by
  simpa [captured a, captured b] using congrArg (capture d lib) same

end ThorScalar
