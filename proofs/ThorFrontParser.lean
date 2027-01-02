import ThorInput

/- Production choices shared with the independent source reader.
   Token kinds and spellings are distinct alphabets. A zero rank stops.
   The ordered cases below also generate the two native switch tables. -/
namespace ThorFrontParser
open ThorInput

inductive Gate where
  | plain | thor | ranges | membership
  deriving DecidableEq, Repr

structure Context where
  thor : Bool := true
  ranges : Bool := false
  level : Int := 0
  allowIn : Bool := false
  filterAt : Option Int := none
  stopIn : Bool := false
  later : Bool := false

def Gate.enabled (g : Gate) (c : Context) : Bool := match g with
  | .plain => true
  | .thor => c.thor
  | .ranges => c.ranges
  | .membership => decide (0 ≤ c.level) || c.allowIn

structure Group where
  labels : List (String × String)
  gate : Gate
  rank : Nat

def groups : List Group := [
  ⟨[("Increment","++")], .thor, 6⟩,
  ⟨[("Mul_Mul","**")], .thor, 8⟩,
  ⟨[("Question","?"),("If","if"),("When","when"),("Or_Else","or_else")], .plain, 1⟩,
  ⟨[("Ellipsis",".."),("Range_Half","..<"),("Range_Full","..=")], .ranges, 2⟩,
  ⟨[("Cmp_Or","||")], .plain, 3⟩,
  ⟨[("Cmp_And","&&")], .plain, 4⟩,
  ⟨[("Cmp_Eq","=="),("Not_Eq","!="),("Lt","<"),("Gt",">"),("Lt_Eq","<="),("Gt_Eq",">=")], .plain, 5⟩,
  ⟨[("In","in"),("Not_In","not_in")], .membership, 6⟩,
  ⟨[("Add","+"),("Sub","-"),("Or","|"),("Xor","~")], .plain, 6⟩,
  ⟨[("Mul","*"),("Quo","/"),("Mod","%"),("Mod_Mod","%%"),("And","&"),
    ("And_Not","&~"),("Shl","<<"),("Shr",">>")], .plain, 7⟩]

def labels := groups.flatMap Group.labels
def byKey (f : String × String → String) (k : String) :=
  (groups.find? fun g => g.labels.any fun pair => f pair == k).map fun g => (g.gate,g.rank)

def value (c : Context) : Option (Gate × Nat) → Nat
  | some (gate,n) => if gate.enabled c then n else 0
  | none => 0

def rank (c : Context) (s : String) := value c (byKey Prod.snd s)
def nativeRank (c : Context) (k : String) := value c (byKey Prod.fst k)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem distinct : (labels.map Prod.fst).Nodup ∧ (labels.map Prod.snd).Nodup := by decide +kernel

theorem agreement (c : Context) {p} (h : p ∈ labels) :
    nativeRank c p.1 = rank c p.2 := by
  have checked : labels.all (fun q => byKey Prod.fst q.1 == byKey Prod.snd q.2) = true := by decide +kernel
  exact congrArg (value c) (eq_of_beq (List.all_eq_true.mp checked p h))

def guardKind (c : Context) (k : String) : Bool :=
  !(k == "If" && c.filterAt == some c.level) &&
  !(c.stopIn && (k == "In" || k == "Not_In")) &&
  !((k == "If" || k == "When") && c.later && c.level ≤ 0)

def continues (c : Context) (k : String) (n : Nat) :=
  nativeRank c k == n && guardKind c k

theorem boundary {c k n} (ok : continues c k n = true) :
    nativeRank c k = n ∧ guardKind c k = true := by simpa [continues] using ok

theorem stopMember (c : Context) (n : Nat) :
    continues {c with stopIn := true} "In" n = false ∧
    continues {c with stopIn := true} "Not_In" n = false := by simp [continues,guardKind]

theorem filter (c : Context) (n : Nat) :
    continues {c with filterAt := some c.level} "If" n = false := by simp [continues,guardKind]

theorem newLine (c : Context) (n : Nat) (h : c.level ≤ 0) :
    continues {c with later := true} "If" n = false ∧
    continues {c with later := true} "When" n = false := by simp [continues,guardKind,h]

def keywords : List (String × String) :=
  [("Import", "import"), ("Foreign", "foreign"), ("Package", "package"),
    ("Typeid", "typeid"), ("When", "when"), ("Where", "where"),
    ("If", "if"), ("Else", "else"), ("For", "for"),
    ("Switch", "switch"), ("In", "in"), ("Not_In", "not_in"),
    ("Do", "do"), ("Case", "case"), ("Break", "break"),
    ("Continue", "continue"), ("Fallthrough", "fallthrough"), ("Defer", "defer"),
    ("Return", "return"), ("Proc", "proc"), ("Struct", "struct"),
    ("Union", "union"), ("Enum", "enum"), ("Bit_Set", "bit_set"),
    ("Bit_Field", "bit_field"), ("Map", "map"), ("Dynamic", "dynamic"),
    ("Auto_Cast", "auto_cast"), ("Cast", "cast"), ("Transmute", "transmute"),
    ("Distinct", "distinct"), ("Using", "using"), ("Context", "context"),
    ("Or_Else", "or_else"), ("Or_Return", "or_return"), ("Or_Break", "or_break"),
    ("Or_Continue", "or_continue"), ("Asm", "asm"), ("Matrix", "matrix")]

def ends := ["Ident", "Context", "Typeid", "Break", "Continue",
    "Fallthrough", "Return", "Integer", "Float", "Imag",
    "Rune", "String", "Undef", "Question", "Pointer",
    "Close_Paren", "Close_Bracket", "Close_Brace", "Decrement", "Not", "Or_Return",
    "Or_Break", "Or_Continue"]

def nextSemi (k : String) (thor previous : Bool) : Bool :=
  if k == "Invalid" || k == "Comment" then previous
  else if k == "Increment" then !thor else ends.contains k

theorem wordsAgree {p} (h : p ∈ keywords) (prev : Bool) (i : Nat) :
    nextSemi p.1 true prev = terminal ⟨word p.2,i⟩ := by
  have checked : keywords.all (fun q => nextSemi q.1 true false == terminal ⟨word q.2,0⟩ &&
    nextSemi q.1 true true == terminal ⟨word q.2,0⟩) = true := by decide +kernel
  have a := List.all_eq_true.mp checked p h
  simp only [Bool.and_eq_true] at a
  cases prev
  · exact eq_of_beq a.1
  · exact eq_of_beq a.2

theorem trivia (t p : Bool) :
    nextSemi "Comment" t p = p ∧ nextSemi "Increment" t p = !t := by
  constructor <;> rfl

def codeHeader := "// Generated by proofs/ThorFrontParser.lean. Run tools/check_vet_proof.py --write-parser.\n"

def cases (names : List String) := "\tcase ." ++ String.intercalate ", ." names ++ ":\n"

-- Target subset used by the generated precedence switch. Interpret the
-- branches here, then serialize those same branches into the Odin file.
-- The source rank uses Gate.enabled, independent of branch orientation.
inductive Test where
  | dialect | disabledRange | blockedIn

def Test.holds (c : Context) : Test → Bool
  | .dialect => c.thor
  | .disabledRange => !c.ranges
  | .blockedIn => c.level < 0 && !c.allowIn

def Test.code : Test → String
  | .dialect => "p.thor"
  | .disabledRange => "!p.allow_range"
  | .blockedIn => "p.expr_level < 0 && !p.allow_in_expr"

inductive Branch where
  | result (n : Nat)
  | choose (test : Test) (yes no : Nat)

def Branch.run (c : Context) : Branch → Nat
  | .result n => n
  | .choose t a b => if t.holds c then a else b

def Branch.code : Branch → String
  | .result n => "return " ++ toString n
  | .choose t a b => "if " ++ t.code ++ " { return " ++ toString a ++ " }\n\t\treturn " ++ toString b

def lower : Option (Gate × Nat) → Branch
  | none => .result 0
  | some (.plain,n) => .result n
  | some (.thor,n) => .choose .dialect n 0
  | some (.ranges,n) => .choose .disabledRange 0 n
  | some (.membership,n) => .choose .blockedIn 0 n

theorem lowerExact (c : Context) (action : Option (Gate × Nat)) :
    (lower action).run c = value c action := by
  rcases action with _|⟨g,n⟩
  · rfl
  cases g <;> simp [lower,Branch.run,Test.holds,value,Gate.enabled]
  · rfl
  · by_cases h : c.ranges = true <;> simp [h]
  · by_cases h : c.level < 0
    · cases c.allowIn <;> simp [h,Int.not_le.mpr h]
    · simp [h,Int.not_lt.mp h]

theorem emittedRank (c : Context) {p} (h : p ∈ labels) :
    (lower (byKey Prod.fst p.1)).run c = rank c p.2 :=
  (lowerExact _ _).trans (agreement c h)

def render (g : Group) :=
  cases (g.labels.map Prod.fst) ++ "\t\t" ++ (lower (some (g.gate,g.rank))).code ++ "\n"

inductive Stop where
  | rank | filter | delimiter | line

def Stop.holds (c : Context) (k : String) (n : Nat) : Stop → Bool
  | .rank => (lower (byKey Prod.fst k)).run c != n
  | .filter => k == "If" && c.filterAt == some c.level
  | .delimiter => c.stopIn && (k == "In" || k == "Not_In")
  | .line => (k == "If" || k == "When") && c.later && c.level ≤ 0

def Stop.code : Stop → String
  | .rank => "token_precedence(p, op.kind) != prec"
  | .filter => "op.kind == .If && p.comprehension_filter && p.expr_level == p.comprehension_level"
  | .delimiter => "stop_membership && (op.kind == .In || op.kind == .Not_In)"
  | .line => "(op.kind == .If || op.kind == .When) && p.prev_tok.pos.line < op.pos.line && p.expr_level <= 0"

def stops : List Stop := [.rank,.filter,.delimiter,.line]
def runGuards (c : Context) (k : String) (n : Nat) := !(stops.any (Stop.holds c k n))

theorem guardsExact (c : Context) (k : String) (n : Nat) :
    runGuards c k n = continues c k n := by
  simp only [runGuards,stops,List.any_cons,List.any_nil,Stop.holds,lowerExact,continues,guardKind,
    nativeRank,bne, Bool.or_false,Bool.not_or,Bool.not_not,Bool.and_assoc]


def precedenceOdin := codeHeader ++ "package thor_parser\n\nimport tokenizer \"../tokenizer\"\n\n" ++
  "token_precedence :: proc(p: ^Parser, kind: tokenizer.Token_Kind) -> int {\n\t#partial switch kind {\n" ++
  String.join (groups.map render) ++ "\t}\n\treturn 0\n}\n\n" ++
  "binary_continues :: #force_inline proc(p: ^Parser, op: tokenizer.Token, prec: int, stop_membership: bool) -> bool {\n" ++
  String.join (stops.map fun t => "\tif " ++ t.code ++ " { return false }\n") ++
  "\treturn true\n}\n"

inductive Semi where
  | preserve | insert | increment | clear

def Semi.run (thor prev : Bool) : Semi → Bool
  | .preserve => prev
  | .insert => true
  | .increment => !thor
  | .clear => false

def Semi.code : Semi → String
  | .preserve => "previous"
  | .insert => "true"
  | .increment => "!thor"
  | .clear => "false"

def semiCases : List (List String × Semi) :=
  [(["Invalid","Comment"],.preserve),(ends,.insert),(["Increment"],.increment)]

def emittedSemi (k : String) (thor prev : Bool) :=
  let action := (semiCases.find? (fun a => a.1.contains k)).map Prod.snd
  (action.getD .clear).run thor prev

theorem semiExact (k : String) (thor prev : Bool) :
    emittedSemi k thor prev = nextSemi k thor prev := by
  by_cases i : k = "Increment"
  · subst k
    rfl
  simp only [emittedSemi,semiCases,List.find?_cons,nextSemi,List.contains_cons,
    List.contains_nil,Bool.or_false,beq_iff_eq]
  by_cases skip : k = "Invalid" ∨ k = "Comment"
  · rcases skip with h|h <;> subst k <;> rfl
  simp only [not_or] at skip
  have f : (k == "Invalid") = false := by simp [skip.1]
  have g : (k == "Comment") = false := by simp [skip.2]
  have j : (k == "Increment") = false := by simp [i]
  simp only [f,g,j,i,Bool.or_false,ite_false,Bool.false_eq_true]
  cases h : ends.contains k <;> rfl

theorem nativeWords {p} (h : p ∈ keywords) (prev : Bool) (i : Nat) :
    emittedSemi p.1 true prev = terminal ⟨word p.2,i⟩ :=
  (semiExact _ _ _).trans (wordsAgree h prev i)

def semicolonOdin := codeHeader ++ "package thor_tokenizer\n\n" ++
  "next_semicolon :: #force_inline proc(kind: Token_Kind, thor, previous: bool) -> bool {\n" ++
  "\t#partial switch kind {\n" ++
  String.join (semiCases.map fun (ks,a) => cases ks ++ "\t\treturn " ++ a.code ++ "\n") ++
  "\t}\n\treturn " ++ Semi.clear.code ++ "\n}\n"

end ThorFrontParser
