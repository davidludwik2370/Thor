import ThorC1Position

/- C1.5. Start from file bytes. Account for the initial BOM, a leading
   line or block comment, and the newline with no pending semicolon.
   The continuation is the existing grammar, not a native parsing claim. -/
namespace ThorC1Leading
open ThorC15Cursor ThorC15Read ThorC1Comments ThorFrontLex ThorInput
set_option maxRecDepth 90000
set_option maxHeartbeats 32000000

def readInit (s : String) : Option Bool := do
  let src := lines s
  let body := (src.dropWhile (· != "init :: proc(t: ^Tokenizer, src: string, path: string, err: Error_Handler = default_error_handler) {")).tail
  let "\tt.src = src"::"\tt.err = err"::"\tt.ch = ' '"::"\tt.offset = 0"::"\tt.read_offset = 0"::
    "\tt.line_offset = 0"::"\tt.line_count = len(src) > 0 ? 1 : 0"::"\tt.insert_semicolon = false"::
    "\tt.error_count = 0"::"\tt.path = path"::""::
    "\tif !intrinsics.atomic_load(&_global_keyword_lut_initialized) {"::
    "\t\t_global_keyword_spin_lock()"::"\t\tif !intrinsics.atomic_load(&_global_keyword_lut_initialized) {"::
    "\t\t\tok := keyword_lut_init(&global_keyword_lut)"::
    "\t\t\tintrinsics.atomic_store(&_global_keyword_lut_initialized, ok)"::"\t\t}"::
    "\t\t_global_keyword_spin_unlock()"::"\t}"::""::"\tadvance_rune(t)"::cond::
    "\t\tadvance_rune(t)"::"\t}"::"}"::_ := body | none
  let scan := src.dropWhile (· != "scan :: proc(t: ^Tokenizer) -> Token {")
  guard (scan.take 2 == ["scan :: proc(t: ^Tokenizer) -> Token {","\tskip_whitespace(t)"])
  let hash := (scan.takeWhile (· != "}")).dropWhile (· != "\t\tcase '#':")
  guard (hash.take 5 == ["\t\tcase '#':","\t\t\tkind = .Hash","\t\t\tif t.ch == '!' {",
    "\t\t\t\tkind = .Comment","\t\t\t\tlit = scan_comment(t)"])
  let ws := (src.dropWhile (· != "skip_whitespace :: proc(t: ^Tokenizer) {")).takeWhile (· != "}")
  guard (ws == ["skip_whitespace :: proc(t: ^Tokenizer) {","\tif t.insert_semicolon {",
    "\t\tfor {","\t\t\tswitch t.ch {","\t\t\tcase ' ', '\\t', '\\r':","\t\t\t\tadvance_rune(t)",
    "\t\t\tcase:","\t\t\t\treturn","\t\t\t}","\t\t}","\t} else {","\t\tfor {","\t\t\tswitch t.ch {",
    "\t\t\tcase ' ', '\\t', '\\r', '\\n':","\t\t\t\tadvance_rune(t)","\t\t\tcase:","\t\t\t\treturn",
    "\t\t\t}","\t\t}","\t}"])
  if cond == "\tif t.ch == utf8.RUNE_BOM {" then return true
  guard (cond == "\tif false {")
  return false

theorem decoded : readInit source = some true := by decide +kernel

theorem bom (b bs) :
    (firstByte b bs).1 = 65279 ↔ ∃ tail, b::bs = 239::187::191::tail := by
  simp only [firstByte]
  repeat' split
  all_goals
    simp only [cont,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at *
    simp <;> try omega
  intro _ x e
  have short : ∀ y z tail, bs = y :: z :: tail → False := by assumption
  exact short 187 191 x e

def init (skip : Bool) (raw : Raw) : Nat :=
  if skip && (distance raw 0).1 == 65279 then (distance raw 0).2 else 0

def start : Raw → Nat
  | 239::187::191::_ => 3
  | _ => 0

theorem initial (raw : Raw) : init true raw = start raw := by
  cases raw with
  | nil => rfl
  | cons b bs =>
    by_cases h : ∃ tail, b::bs = 239::187::191::tail
    · obtain ⟨_,eq⟩ := h
      cases eq; rfl
    · have miss := mt (bom b bs).mp h
      rw [start.eq_2 _ (by exact fun tail eq => h ⟨tail,eq⟩)]
      simp [init,distance,miss]

def actions (raw : Raw) : List Action :=
  if init true raw == 0 then [none] else [none,none]

theorem initialized (raw : Raw) :
    FromBytes raw (actions raw) ∧
    (replay installed 0 raw (actions raw)).1 =
      if start raw = 0 then [distance raw 0] else [distance raw 0,distance (raw.drop 3) 0] := by
  refine ⟨fromBytes _ _,?_⟩
  rw [actions,initial]
  cases raw with
  | nil => rfl
  | cons b bs =>
    by_cases h : ∃ tail, b::bs = 239::187::191::tail
    · obtain ⟨_,eq⟩ := h
      cases eq
      rename_i rest
      cases rest <;> rfl
    · rw [start.eq_2 _ (by exact fun tail eq => h ⟨tail,eq⟩)]
      simp [replay,distance]

-- Consume the LF here because the next scan skips it when there has
-- been no preceding token. Do not use for a comment following a token.
def toLine : Nat → Raw → Nat → Option Resume
  | _, [], pos => some (pos,[])
  | 0, _::_, _ => none
  | fuel+1,b::bs,pos =>
    let r := firstByte b bs
    if r.1 == 0 then none
    else if r.1 == 10 then some (pos+1,bs)
    else toLine fuel (bs.drop (r.2-1)) (pos+r.2)

theorem lineHigh (xs ys : Raw) (pos) (hi : ∀ x ∈ xs, 128 ≤ x) :
    lex (xs ++ ys) pos [] [] .comment =
      lex ys (pos + xs.length) [] [] .comment := by
  induction xs generalizing pos with
  | nil => simp
  | cons b bs ih =>
    have big := hi b (by simp)
    rw [List.cons_append,lex.eq_5 _ _ _ _ _ (by omega)]
    rw [ite_eq_right (by simp; omega),ih _ (fun _ h => hi _ (by simp [h]))]
    simp [Nat.add_left_comm,Nat.add_comm]

theorem comment (fuel : Nat) (raw : Raw) (pos) (enough : raw.length ≤ fuel) :
    toLine fuel raw pos >>= resume [] = lex raw pos [] [] .comment := by
  induction fuel generalizing raw pos with
  | zero =>
    have e : raw = [] := by simpa using enough
    subst raw; rfl
  | succ n ih =>
    cases raw with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons] at enough
      by_cases hi : 128 ≤ b
      · obtain ⟨big,tail⟩ := wide b bs hi
        have width := byteBounds b bs
        let k := (firstByte b bs).2 - 1
        have size : (bs.take k).length = k := by rw [List.length_take]; omega
        rw [toLine,lex.eq_5 _ _ _ _ _ (by omega)]
        simp only [show (firstByte b bs).1 ≠ 0 by omega,show (firstByte b bs).1 ≠ 10 by omega,
          show b ≠ 0 by omega,beq_iff_eq,ite_false]
        rw [ih _ _ (by rw [List.length_drop]; omega)]
        have moved := lineHigh (bs.take k) (bs.drop k) (pos+1) tail
        rw [List.take_append_drop,size,show pos+1+k = pos+(firstByte b bs).2 by omega] at moved
        exact moved.symm
      · have byte : firstByte b bs = (b,1) := by simp [firstByte,show b < 128 by omega]
        by_cases lf : b = 10
        · subst b; rfl
        rw [toLine,lex.eq_5 _ _ _ _ _ lf]
        by_cases z : b = 0
        · rw [byte]; simp [z]
        · simp [byte,lf,z,ih bs (pos+1) (by omega)]

-- Keep offsets in the original buffer, including any skipped bytes.
def first (code : Code) (p : Nat) : Raw → Option Resume
  | 47::42::tail => ThorC1Comments.run code tail.length tail (p+2) 1
  | 47::47::tail | 35::33::tail => toLine tail.length tail (p+2)
  | bs => some (p,bs)

def reference (p : Nat) : Raw → Option Tokens
  | 35::33::tail => lex tail (p+2) [] [] .comment
  | bs => lex bs p [] [] .code

theorem continued (p : Nat) (bs : Raw) :
    first (true,true) p bs >>= resume [] = reference p bs := by
  unfold first
  split
  · rw [block _ _ _ 0 _ (by omega)]
    rw [reference.eq_2 _ _ (by simp),lex.eq_12]; rfl
  · rw [comment _ _ _ (by omega)]
    rw [reference.eq_2 _ _ (by simp),lex.eq_11]; rfl
  · rw [comment _ _ _ (by omega)]; rfl
  · next rest _ _ h => rw [reference.eq_2 _ _ h]; rfl

def scan (s : String) (raw : Raw) : Option Tokens := do
  let skip ← readInit s
  let delimiters ← program s
  let pos := init skip raw
  resume [] (← first delimiters pos (raw.drop pos))

theorem scanned (raw : Raw) :
    scan source raw = reference (start raw) (raw.drop (start raw)) := by
  simp only [scan,decoded,ThorC1Comments.decoded]
  change (first (true,true) (init true raw) (raw.drop (init true raw)) >>= resume []) = _
  rw [initial,continued]

end ThorC1Leading
