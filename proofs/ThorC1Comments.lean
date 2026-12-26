import ThorC15Cursor

/- C1.5. Recover both delimiter actions from scan_comment. The tokenizer
   skips a rune at a time, the grammar a byte at a time. Prove that replacing
   a grammar block by the recovered loop resumes the *same* continuation,
   with the same byte offset and pending semicolon context. -/
namespace ThorC1Comments
open ThorC15Cursor ThorC15Read ThorFrontLex ThorInput
set_option maxRecDepth 75000
set_option maxHeartbeats 24000000

-- The two operands record whether the second rune of the delimiter is
-- consumed. Both values are executable, so the old overlapping opener is
-- distinguishable from the fixed implementation by its behavior.
abbrev Code := Bool × Bool

def consume (lines : List String) : Option (Bool × List String) := do
  let x::xs := lines | none
  if x == "\t\t\t\tadvance_rune(t)" then return (true,xs)
  return (false,lines)

def program (s : String) : Option Code := do
  let body := (lines s).dropWhile (· != "scan_comment :: proc(t: ^Tokenizer) -> string {")
  let "scan_comment :: proc(t: ^Tokenizer) -> string {"::
    "\toffset := t.offset-1"::
    "\t// The caller already consumed the first slash or hash. Leave the"::
    "\t// terminating newline for the normal semicolon decision."::
    "\tif t.ch == '/' || t.ch == '!' { // // and #!"::
    "\t\tadvance_rune(t)"::
    "\t\tfor t.ch != '\\n' && t.ch >= 0 {"::
    "\t\t\tadvance_rune(t)"::
    "\t\t}"::
    "\t} else {"::
    "\t\t// Consume both characters of each delimiter. The star of a"::
    "\t\t// nested opener cannot also start a closer."::
    "\t\tadvance_rune(t)"::
    "\t\tnest := 1"::
    "\t\tfor nest > 0 && t.ch >= 0 {"::
    "\t\t\tch := t.ch"::
    "\t\t\tadvance_rune(t)"::
    "\t\t\tif ch == '/' && t.ch == '*' {"::rest := body | none
  let (a, "\t\t\t\tnest += 1"::"\t\t\t} else if ch == '*' && t.ch == '/' {"::tail) ← consume rest | none
  let (b, "\t\t\t\tnest -= 1"::"\t\t\t}"::"\t\t}"::"\t\tif nest != 0 {"::
    "\t\t\terror(t, offset, \"comment not terminated\")"::"\t\t}"::"\t}"::""::
    "\tlit := t.src[offset : t.offset]"::""::
    "\t// NOTE(bill): Strip CR for line comments"::
    "\tfor len(lit) > 2 && lit[1] == '/' && lit[len(lit)-1] == '\\r' {"::
    "\t\tlit = lit[:len(lit)-1]"::"\t}"::""::"\treturn string(lit)"::"}"::_) ← consume tail | none
  let scan := (lines s).dropWhile (· != "scan :: proc(t: ^Tokenizer) -> Token {")
  let arm := (scan.takeWhile (· != "}")).dropWhile (· != "\t\tcase '/':")
  guard (arm.take 6 == ["\t\tcase '/':","\t\t\tkind = .Quo","\t\t\tswitch t.ch {",
    "\t\t\tcase '/', '*':","\t\t\t\tkind = .Comment","\t\t\t\tlit = scan_comment(t)"])
  return (a,b)

theorem decoded : program source = some (true,true) := by decide +kernel

-- Only ASCII can carry delimiters. Every intervening continuation byte
-- of a multibyte rune is invisible to the byte grammar in comment mode.
theorem wide (b : Nat) (bs : Raw) (hi : 128 ≤ b) :
    128 ≤ (firstByte b bs).1 ∧ ∀ x ∈ bs.take ((firstByte b bs).2-1), 128 ≤ x := by
  simp only [firstByte,ite_eq_right (Nat.not_lt.mpr hi)]
  repeat' split
  all_goals
    simp only [cont,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at *
    simp <;> omega

theorem asciiTest (b bs n) (small : n < 128) :
    ((firstByte b bs).1 == n) = (b == n) := by
  by_cases h : b < 128
  · simp [firstByte,h]
  · have l := (wide b bs (by omega)).1
    apply Bool.eq_iff_iff.mpr; simp; omega

def atHead (raw : Raw) (c : Nat) := (distance raw 0).1 == c

theorem headTest (raw : Raw) (c : Nat) (small : c < 128) (nz : c ≠ 0) :
    atHead raw c = (raw.head? == some c) := by
  cases raw with
  | nil => simp [atHead,distance,Ne.symm nz]
  | cons b bs => simp [atHead,distance,asciiTest b bs c small]

-- The scanner counts open delimiters starting at one. The grammar
-- stores the number *inside* the outermost block, starting at zero.
-- This projection discards the suffix on NUL, as the grammar does.
-- Decoding diagnostics are accounted for by the cursor independently.
abbrev Resume := Nat × Raw

def run (code : Code) : Nat → Raw → Nat → Nat → Option Resume
  | 0,_,_,_ | _,[],_,_ => none
  | fuel+1,b::bs,pos,nest =>
    let r := firstByte b bs
    let more := bs.drop (r.2-1)
    if r.1 == 0 then none
    else if r.1 == 47 && atHead more 42 then
      if code.1 then run code fuel more.tail (pos+r.2+1) (nest+1)
      else run code fuel more (pos+r.2) (nest+1)
    else if r.1 == 42 && atHead more 47 then
      let rest := if code.2 then more.tail else more
      let stop := if code.2 then pos+r.2+1 else pos+r.2
      if nest == 1 then some (stop,rest)
      else run code fuel rest stop (nest-1)
    else run code fuel more (pos+r.2) nest

theorem skipHigh (xs ys : Raw) (pos d ts) (hi : ∀ x ∈ xs, 128 ≤ x) :
    lex (xs ++ ys) pos [] ts (.block d) =
      lex ys (pos + xs.length) [] ts (.block d) := by
  induction xs generalizing pos with
  | nil => simp
  | cons b bs ih =>
    have big := hi b (by simp)
    rw [List.cons_append,lex.eq_8 _ _ _ _ _ _ (by intros; omega) (by intros; omega)]
    rw [ite_eq_right (by simp; omega),ih _ (fun _ h => hi _ (by simp [h]))]
    simp [Nat.add_left_comm,Nat.add_comm]

def resume (ts : Tokens) (p : Resume) := lex p.2 p.1 [] ts .code

theorem block (fuel : Nat) (raw : Raw) (pos d ts) (enough : raw.length ≤ fuel) :
    run (true,true) fuel raw pos (d+1) >>= resume ts =
      lex raw pos [] ts (.block d) := by
  induction fuel generalizing raw pos d with
  | zero =>
    have e : raw = [] := by simpa using enough
    simp [e,run,lex]
  | succ n ih =>
    cases raw with
    | nil => simp [run,lex]
    | cons b bs =>
      simp only [List.length_cons] at enough
      by_cases hi : 128 ≤ b
      · obtain ⟨big,tail⟩ := wide b bs hi
        have width := byteBounds b bs
        let k := (firstByte b bs).2 - 1
        have size : (bs.take k).length = k := by rw [List.length_take]; omega
        rw [run,lex.eq_8 _ _ _ _ _ _ (by intros; omega) (by intros; omega)]
        simp only [show (firstByte b bs).1 ≠ 0 by omega,show (firstByte b bs).1 ≠ 47 by omega,
          show (firstByte b bs).1 ≠ 42 by omega,show b ≠ 0 by omega,beq_iff_eq,
          Bool.and_eq_true,false_and,ite_false]
        rw [ih _ _ _ (by rw [List.length_drop]; omega)]
        have moved := skipHigh (bs.take k) (bs.drop k) (pos+1) d ts tail
        rw [List.take_append_drop,size,show pos+1+k = pos+(firstByte b bs).2 by omega] at moved
        exact moved.symm
      · have sm : b < 128 := by omega
        have byte : firstByte b bs = (b,1) := by simp [firstByte,sm]
        rw [run]
        simp only [byte,Nat.sub_self,List.drop_zero,headTest _ 42 (by decide) (by decide),
          headTest _ 47 (by decide) (by decide),Bool.and_eq_true,beq_iff_eq]
        by_cases op : b = 47 ∧ bs.head? = some 42
        · obtain ⟨rfl,h⟩ := op
          obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp h
          rw [lex.eq_6]
          simpa using ih rest (pos+2) (d+1) (by simp at enough; omega)
        by_cases cl : b = 42 ∧ bs.head? = some 47
        · obtain ⟨rfl,h⟩ := cl
          obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp h
          rw [lex.eq_7]
          cases d with
          | zero => simp [resume]
          | succ j => simpa using ih rest (pos+2) j (by simp at enough; omega)
        rw [lex.eq_8 _ _ _ _ _ _ (by rintro cs rfl rfl; simp at op) (by rintro cs rfl rfl; simp at cl)]
        by_cases z : b = 0
        · simp [z]
        · simp [op,cl,z,ih bs (pos+1) d (by omega)]

end ThorC1Comments
