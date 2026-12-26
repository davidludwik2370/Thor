import ThorC15Escape

/- The input is the sequence returned by the SDK decoder, with positive
   byte widths. Observe read answers and diagnostic byte positions. A peek
   can inspect any distance. Only advancement may publish an error.
   The second part derives this stream from bytes under the SDK contract. -/
namespace ThorC15Cursor
open ThorC15Read
set_option maxHeartbeats 20000000
set_option maxRecDepth 70000

abbrev Rune := Nat × Nat
abbrev Messages := String × String × String
abbrev Diagnostic := Nat × String
abbrev Action := Option Nat

def source := ThorC15Escape.source

def read (s : String) : Option Messages := do
  let block := (lines s).dropWhile (· != "read_rune :: proc (t: ^Tokenizer, offset := 0) -> (rune, int) {")
  guard (block.take 25 == [
    "read_rune :: proc (t: ^Tokenizer, offset := 0) -> (rune, int) {",
    "\tbyte_offset := 0",
    "\tfor i := 0 ; i <= offset; i += 1 {",
    "\t\tif t.read_offset + byte_offset >= len(t.src) {",
    "\t\t\treturn 0, 0",
    "\t\t}",
    "\t\tr, w := rune(t.src[t.read_offset + byte_offset]), 1",
    "\t\tif r >= utf8.RUNE_SELF {",
    "\t\t\tr, w = utf8.decode_rune_in_string(t.src[t.read_offset+byte_offset:])",
    "\t\t}",
    "\t\tif i == offset {",
    "\t\t\treturn r,w",
    "\t\t}",
    "\t\tbyte_offset += w",
    "\t}",
    "\treturn 0, 0",
    "}",
    "",
    "advance_rune :: proc(t: ^Tokenizer) {",
    "\tif t.read_offset < len(t.src) {",
    "\t\tt.offset = t.read_offset",
    "\t\tif t.ch == '\\n' {",
    "\t\t\tt.line_offset = t.offset",
    "\t\t\tt.line_count += 1",
    "\t\t}"])
  let [
    "\t\tr, w := read_rune(t)",
    "\t\tswitch {",
    "\t\tcase r == 0:",
    nul,
    "\t\tcase r == utf8.RUNE_ERROR && w == 1:",
    encoding,
    "\t\tcase r == utf8.RUNE_BOM && t.offset > 0:",
    bom,
    "\t\t}",
    "\t\tt.read_offset += w",
    "\t\tt.ch = r",
    "\t} else {",
    "\t\tt.offset = len(t.src)",
    "\t\tif t.ch == '\\n' {",
    "\t\t\tt.line_offset = t.offset",
    "\t\t\tt.line_count += 1",
    "\t\t}",
    "\t\tt.ch = -1",
    "\t}",
    "}",
    "",
    "peek_rune :: proc(t: ^Tokenizer, offset := 0) -> rune {",
    "\tr, _ := read_rune(t, offset)",
    "\treturn r",
    "}"] := (block.drop 25).take 25 | none
  let message := strip "\t\t\terror(t, t.offset, \"" "\")"
  return (← message nul,← message encoding,← message bom)

def installed : Messages := ("illegal character NUL","illegal UTF-8 encoding","illegal byte order mark")
theorem decoded : read source = some installed := by decide +kernel

def peek : List Rune → Nat → Rune
  | [], _ => (0,0)
  | r::_, 0 => r
  | _::xs, i+1 => peek xs i

theorem peekAt (xs i) : peek xs i = (xs[i]?).getD (0,0) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [peek,ih]

def issue (m : Messages) (pos : Nat) (r : Rune) : Option String :=
  if r.1 == 0 then some m.1
  else if r.1 == 65533 && r.2 == 1 then some m.2.1
  else if r.1 == 65279 && pos > 0 then some m.2.2
  else none

-- Each action returns the rune observed. None consumes one, some k
-- looks ahead k runes without committing. Repeated EOF is observable.
def run (m : Messages) : Nat → List Rune → List Action → List Rune × List Diagnostic
  | _, _, [] => ([],[])
  | pos, xs, some i::as =>
    let rest := run m pos xs as
    (peek xs i :: rest.1,rest.2)
  | pos, [], none::as =>
    let rest := run m pos [] as
    ((0,0) :: rest.1,rest.2)
  | pos, r::xs, none::as =>
    let rest := run m (pos+r.2) xs as
    (r::rest.1,match issue m pos r with
      | none => rest.2
      | some message => (pos,message) :: rest.2)

def report (pos : Nat) (r : Rune) : List Diagnostic :=
  match r with
  | (0,_) => [(pos,"illegal character NUL")]
  | (65533,1) => [(pos,"illegal UTF-8 encoding")]
  | (65279,_) => if pos = 0 then [] else [(pos,"illegal byte order mark")]
  | _ => []

def expected : Nat → List Rune → List Diagnostic
  | _, [] => []
  | pos, r::xs => report pos r ++ expected (pos+r.2) xs

theorem emits (pos r rest) :
    (match issue installed pos r with
      | none => rest
      | some message => (pos,message) :: rest) = report pos r ++ rest := by
  obtain ⟨c,w⟩ := r
  by_cases zero : c = 0
  · subst c; rfl
  by_cases replacement : c = 65533
  · subst c
    by_cases single : w = 1 <;> simp [issue,installed,report,single]
  by_cases bom : c = 65279
  · subst c
    cases pos <;> simp [issue,installed,report]
  simp [issue,report,bom,replacement,zero]

theorem observations (as : List Action) (pos xs) :
    (run installed pos xs as).2 = expected pos (xs.take (as.count none)) := by
  induction as generalizing pos xs with
  | nil => simp [run,expected]
  | cons a as ih =>
    cases a with
    | some => simp [run,ih]
    | none =>
      cases xs with
      | nil => simp [run,ih,expected]
      | cons r xs => simp only [run,emits,ih]; simp [expected]

def Strict (pos : Nat) : List Diagnostic → Prop
  | [] => True
  | d::ds => pos ≤ d.1 ∧ Strict (d.1+1) ds

theorem ordered (xs : List Rune) (pos) (width : ∀ r ∈ xs, 0 < r.2) :
    Strict pos (expected pos xs) := by
  induction xs generalizing pos with
  | nil => trivial
  | cons r xs ih =>
    have positive := width r (by simp)
    have later := ih (pos+r.2) (fun d mem => width d (by simp [mem]))
    rw [expected,← emits]
    cases tail : expected (pos+r.2) xs <;> rw [tail] at later <;>
      cases issue installed pos r <;> simp [Strict] at later ⊢ <;> grind

theorem correspondence (pos) (xs : List Rune) (as) (width : ∀ r ∈ xs, 0 < r.2) :
    ∃ m, read source = some m ∧
      (∀ i, (run m pos xs (some i::as)).1.head? = some ((xs[i]?).getD (0,0))) ∧
      (run m pos xs as).2 = expected pos (xs.take (as.count none)) ∧
      Strict pos (run m pos xs as).2 := by
  refine ⟨installed,decoded,fun i => ?_,observations ..,?_⟩
  · simp [run,peekAt]
  · rw [observations]
    exact ordered _ _ fun r mem => width r (List.mem_of_mem_take mem)

/- Model the SDK contract on nonempty byte suffixes. Invalid prefixes,
   including overlong encodings, consume just the lead byte. An encoded
   U+FFFD has width three. At EOF read_rune returns the sentinel (0,0). -/
abbrev Raw := List Nat
def cont (b : Nat) : Bool := 128 ≤ b && b < 192

def firstByte (b : Nat) (bs : Raw) : Rune :=
  if b < 128 then (b,1)
  else if 194 ≤ b && b < 224 then
    match bs with
    | y::_ => if cont y then ((b-192)*64+(y-128),2) else (65533,1)
    | _ => (65533,1)
  else if 224 ≤ b && b < 240 then
    match bs with
    | y::z::_ =>
      if cont y && cont z && (b != 224 || 160 ≤ y) && (b != 237 || y < 160)
      then ((b-224)*4096+(y-128)*64+(z-128),3)
      else (65533,1)
    | _ => (65533,1)
  else if 240 ≤ b && b ≤ 244 then
    match bs with
    | y::z::w::_ =>
      if cont y && cont z && cont w && (b != 240 || 144 ≤ y) && (b != 244 || y < 144)
      then ((b-240)*262144+(y-128)*4096+(z-128)*64+(w-128),4)
      else (65533,1)
    | _ => (65533,1)
  else (65533,1)

theorem byteBounds (b bs) :
    let r := firstByte b bs
    0 < r.2 ∧ r.2 ≤ bs.length + 1 ∧ r.2 ≤ 4 ∧ r.1 ≤ 1114111 ∧
      (r.1 < 55296 ∨ 57343 < r.1) ∧ (r.1 = 10 ↔ b = 10) := by
  simp only [firstByte]
  repeat' split
  all_goals
    simp only [List.length_cons,cont,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at *
    first | omega | (simp; omega)

def collect : Nat → Raw → List Rune
  | 0, _ | _, [] => []
  | fuel+1, b::bs =>
    let r := firstByte b bs
    r :: collect fuel (bs.drop (r.2-1))

def distance : Raw → Nat → Rune
  | [], _ => (0,0)
  | b::bs, 0 => firstByte b bs
  | b::bs, i+1 =>
    let r := firstByte b bs
    distance (bs.drop (r.2-1)) i

def replay (m : Messages) : Nat → Raw → List Action → List Rune × List Diagnostic
  | _, _, [] => ([],[])
  | pos, raw, some i::as =>
    let rest := replay m pos raw as
    (distance raw i :: rest.1,rest.2)
  | pos, [], none::as =>
    let rest := replay m pos [] as
    ((0,0)::rest.1,rest.2)
  | pos, b::bs, none::as =>
    let r := firstByte b bs
    let rest := replay m (pos+r.2) (bs.drop (r.2-1)) as
    (r::rest.1,match issue m pos r with
      | none => rest.2
      | some message => (pos,message) :: rest.2)

theorem bounds (fuel : Nat) (raw : Raw) (ok : raw.length ≤ fuel) :
    let rs := collect fuel raw
    (rs.map Prod.snd).sum = raw.length ∧
    ∀ r ∈ rs, 0 < r.2 ∧ r.2 ≤ 4 ∧ r.1 ≤ 1114111 ∧ (r.1 < 55296 ∨ 57343 < r.1) := by
  induction fuel generalizing raw with
  | zero =>
    have e : raw = [] := by simpa using ok
    simp [e,collect]
  | succ n ih =>
    cases raw with
    | nil => simp [collect]
    | cons b bs =>
      simp only [List.length_cons] at ok
      let r := firstByte b bs
      obtain ⟨pos,size,cap,mx,valid,_⟩ := byteBounds b bs
      obtain ⟨width,rest⟩ := ih (bs.drop (r.2-1)) (by simp; omega)
      simp only [List.length_drop,r] at width
      simp only [collect,List.map_cons,List.sum_cons,List.length_cons,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro x (rfl|h)
      · exact ⟨pos,cap,mx,valid⟩
      · exact rest _ h

theorem distanceExact (i : Nat) (raw : Raw) (fuel : Nat) (ok : raw.length ≤ fuel) :
    distance raw i = peek (collect fuel raw) i := by
  induction i generalizing raw fuel with
  | zero =>
    cases raw <;> cases fuel <;> simp_all [collect,distance,peek]
  | succ i ih =>
    cases raw with
    | nil => cases fuel <;> simp [collect,distance,peek]
    | cons b bs =>
      cases fuel with
      | zero => simp at ok
      | succ n =>
        simp only [distance,collect,peek]
        apply ih
        simp only [List.length_drop]
        simp at ok
        omega

theorem replayExact (m : Messages) (as : List Action) (raw : Raw) (fuel pos : Nat)
    (ok : raw.length ≤ fuel) :
    replay m pos raw as = run m pos (collect fuel raw) as := by
  induction as generalizing raw fuel pos with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | some i => simp only [replay,run,distanceExact i raw fuel ok,ih raw fuel pos ok]
    | none =>
      cases raw with
      | nil =>
        have empty : collect fuel [] = [] := by cases fuel <;> rfl
        have eq := ih [] fuel pos ok
        rw [empty] at eq
        simp only [empty,replay,run,eq]
      | cons b bs =>
        cases fuel with
        | zero => simp at ok
        | succ n =>
          have next : (bs.drop ((firstByte b bs).2-1)).length ≤ n := by
            simp at ok
            rw [List.length_drop]
            omega
          simp only [replay,collect,run,ih _ n _ next]

def FromBytes (raw : Raw) (as : List Action) : Prop :=
  let rs := collect raw.length raw
  (rs.map Prod.snd).sum = raw.length ∧
  (∀ r ∈ rs, 0 < r.2 ∧ r.2 ≤ 4 ∧ r.1 ≤ 1114111 ∧ (r.1 < 55296 ∨ 57343 < r.1)) ∧
  ∃ m, read source = some m ∧ replay m 0 raw as = run m 0 rs as ∧
    (replay m 0 raw as).2 = expected 0 (rs.take (as.count none)) ∧ Strict 0 (replay m 0 raw as).2

theorem fromBytes (raw as) : FromBytes raw as := by
  obtain ⟨size,valid⟩ := bounds raw.length raw (Nat.le_refl _)
  obtain ⟨m,ok,_,eq,strict⟩ := correspondence 0 (collect raw.length raw) as
    (fun r mem => (valid r mem).1)
  refine ⟨size,valid,m,ok,?_⟩
  rw [replayExact m as raw raw.length 0 (Nat.le_refl _)]
  exact ⟨rfl,eq,strict⟩

-- A token that falls through scan has already advanced once. A valid
-- U+FFFD still needs a diagnostic. A one-byte replacement already had one.
def readDefault (s : String) : Bool :=
  let rows := lines s
  let start := rows.dropWhile (· != "scan :: proc(t: ^Tokenizer) -> Token {")
  let body := start.takeWhile (· != "}")
  (body.drop 1).take 9 == ["\tskip_whitespace(t)", "", "\toffset := t.offset", "",
    "\tkind: Token_Kind","\tlit: string","\tpos := offset_to_pos(t, offset)", "",
    "\tswitch ch := t.ch; true {"] &&
  (body.dropWhile (· != "\tcase:")).take 3 == ["\tcase:", "\t\tadvance_rune(t)", "\t\tswitch ch {"] &&
  (body.reverse.take 16).reverse.take 7 == [
    "\t\tcase:",
    "\t\t\tif ch != 0 && ch != utf8.RUNE_BOM && !(ch == utf8.RUNE_ERROR && t.offset-offset == 1) {",
    "\t\t\t\terror(t, offset, \"illegal character '%r': %d\", ch, ch)",
    "\t\t\t}",
    "\t\t\tkind = .Invalid",
    "\t\t}",
    "\t}"]

theorem recovered : readDefault source = true := by decide +kernel

def unexpected (pos next c : Nat) : List Nat :=
  if c != 0 && c != 65279 && !(c == 65533 && next-pos == 1) then [pos] else []

theorem exactlyOne (pos : Nat) (r : Rune) (seen : r.1 = 65279 → 0 < pos) :
    (report pos r).map Prod.fst ++ unexpected pos (pos+r.2) r.1 = [pos] := by
  obtain ⟨c,w⟩ := r
  simp only at seen
  by_cases nul : c = 0
  · subst c; simp [report,unexpected]
  by_cases mark : c = 65279
  · subst c; simp [report,unexpected,Nat.ne_of_gt (seen rfl)]
  by_cases rep : c = 65533
  · subst c; by_cases single : w = 1 <;> simp [report,unexpected,single]
  simp [report,unexpected,nul,mark,rep]

end ThorC15Cursor

