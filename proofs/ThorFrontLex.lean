import ThorTokens
import ThorFrontAlphabet

/- A packet reader deals in byte offsets. Decode complete tokens only, without
   normalizing the spelling or interpreting the contents of a string as source.
   The assignment, package and scalar readers share this scanner before joining operators. -/
namespace ThorFrontLex
open ThorInput ThorFrontBytes

def ascii (xs : Bytes) := xs.all (· < 128)
def decode (xs : Bytes) : Option String :=
  if ascii xs then some (String.ofList (xs.map Char.ofNat))
  else String.fromUTF8? ⟨(xs.map Nat.toUInt8).toArray⟩

-- The table represents the SDK alphabet for this release. The proof of
-- the lookup algorithm is independent of the origin of those intervals.
open ThorFrontAlphabet

def lookup (c : Nat) : Tree → Nat
  | .empty => 0
  | .node lo hi k left right =>
    if c < lo then lookup c left else if c > hi then lookup c right else k

def ordered : Tree → Nat → Nat → Bool
  | .empty,_,_ => true
  | .node lo hi k left right,low,high =>
    low ≤ lo && lo ≤ hi && hi < high && (k == 1 || k == 2) &&
    ordered left low lo && ordered right (hi+1) high

def memberOf (c k : Nat) : Tree → Prop
  | .empty => False
  | .node lo hi n l r => (lo ≤ c ∧ c ≤ hi ∧ n = k) ∨ memberOf c k l ∨ memberOf c k r

theorem bounded {t lo hi c k} (h : ordered t lo hi = true) (found : memberOf c k t) :
    lo ≤ c ∧ c < hi ∧ (k = 1 ∨ k = 2) ∧ lookup c t = k := by
  induction t generalizing lo hi with
  | empty => contradiction
  | node a b n left right ihl ihr =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨low,mid⟩,high⟩,kind⟩,hl⟩,hr⟩ := h
    rw [lookup]
    rcases found with ⟨start,stop,rfl⟩ | l | r
    · split <;> first | omega | (split <;> omega)
    · obtain ⟨st,en,hk,hv⟩ := ihl hl l
      split <;> first | omega | (split <;> omega)
    · obtain ⟨st,en,hk,hv⟩ := ihr hr r
      split <;> first | omega | (split <;> omega)

theorem present {c k t} (h : lookup c t = k) (real : k ≠ 0) : memberOf c k t := by
  induction t with
  | empty => exact False.elim (real h.symm)
  | node a b n l r ihl ihr =>
    rw [lookup] at h
    rw [memberOf]
    split at h
    · exact .inr (.inl (ihl h))
    split at h
    · exact .inr (.inr (ihr h))
    exact .inl ⟨by omega, by omega, h⟩

set_option maxHeartbeats 3000000 in
theorem ranges : ordered table 0 0x110000 = true := by decide +kernel

theorem classification {c k} (real : k ≠ 0) :
    lookup c table = k ↔ memberOf c k table :=
  ⟨fun h => present h real, fun h => (bounded ranges h).2.2.2⟩

def name (xs : Bytes) : Bool :=
  if ascii xs then xs.head?.any letter && xs.all part
  else match decode xs with
    | none => false
    | some s => s.toList.head?.any (fun c => lookup c.toNat table == 1) &&
      s.toList.all (fun c => lookup c.toNat table != 0) &&
      s.toUTF8.data.toList.map UInt8.toNat == xs

theorem encoded {xs} (h : name xs = true) (wide : ascii xs = false) :
    ∃ s, decode xs = some s ∧ s.toUTF8.data.toList.map UInt8.toNat = xs := by
  unfold name at h
  simp only [wide, Bool.false_eq_true, ite_false] at h
  cases hd : decode xs with
  | none => simp [hd] at h
  | some s =>
    simp only [hd, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨s,rfl,h.2⟩

def hex (c : Nat) : Nat :=
  if digit c then c-48 else if 65 ≤ c && c ≤ 70 then c-55
  else if 97 ≤ c && c ≤ 102 then c-87 else 16

-- Join decimal points and the sign of an exponent at scan time. A dot
-- belonging to '..', '..<' or '..=' cannot start a floating point token.
def based : Bytes → Option Nat
  | c::b::_ => if c != 48 then none
    else if b == 98 then some 2 else if b == 111 then some 8
    else if b == 100 then some 10 else if b == 122 then some 12
    else if b == 120 || b == 104 then some 16 else none
  | _ => none

def extension (c : Nat) (cs rev : Bytes) (p : Nat) (ts : Tokens) : Bool :=
  if c == 46 then
    cs.head? != some 46 &&
    (if rev.isEmpty then cs.head?.any digit &&
      !ts.head?.any (fun prev => prev.pos + 1 == p && prev.text == [46])
     else rev.reverse.head?.any digit && !rev.contains 46 &&
       (based rev.reverse).isNone && !rev.any (fun b => [69,101,105,106,107].contains b))
  else (c == 43 || c == 45) && rev.head?.any (fun b => b == 69 || b == 101) &&
    rev.reverse.head?.any (fun b => digit b || b == 46) && (based rev.reverse).isNone

theorem rangeBoundary (cs w p ts) : extension 46 (46::cs) w p ts = false := by
  simp [extension]

theorem rangeTail (cs p ts) : extension 46 cs [] (p+1) (⟨[46],p⟩::ts) = false := by
  simp [extension]

def decimalDigit (c : Nat) := digit c || c == 95

def exponent (floating : Bool) : Bytes → Option String
  | [] => some (if floating then "float" else "integer")
  | [105] | [106] | [107] => some "imaginary"
  | e::cs => do
    guard (e == 69 || e == 101)
    let digits := if cs.head?.any (fun c => c == 43 || c == 45) then cs.tail else cs
    guard (digits.head?.any digit)
    match digits.dropWhile decimalDigit with
    | [] => return "float"
    | [105] | [106] | [107] => return "imaginary"
    | _ => none

def number (xs : Bytes) : Option String := do
  if let some base := based xs then
    let ds := (xs.drop 2).takeWhile (fun c => hex c < base || c == 95)
    let width := (ds.filter (· != 95)).length
    guard (width != 0)
    let bits := xs[1]? == some 104
    guard (!bits || [4,8,16].contains width)
    return ← exponent bits (xs.drop (2+ds.length))
  guard (xs.head?.any digit || (xs.head? == some 46 && xs[1]?.any digit))
  match xs.dropWhile decimalDigit with
  | 46::tail => exponent true (tail.dropWhile decimalDigit)
  | rest => exponent false rest

theorem decimalTail {digits : Bytes} (all : ∀ c ∈ digits, decimalDigit c = true)
    (rest : Bytes) :
    (digits ++ rest).dropWhile decimalDigit = rest.dropWhile decimalDigit := by
  induction digits with
  | nil => rfl
  | cons x xs ih =>
    have ok := all x List.mem_cons_self
    simpa [List.dropWhile,ok] using ih (fun c h => all c (List.mem_cons_of_mem _ h))

theorem fractional {c cs ds} (first : digit c = true)
    (before : ∀ x ∈ cs, decimalDigit x = true)
    (after : ∀ x ∈ ds, decimalDigit x = true) :
    number (c::(cs ++ 46::ds)) = some "float" := by
  have h : based (c::(cs ++ 46::ds)) = none := by
    cases cs with
    | nil => simp [based]
    | cons x xs =>
      have ok := before x List.mem_cons_self
      simp [decimalDigit,digit] at ok
      simp [based]; repeat
        first | rfl | intro h | omega | split
  have d : decimalDigit c = true := by simp [decimalDigit,first]
  have endDigits := decimalTail after []
  simp only [List.append_nil,List.dropWhile_nil] at endDigits
  have dot : decimalDigit 46 = false := rfl
  simp only [number,h,Option.bind_eq_bind,List.head?_cons,Option.any_some,first,Bool.true_or,
    List.dropWhile_cons,d,ite_true,decimalTail before,dot,Bool.false_eq_true,ite_false,endDigits]
  rfl

-- An ordinary Odin escape may spell a surrogate. A format fill must
-- be a Unicode scalar. Raw source bytes always require valid UTF-8.
def escapeWidthIn (scalarOnly : Bool) (xs : Bytes) : Option Nat := do
  let c::cs := xs | none
  if [97,98,101,102,110,116,118,114,92,39,34].contains c then return 1
  let (digits,base,width,limit,skip) ←
    if 48 ≤ c && c ≤ 55 then some (xs,8,3,255,0)
    else if c == 120 then some (cs,16,2,255,1)
    else if c == 117 then some (cs,16,4,0x10ffff,1)
    else if c == 85 then some (cs,16,8,0x10ffff,1)
    else none
  let ds := (digits.take width).map hex
  guard (ds.length == width && ds.all (· < base))
  let n := ds.foldl (fun a d => base*a+d) 0
  guard (n ≤ limit && !(scalarOnly && 0xd800 ≤ n && n ≤ 0xdfff))
  return width + skip

abbrev escapeWidth := escapeWidthIn false

-- Count Unicode scalars and escape sequences, not bytes, in a rune literal.
def scalars : Nat → Bytes → Option Nat
  | _, [] => some 0
  | fuel+1,92::cs => do
    let width ← escapeWidth cs
    return (← scalars fuel (cs.drop width)) + 1
  | fuel+1,c::cs => do
    let n ← scalars fuel cs
    return if 128 ≤ c && c ≤ 191 then n else n+1
  | 0,_ => none

-- The decoder separately checks UTF-8. On its accepted inputs this
-- relation counts one scalar for each lead byte and one per escape.
inductive Units : Bytes → Nat → Prop where
  | empty : Units [] 0
  | lead {c cs n} (plain : c ≠ 92) (start : c < 128 ∨ 191 < c)
      (tail : Units cs n) : Units (c::cs) (n+1)
  | continuation {c cs n} (low : 128 ≤ c) (high : c ≤ 191)
      (tail : Units cs n) : Units (c::cs) n
  | escape {cs n width} (code : escapeWidth cs = some width)
      (tail : Units (cs.drop width) n) : Units (92::cs) (n+1)

theorem countUnits {bs n} (valid : Units bs n) {fuel : Nat} (budget : bs.length ≤ fuel) :
    scalars fuel bs = some n := by
  induction valid generalizing fuel with
  | empty => cases fuel <;> rfl
  | @lead c cs n plain start tail ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      have h : ¬ (128 ≤ c ∧ c ≤ 191) := by omega
      simp [scalars,h,ih (fuel := fuel) (by simpa using budget)]
  | @continuation c cs n low high tail ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      have plain : c ≠ 92 := by omega
      simp [scalars,low,high,ih (fuel := fuel) (by simpa using budget)]
  | @escape cs n width code tail ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      simp only [List.length_cons] at budget
      simp [scalars,code,ih (fuel := fuel) (by rw [List.length_drop]; omega)]

def literal (q : Nat) (triple : Bool) (xs : Bytes) : Bool := Id.run do
  if (decode xs).isNone then return false
  if q == 96 then return true
  let width := if triple then 3 else 1
  let inner := (xs.drop width).take (xs.length - 2*width)
  if !inner.contains 92 && q != 39 then return true
  let some n := scalars inner.length inner | return false
  return q != 39 || n == 1

def ends (t : Token) := t.text.head?.any (fun c => c == 39 || c == 96 || 128 ≤ c || (c == 46 && t.text.length > 1)) || terminal t

-- Before operator joining the accumulator is reversed. Only three
-- contiguous minus tokens form a bodyless declaration or undefined value.
def endsUndefined (last : Token) : Tokens → Bool
  | mid::first::_ => last.text == [45] && mid.text == [45] && first.text == [45] &&
    first.pos+1 == mid.pos && mid.pos+1 == last.pos
  | _ => false

def line (p : Nat) : Tokens → Tokens
  | [] => []
  | t::ts => if ends t || endsUndefined t ts then ⟨[59],p⟩::t::ts else t::ts

-- One transition per byte. An embedded expression has its own nesting
-- stack. Only the outer fields and their width expressions become arguments
-- of this wrapper. Nested strings are parsed again by their own field reader.
inductive Layer where
  | text (q : Nat)
  | field (start : Nat) (closing : Bytes) (width : Bool)
  | format (initial : Bool)
  | string (q : Nat) (triple : Bool)
  | comment
  | block (depth : Nat)

structure Interpolation where
  stack : List Layer
  skip : Nat := 0
  parts : List (Nat × Nat) := []

def beginString (q : Nat) : Interpolation := ⟨[.text q],0,[]⟩

def nextByte (s : Interpolation) (p c : Nat) (cs : Bytes) : Option Interpolation := do
  guard (c != 0)
  if s.skip > 0 then return {s with skip := s.skip-1}
  let head::tail := s.stack | none
  let next := cs.head?.getD 0
  let third := cs[1]?.getD 0
  let pop := {s with stack := tail}
  match head with
  | .text q =>
    if c == q then return pop
    guard (q != 34 || c != 10)
    if c == 92 && q == 34 then return {s with skip := ← escapeWidth cs}
    if (c == 123 || c == 125) && next == c then return {s with skip := 1}
    if c == 123 then return {s with stack := .field (p+1) [] false::s.stack}
    guard (c != 125)
    return s
  | .format first =>
    if c == 125 then return pop
    let cont := Layer.format false::tail
    if first && c == 39 then return {s with stack := .string c false::cont}
    if c == 123 then return {s with stack := .field (p+1) [] true::cont}
    return {s with stack := cont}
  | .field start closes width =>
    if closes.isEmpty && (c == 125 || (!width && c == 58)) then
      guard (start < p)
      let save := if width then tail.length == 2 else tail.length == 1
      return {s with stack := if c == 58 then .format true::tail else tail, parts := if save then (start,p)::s.parts else s.parts}
    if c == 47 && next == 47 then return {s with stack := .comment::s.stack, skip := 1}
    if c == 47 && next == 42 then return {s with stack := .block 0::s.stack, skip := 1}
    if c == 102 then
      if next == 34 || next == 96 then return {s with stack := .text next::s.stack, skip := 1}
      if next == 33 && (third == 34 || third == 96) then
        return {s with stack := .text third::s.stack, skip := 2}
    if c == 34 || c == 96 || c == 39 then
      let triple := c != 39 && c == next && c == third
      return {s with stack := .string c triple::s.stack, skip := if triple then 2 else 0}
    if c == 40 || c == 91 || c == 123 then
      let closer := if c == 40 then 41 else c+2
      return {s with stack := .field start (closer::closes) width::tail}
    if c == 41 || c == 93 || c == 125 then
      guard (closes.head? == some c)
      return {s with stack := .field start closes.tail width::tail}
    return s
  | .string q triple =>
    if c == 92 && q != 96 then
      let fill := match tail with
        | .format _::_ => true
        | _ => false
      return {s with skip := ← escapeWidthIn fill cs}
    if c == q && !triple then return pop
    if c == q && c == next && c == third then return {pop with skip := 2}
    return s
  | .comment => return if c == 10 then pop else s
  | .block d =>
    if c == 47 && next == 42 then return {s with stack := .block (d+1)::tail, skip := 1}
    if c == 42 && next == 47 then
      return {s with stack := if d == 0 then tail else .block (d-1)::tail, skip := 1}
    return s

def fields : Bytes → Nat → Interpolation → Option (List (Nat × Nat))
  | [],_,s => if s.stack.isEmpty then some s.parts.reverse else none
  | c::cs,p,s => do fields cs (p+1) (← nextByte s p c cs)

-- The closing quote belongs to the interpolation. Require each inner
-- byte to leave a nonempty stack so a derivation cannot skip an earlier
-- closing quote. The parameter after supplies the scanner's lookahead.
inductive Rich (after : Bytes) : Bytes → Nat → Interpolation → List (Nat × Nat) → Prop where
  | close {c p state final}
      (last : nextByte state p c after = some final)
      (closed : final.stack = []) :
      Rich after [c] p state final.parts.reverse
  | more {c cs p state next parts}
      (step : nextByte state p c (cs ++ after) = some next)
      (live : next.stack ≠ []) (tail : Rich after cs (p+1) next parts) :
      Rich after (c::cs) p state parts

theorem fieldsTotal {bs p state parts} (parsed : Rich [] bs p state parts) :
    fields bs p state = some parts := by
  induction parsed with
  | close last closed => simp [fields,last,closed]
  | more step _ _ ih =>
    rw [List.append_nil] at step
    simp [fields,step,ih]

def pieces (t : Token) : Option (List (Nat × Nat)) := do
  let 102::rest := t.text | none
  let manual := rest.head? == some 33
  let q::body := if manual then rest.tail else rest | none
  guard (q == 34 || q == 96)
  fields body (t.pos + (if manual then 3 else 2)) (beginString q)

def manualBang (c : Nat) (cs w : Bytes) :=
  c == 33 && w == [102] && cs.head?.any (fun q => q == 34 || q == 96)

inductive Mode where
  | rich (s : Interpolation)
  | code | comment | block (depth : Nat)
  | quoted (q : Nat) (triple : Bool)
  | continuation

def lex : Bytes → Nat → Bytes → Tokens → Mode → Option Tokens
  | [], p, w, ts, .code | [], p, w, ts, .comment => some (line p (flush p w ts)).reverse
  | [], _, _, _, _ => none
  | 10::cs, p, _, ts, .comment => lex cs (p+1) [] (line p ts) .code
  | c::cs, p, _, ts, .comment => if c == 0 then none else lex cs (p+1) [] ts .comment
  | 47::42::cs, p, _, ts, .block d => lex cs (p+2) [] ts (.block (d+1))
  | 42::47::cs, p, _, ts, .block d =>
    lex cs (p+2) [] ts (if d == 0 then .code else .block (d-1))
  | c::cs, p, _, ts, .block d => if c == 0 then none else lex cs (p+1) [] ts (.block d)
  | c::cs, p, w, ts, .quoted q triple =>
    if c == 0 || (!triple && q != 96 && c == 10) then none
    else if c == 92 && q != 96 then
      match cs with
      | [] => none
      | e::rest => lex rest (p+2) (e::c::w) ts (.quoted q triple)
    else if c == q && !triple then
      let t := (c::w).reverse
      if literal q false t then lex cs (p+1) [] (⟨t,p-w.length⟩::ts) .code else none
    else match cs with
      | a::b::rest =>
        if triple && c == q && a == q && b == q then
          let t := (b::a::c::w).reverse
          if literal q true t then lex rest (p+3) [] (⟨t,p-w.length⟩::ts) .code else none
        else lex (a::b::rest) (p+1) (c::w) ts (.quoted q triple)
      | rest => lex rest (p+1) (c::w) ts (.quoted q triple)
  | 47::47::cs, p, w, ts, .code => lex cs (p+2) [] (flush p w ts) .comment
  | 47::42::cs, p, w, ts, .code => lex cs (p+2) [] (flush p w ts) (.block 0)
  | 35::33::cs, p, w, ts, .code => lex cs (p+2) [] (flush p w ts) .comment
  | c::cs, p, w, ts, .code =>
    if part c || (128 ≤ c && c ≤ 255) || extension c cs w p ts || manualBang c cs w then lex cs (p+1) (c::w) ts .code else
    let out := flush p w ts
    if (c == 34 || c == 96) && (w == [102] || w == [33,102]) then
      lex cs (p+1) (c::w) ts (.rich (beginString c))
    else if c == 34 || c == 39 || c == 96 then
      match cs with
      | a::b::rest =>
        if c != 39 && a == c && b == c then lex rest (p+3) [b,a,c] out (.quoted c true)
        else lex (a::b::rest) (p+1) [c] out (.quoted c false)
      | rest => lex rest (p+1) [c] out (.quoted c false)
    else if c == 32 || c == 9 || c == 13 then lex cs (p+1) [] out .code
    else if c == 10 then lex cs (p+1) [] (line p out) .code
    else if [33,35,36,37,40,41,42,43,44,45,46,47,58,59,60,61,62,63,64,91,93,123,125,38,94,124,126].contains c then
      lex cs (p+1) [] (⟨[c],p⟩::out) .code
    else if c == 92 then lex cs (p+1) [] out .continuation
    else none

  | c::cs,p,w,ts,.rich st =>
    match nextByte st p c cs with
    | none => none
    | some s => if s.stack.isEmpty then
        lex cs (p+1) [] (⟨(c::w).reverse,p-w.length⟩::ts) .code
      else lex cs (p+1) (c::w) ts (.rich s)
  -- A continued physical line ends the current word without inserting
  -- a semicolon. The intervening spaces still count toward byte offsets.
  | c::cs,p,_,ts,.continuation =>
    if c == 10 then lex cs (p+1) [] ts .code
    else if c == 32 || c == 9 || c == 13 then lex cs (p+1) [] ts .continuation
    else none

-- No assumption about the pending token, previous output or suffix.
-- Reading a completed interpolation advances by its byte length, emits
-- exactly one token, and leaves every following byte to the code scanner.
theorem richToken {bs after p state parts} (parsed : Rich after bs p state parts)
    (w : Bytes) (ts : Tokens) :
    lex (bs ++ after) p w ts (.rich state) =
      lex after (p+bs.length) [] (⟨w.reverse ++ bs,p-w.length⟩::ts) .code := by
  induction parsed generalizing w with
  | close last closed =>
    simp [lex,last,closed]
  | more step live tail ih =>
    simp only [List.cons_append,lex,step,List.isEmpty_iff,live,ite_false]
    rw [ih]
    simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

def scan (cs : Bytes) (p : Nat) := lex cs p [] [] .code

theorem validLine {raw ts p} (v : Valid raw ts) : Valid raw (line p ts) := by
  cases ts with
  | nil => exact v
  | cons t rest =>
    rw [line]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl rfl
      exact v a ha
    exact v

theorem exact {mode out cs p w raw ts} (h : Cursor raw cs p w) (v : Valid raw ts)
    (result : lex cs p w ts mode = some out) : Valid raw out := by
  fun_induction lex cs p w ts mode
  all_goals try contradiction
  case case1 | case2 => cases result; exact (validLine (v.word h)).rev
  case case4 ih => exact ih h.step (validLine v) result
  case case6 ih | case10 ih => exact ih h.step v result
  case case7 ih | case8 ih => exact ih h.pair v result
  case case13 ih => exact ih h.consume.consume v result
  case case14 ih => exact ih h.step (v.add (by simpa only [List.length_cons,Nat.add_sub_add_right] using h.consume.token)) result
  case case16 ih => exact ih h.pair.step (v.add (by simpa only [List.length_cons,Nat.add_sub_add_right] using h.consume.consume.consume.token)) result
  case case18 ih | case19 ih | case23 ih => exact ih h.consume v result
  case case20 ih | case21 ih | case22 ih => exact ih h.pair (v.word h) result
  case case24 ih => exact ih h.consume v result
  case case25 ih => exact ih h.reset.consume.consume.consume (v.word h) result
  case case26 ih | case27 ih => exact ih h.reset.consume (v.word h) result
  case case28 ih => exact ih h.step (v.word h) result
  case case29 ih => exact ih h.step (validLine (v.word h)) result
  case case30 ih => exact ih h.step (v.char h) result

  case case31 ih => exact ih h.step (v.word h) result
  case case34 ih => exact ih h.step (v.add (by simpa only [List.length_cons,Nat.add_sub_add_right] using h.consume.token)) result
  case case35 ih => exact ih h.consume v result
  case case36 ih | case37 ih => exact ih h.step v result

theorem valid {cs p raw ts} (h : Cursor raw cs p [])
    (ok : scan cs p = some ts) : Valid raw ts :=
  exact (mode := .code) (ts := []) h (by intro t ht; contradiction) ok


-- Physical file start only. A fragment reader must keep its absolute cursor.
def bomWidth : Bytes → Nat
  | 239::187::191::_ => 3
  | _ => 0

-- Leading line comments belong to the file, even before build tags.
-- Stop at a NUL rather than hiding it inside a skipped comment.
def prefixLength : Bool → Bytes → Nat
  | _,[] => 0
  | inLine,c::cs =>
    if inLine then
      if c == 0 then 0 else 1 + prefixLength (c != 10) cs
    else if c == 32 || c == 9 || c == 13 || c == 10 then 1 + prefixLength false cs
    else if (c == 35 && cs.head? == some 33) || (c == 47 && cs.head? == some 47) then
      1 + prefixLength true cs
    else 0

theorem prefixBound (inLine : Bool) (raw : Bytes) : prefixLength inLine raw ≤ raw.length := by
  induction raw generalizing inLine with
  | nil => simp [prefixLength]
  | cons c cs ih =>
    have t := ih true
    have f := ih false
    have next := ih (c != 10)
    rw [prefixLength,List.length_cons]
    split <;> split <;> first | omega | (split <;> omega)

def initialOffset (raw : Bytes) :=
  let rest := raw.drop (bomWidth raw)
  bomWidth raw + prefixLength false rest

def headerBody (raw : Bytes) := raw.drop (initialOffset raw)

theorem initialWithin (raw : Bytes) : initialOffset raw ≤ raw.length := by
  have h : bomWidth raw ≤ raw.length := by
    unfold bomWidth
    split <;> simp
  have b := prefixBound false (raw.drop (bomWidth raw))
  exact Nat.le_trans (Nat.add_le_add_left b _) (by rw [List.length_drop]; omega)

end ThorFrontLex
