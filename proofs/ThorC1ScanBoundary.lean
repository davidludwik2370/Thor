import ThorC15Driver
import ThorC1Leading

/- C1.5. Supply the derived prefix to the previous file reader on its
   shared domain. Exhibit a mode-dependent observation that no function
   of file contents alone can preserve on the full scanner domain. -/
namespace ThorC1ScanBoundary
open ThorC15Read ThorC15Cursor ThorInput ThorC15Driver
open ThorC1Bindings (frontend read)
open ThorParsedDelivery (Request)
set_option maxRecDepth 90000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 3200

-- Recover the ++ arm, the newline action and the state handoff, with
-- the whitespace switch (including the previous-state condition) in readInit.
def readPlus (s : String) : Option String := do
  let src := (lines s).dropWhile (· != "scan :: proc(t: ^Tokenizer) -> Token {")
  let body := src.takeWhile (· != "}")
  let plus := body.dropWhile (· != "\t\tcase '+':")
  let _::"\t\t\tkind = .Add"::"\t\t\tswitch t.ch {"::"\t\t\tcase '=':"::
    "\t\t\t\tadvance_rune(t)"::"\t\t\t\tkind = .Add_Eq"::"\t\t\tcase '+':"::
    "\t\t\t\tadvance_rune(t)"::kind::"\t\t\t}"::_ := plus | none
  let nl := body.dropWhile (· != "\t\tcase '\\n':")
  guard (nl.take 4 == ["\t\tcase '\\n':","\t\t\tt.insert_semicolon = false",
    "\t\t\tkind = .Semicolon","\t\t\tlit = \"\\n\""])
  guard (body.dropWhile (· != "\tif .Insert_Semicolon in t.flags {") ==
    ["\tif .Insert_Semicolon in t.flags {",
     "\t\tt.insert_semicolon = next_semicolon(kind, t.thor, t.insert_semicolon)",
     "\t}","","\tif lit == \"\" {","\t\tlit = string(t.src[offset : t.offset])",
     "\t}","\treturn Token{kind, lit, pos}"])
  strip "\t\t\t\tkind = ." "" kind

theorem decoded : readPlus source = some "Increment" := by decide +kernel

-- Observation at a ++ followed immediately by LF with insertion enabled.
-- Include both absolute token positions, regardless of the previous state.
def pair (s semis : String) (thor prev : Bool) (pos : Nat) : Option Tokens := do
  let _ ← ThorC1Leading.readInit s
  let k ← readPlus s
  let insert ← ThorC15Scan.update semis k thor prev
  return ⟨[43,43],pos⟩ :: (if insert then [⟨[59],pos+2⟩] else [])

theorem requiresMode (prev : Bool) (pos : Nat) (f : Bytes → Option Tokens) :
    ¬ ∀ thor, f [43,43,10] = pair source ThorC15Scan.source thor prev pos := by
  intro ok
  have clash := (ok true).symm.trans (ok false)
  simp only [pair,ThorC1Leading.decoded,decoded,bind,Option.bind_some,ThorC15Scan.step] at clash
  change some [Token.mk [43,43] pos] = some [Token.mk [43,43] pos, Token.mk [59] (pos+2)] at clash
  cases clash

-- Prefix removal is semantics-preserving even when a line contains a
-- quote, a multibyte character, a comment delimiter, a CR or a NUL.
open ThorFrontLex in
theorem prefixScan (raw : Bytes) (inLine : Bool) (pos : Nat) :
    lex raw pos [] [] (if inLine then .comment else .code) =
      ThorFrontLex.scan (raw.drop (prefixLength inLine raw)) (pos + prefixLength inLine raw) := by
  induction raw generalizing inLine pos with
  | nil => cases inLine <;> rfl
  | cons c cs ih =>
    have step (line : Bool) :
        ThorFrontLex.scan ((c::cs).drop (1 + prefixLength line cs)) (pos + (1 + prefixLength line cs)) =
          lex cs (pos+1) [] [] (if line then .comment else .code) := by
      rw [ih,← Nat.add_assoc,Nat.add_comm 1,List.drop_succ_cons]
    cases inLine with
    | true =>
      by_cases nul : c = 0
      · subst c; cases cs with
        | nil => rfl
        | cons a rest => cases rest <;> rfl
      rw [prefixLength]
      simp only [ite_true,beq_iff_eq,nul,ite_false,step]
      by_cases nl : c = 10
      · subst c; rfl
      rw [lex.eq_5 _ _ _ _ _ nl]
      simp [nul,nl]
    | false =>
      by_cases ws : (c == 32 || c == 9 || c == 13 || c == 10) = true
      · rw [prefixLength]
        simp only [Bool.false_eq_true,ite_false,ws,ite_true,step]
        simp only [Bool.or_eq_true,beq_iff_eq] at ws
        rcases ws with ((rfl|rfl)|rfl)|rfl <;> cases cs with
          | nil => rfl
          | cons b tail => cases tail <;> rfl
      rw [prefixLength]
      simp only [Bool.false_eq_true,ite_false,ws]
      split
      · rw [step]
        rename_i marker
        cases cs with
        | nil => simp at marker
        | cons a tail =>
          simp only [List.head?_cons,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at marker
          rcases marker with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
      rfl

theorem entry (raw : Bytes) : ThorC1Leading.scan source raw =
    ThorFrontLex.scan (ThorFrontLex.headerBody raw) (ThorFrontLex.initialOffset raw) := by
  rw [ThorC1Leading.scanned]
  have same : ThorC1Leading.start raw = ThorFrontLex.bomWidth raw := by
    rw [ThorC1Leading.start.eq_def]
    split
    · rfl
    · rename_i miss; exact (ThorFrontLex.bomWidth.eq_2 _ miss).symm
  have base (pos bs) : ThorC1Leading.reference pos bs = ThorFrontLex.scan bs pos := by
    unfold ThorC1Leading.reference
    split <;> rfl
  rw [base,same]
  unfold ThorFrontLex.headerBody ThorFrontLex.initialOffset
  simp only [← List.drop_drop]
  exact prefixScan _ false _

-- Only the tag reader advances between physical trivia and the body.
-- Without tags the native prefix is usable even with a BOM and comments.
def shared (raw : Bytes) : Prop :=
  ThorC1Files.start raw = ThorFrontLex.initialOffset raw

def leading (raw : Bytes) := (ThorC1Leading.scan source raw).map ThorFrontParse.join

theorem same (raw) (h : shared raw) : leading raw = ThorC1Files.scan raw := by
  rw [leading,entry,ThorC1Files.scan,h]
  rfl

def packet (raw : Bytes) := do
  guard (raw.all (fun c => c < 256))
  guard (ThorC1Files.start raw ≤ raw.length)
  let ts ← leading raw
  ThorC1Files.fromTokens raw ts

def File (raw : Bytes) : Prop :=
  (ThorC15Cursor.FromBytes raw (ThorC1Leading.actions raw) ∧
    (replay installed 0 raw (ThorC1Leading.actions raw)).1 =
      if ThorC1Leading.start raw = 0 then [distance raw 0] else [distance raw 0,distance (raw.drop 3) 0]) ∧
  (∀ count offset, offset ≤ (((collect raw.length raw).take count).map Prod.snd).sum →
    let s := ((collect raw.length raw).take count).foldl ThorC1Position.step
      (ThorC1Position.origin (if raw.isEmpty then 0 else 1))
    (ThorC1Position.program source).map (fun fix => ThorC1Position.locate fix s (raw.take offset)) =
      some (ThorC1Position.expectedAt raw offset)) ∧
  leading raw = (ThorC1Leading.reference (ThorC1Leading.start raw)
    (raw.drop (ThorC1Leading.start raw))).map ThorFrontParse.join ∧
  (shared raw → (∀ ts, leading raw = some ts ↔ ThorC1Files.Grammar raw ts) ∧
    packet raw = ThorFrontParse.derive raw)

theorem file (raw : Bytes) : File raw := by
  refine ⟨ThorC1Leading.initialized raw,ThorC1Position.position raw,?_,?_⟩
  · rw [leading,ThorC1Leading.scanned]
  · intro h
    constructor
    · intro ts; rw [same raw h,ThorC1Files.scanner]
    · rw [packet,same raw h,ThorC1Files.splitReader]

-- Semicolon insertion is a decision on grouped tokens. The old grammar
-- stores inserted and explicit semicolons alike. The physical bytes let
-- us separate them before grouping and preserve literal semicolons.
namespace Surface
open ThorFrontParse (finish txt join pairOK merge tripleOK commentTail)
open ThorFrontParser (nextSemi)
open ThorC1Position (State byte)

structure Options where
  thor : Bool
  insert : Bool
  deriving Repr

structure Cursor where
  position : State
  previous : Bool
  deriving DecidableEq, Repr

structure Result where
  tokens : Tokens
  comments : List (Nat × Nat)
  final : Cursor
  deriving Repr

-- Only the file opener skips a BOM. Every continuation, including one
-- starting after a build tag, uses the enclosing physical line state.
def atByte (raw : Bytes) (offset : Nat) (previous : Bool) : Cursor :=
  ⟨ThorC1Position.walk (raw.take offset) (if raw.isEmpty then 0 else 1),previous⟩

def combine : Tokens → Tokens
  | [] => []
  | [a] => [a]
  | a::b::ts =>
    if pairOK a b then
      match ts with
      | [] => [merge a b]
      | c::cs =>
        if tripleOK a b c && (merge a b).text != [42,42] then
          merge (merge a b) c :: combine cs
        else merge a b :: combine (c::cs)
    else a :: combine (b::ts)

def group (thor : Bool) (ts : Tokens) := if thor then join ts else combine ts

def rich (t : Token) :=
  match t.text with
  | 102::q::_ => q == 34 || q == 96 || q == 33
  | _ => false

-- Only the classification observable to next_semicolon is needed here.
def after (opt : Options) (t : Token) (prev : Bool) :=
  opt.insert && (if t.text == [43,43] then nextSemi "Increment" opt.thor prev
    else if t.text == [45,45] then nextSemi "Decrement" opt.thor prev
    else if t.text == [45,45,45] then nextSemi "Undef" opt.thor prev
    else ThorFrontLex.ends t)

-- Comments never consume a pending insertion. An LF in a block comment
-- is not a token. A continued physical line clears the pending decision.
def gap : Nat → Bytes → Nat → Bool → Option (Option Nat × List (Nat × Nat) × Bool)
  | _,[],_,prev => some (none,[],prev)
  | 0,_::_,_,_ => none
  | n+1,c::cs,pos,prev => do
    if c == 10 then
      let rest ← gap n cs (pos+1) false
      return (if prev then some pos else rest.1,rest.2)
    if ThorFrontParse.horizontal c then return ← gap n cs (pos+1) prev
    if c == 92 && (cs.dropWhile ThorFrontParse.horizontal).head? == some 10 then
      return ← gap n cs (pos+1) false
    let tail ← commentTail (c::cs)
    let stop := pos + (cs.length+1-tail.length)
    let rest ← gap n tail stop prev
    return (rest.1,(pos,stop)::rest.2.1,rest.2.2)

def semi (ts : Tokens) : Option Nat → Tokens
  | none => ts
  | some pos => ⟨[59],pos⟩::ts

-- Reconstruct insertion from physical gaps rather than guessing whether a
-- token in the old byte-only stream terminated a statement.
def emit (opt : Options) (eof : Bool) (lastPos : State) : Bytes → Nat → Bool → Tokens → Option Result
  | raw,pos,prev,[] => do
    let (mark,comments,pending) ← gap raw.length raw pos prev
    let term := if eof && pending then some (pos+raw.length) else mark
    return ⟨semi [] term,comments,⟨lastPos,!eof && pending⟩⟩
  | raw,pos,prev,t::ts => do
    guard (pos ≤ t.pos)
    let skip := t.pos - pos
    let (mark,comments,last) ← gap skip (raw.take skip) pos prev
    guard (t.text.isPrefixOf (raw.drop skip))
    let rest ← emit opt eof lastPos (raw.drop (skip+t.text.length)) (finish t) (after opt t last) ts
    return {rest with tokens := semi (t::rest.tokens) mark, comments := comments ++ rest.comments}

def render (opt : Options) (cur : Cursor) (raw : Bytes) (eof : Bool) (ts : Tokens) :
    Option Result := do
  guard (opt.insert || !cur.previous)
  let pos := cur.position.offset
  let ordinary := ts.filter fun t => t.text != [59] || (raw[t.pos-pos]? == some 59 && pos ≤ t.pos)
  -- A Thor interpolation need not be a single Odin literal. Never
  -- certify it for Odin by reusing the Thor string token.
  guard (opt.thor || !ordinary.any rich)
  emit opt eof (raw.foldl byte cur.position) raw pos cur.previous (group opt.thor ordinary)

def fragment (opt : Options) (cur : Cursor) (raw : Bytes) (eof : Bool) : Option Result := do
  guard (expected cur.position.offset (collect raw.length raw)).isEmpty
  render opt cur raw eof (← ThorFrontLex.scan raw cur.position.offset)

theorem increment (thor previous : Bool) (s : State) :
    (fragment ⟨thor,true⟩ ⟨s,previous⟩ [43,43,10] true).map Result.tokens =
      pair source ThorC15Scan.source thor previous s.offset := by
  simp only [pair,ThorC1Leading.decoded,decoded,bind,Option.bind_some,ThorC15Scan.step]
  have lexed : ThorFrontLex.scan [43,43,10] s.offset =
      some [⟨[43],s.offset⟩,⟨[43],s.offset+1⟩] := by rfl
  have safe : expected s.offset (collect 3 [43,43,10]) = [] := by rfl
  simp only [fragment,List.length_cons,List.length_nil,safe,lexed,bind,Option.bind_some,
    List.isEmpty_nil,guard,ite_true,pure]
  have two : group thor [⟨[43],s.offset⟩,⟨[43],s.offset+1⟩] =
      [⟨[43,43],s.offset⟩] := by
    have valid : pairOK ⟨[43],s.offset⟩ ⟨[43],s.offset+1⟩ = true := by
      simp only [pairOK,finish,List.length_cons,List.length_nil,beq_self_eq_true]
      rfl
    cases thor <;> simp [group,combine,join,valid,merge]
  have kept : [Token.mk [43] s.offset,⟨[43],s.offset+1⟩].filter
      (fun t => t.text != [59] || ([43,43,10][t.pos-s.offset]? == some 59 && s.offset ≤ t.pos)) =
      [⟨[43],s.offset⟩,⟨[43],s.offset+1⟩] := by rfl
  simp only [render,kept,two]
  simp [emit,gap,finish]
  cases thor <;> rfl

-- Every available byte is decoded. Peek operations have no effect on the
-- ordered list of byte diagnostics. Offsets remain absolute in a fragment.
def actionsFor (raw : Bytes) : List Action :=
  List.replicate (collect raw.length raw).length none

def issues (pos : Nat) (raw : Bytes) :=
  (replay installed pos raw (actionsFor raw)).2

theorem diagnostics (pos : Nat) (raw : Bytes) :
    issues pos raw = expected pos (collect raw.length raw) ∧ Strict pos (issues pos raw) := by
  rw [issues,replayExact _ _ _ raw.length _ (Nat.le_refl _),observations]
  have size : (actionsFor raw).count none = (collect raw.length raw).length := by
    simp [actionsFor]
  rw [size,List.take_length]
  exact ⟨rfl,ordered _ _ (fun r h => ((bounds _ raw (Nat.le_refl _)).2 r h).1)⟩

theorem rejects (opt cur raw eof) (bad : issues cur.position.offset raw ≠ []) :
    fragment opt cur raw eof = none := by
  rw [(diagnostics ..).1] at bad
  simp [fragment,guard,List.isEmpty_iff,bad]

theorem location (raw : Bytes) (off) (prev) (h : off ≤ raw.length) :
    (atByte raw off prev).position.offset = off ∧
    (atByte raw off prev).position.line = (ThorC1Position.expectedAt raw off).1 ∧
    (atByte raw off prev).previous = prev := by
  obtain ⟨pos,line,_⟩ := ThorC1Position.counted (raw.take off) (if raw.isEmpty then 0 else 1)
  exact ⟨by simpa [atByte,Nat.min_eq_left h] using pos,line,rfl⟩

-- No reset at a token boundary. This includes a boundary in a multibyte
-- file and empty windows, and preserves the enclosing line origin.
theorem adjacent (raw : Bytes) (i j) (prev) :
    ((raw.drop i).take j).foldl byte (atByte raw i prev).position =
      (atByte raw (i+j) prev).position := by
  simp only [atByte,ThorC1Position.walk,List.take_add,List.foldl_append]

end Surface

-- File selection is a *separate* tokenizer pass. It has no Thor or
-- insertion flags and continues through trivia up to the package token.
-- Model the legal pre-package events, refusing unexpected input. Preserve
-- physical ranges for later parsing instead of removing comment bytes.
namespace Prologue
open ThorPackage (Config FileTags)
open ThorFrontParse (commentTail)
open ThorIndexRoute (Span)

def mainSource := include_str "../frontend/main.odin"

-- Recover the policy and the two possible tag terminators. Only the
-- supported branch of main is decoded. Matching the build expressions
-- themselves is still the package model's responsibility.
def policy (main lex : String) : Option (Bool × Bool) := do
  let selection := (lines main).dropWhile (· != "    header: tokenizer.Tokenizer")
  let _::"    tokenizer.init(&header, file.src, file.fullpath, nil) // Selection only. The parser reports lexical errors."::
      "    for {"::
      "        tok := tokenizer.scan(&header)"::
      "        if tok.kind == .Package || tok.kind == .EOF { break }"::
      "        if tok.kind == .File_Tag {"::
      "            append(&file.tags, tok)"::
      "            if strings.trim_space(tok.text) == \"#+test\" && !test_mode { excluded = true }"::
      "        }"::"    }"::"    tags := parser.parse_file_tags(file^)"::_ := selection | none
  let body := (lines lex).dropWhile (· != "scan_file_tag :: proc(t: ^Tokenizer) -> string {")
  let _::"\toffset := t.offset - 1"::""::"\tfor t.ch != '\\n' && t.ch != utf8.RUNE_EOF {"::
      "\t\tif t.ch == '/' {"::"\t\t\tnext := peek_byte(t, 0)"::""::test::
      "\t\t\t\tbreak"::"\t\t\t}"::"\t\t}"::"\t\tadvance_rune(t)"::"\t}"::""::
      "\treturn string(t.src[offset : t.offset])"::"}"::_ := body | none
  if test == "\t\t\tif next == '/' || next == '*' {" then return (true,true)
  if test == "\t\t\tif next == '/' {" then return (true,false)
  guard (test == "\t\t\tif next == '*' {")
  return (false,true)

theorem decoded : policy mainSource source = some (true,true) := by decide +kernel

def width (ends : Bool × Bool) : Bytes → Nat
  | [] => 0
  | c::cs =>
    if c == 10 || c == 47 && ((ends.1 && cs.head? == some 47) ||
        (ends.2 && cs.head? == some 42)) then 0 else 1 + width ends cs

theorem limited (ends : Bool × Bool) (raw : Bytes) : width ends raw ≤ raw.length := by
  induction raw with
  | nil => exact Nat.le_refl 0
  | cons c cs ih => rw [width,List.length_cons]; split <;> omega

structure Events where
  packageAt : Nat
  comments : List Span := []
  tags : Tokens := []
  deriving Repr

def collectTags (ends : Bool × Bool) : Nat → Bytes → Nat → Option Events
  | 0,_,_ => none
  | n+1,bs,pos => do
    if (word "package").isPrefixOf bs &&
        !(bs[7]?.any fun b => part b || 128 ≤ b) then return {packageAt := pos}
    let c::cs := bs | none
    if ThorFrontParse.horizontal c || c == 10 then
      return ← collectTags ends n cs (pos+1)
    if c == 35 && cs.head? == some 43 then
      let len := width ends bs
      let later ← collectTags ends n (bs.drop len) (pos+len)
      return {later with tags := ⟨bs.take len,pos⟩ :: later.tags}
    let more ← commentTail bs
    let stop := pos+(bs.length-more.length)
    let later ← collectTags ends n more stop
    return {later with comments := (pos,stop)::later.comments}

-- Tag decisions retain the original position of each occurrence.
def fold (cfg : Config) (testing : Bool) (stop : Nat) : Tokens → Option FileTags
  | [] => some {offset := stop}
  | t::ts => do
    let rule ← ThorPackage.tagRule cfg testing t.text
    let rest ← fold cfg testing stop ts
    return ThorPackage.prependTag t.pos t.text rule rest

def read (cfg : Config) (testing : Bool) (raw : Bytes) : Option (Events × FileTags) := do
  let opts ← policy mainSource source
  let i := ThorFrontLex.bomWidth raw
  let data ← collectTags opts (raw.length+1) (raw.drop i) i
  guard (Surface.issues 0 (raw.take data.packageAt)).isEmpty
  return (data,← fold cfg testing data.packageAt data.tags)

theorem kept {cfg testing stop ts tags} (ok : fold cfg testing stop ts = some tags) :
    tags.offset = stop ∧ tags.lines = ts.map Token.text := by
  induction ts generalizing tags with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,h,eq⟩ := Option.bind_eq_some_iff.mp later
    cases eq
    exact ⟨(ih h).1,congrArg (t.text :: ·) (ih h).2⟩

theorem bounds {ends fuel raw pos events}
    (ok : collectTags ends fuel raw pos = some events) :
    pos ≤ events.packageAt ∧ events.packageAt ≤ pos + raw.length ∧
    ∀ t ∈ events.tags, pos ≤ t.pos ∧ t.pos + t.text.length ≤ events.packageAt := by
  induction fuel generalizing raw pos events with
  | zero => contradiction
  | succ n ih =>
    cases raw with
    | nil => contradiction
    | cons c cs =>
      rw [collectTags] at ok
      split at ok
      · cases ok; simp
      · split at ok
        · obtain ⟨lo,hi,inside⟩ := ih ok
          refine ⟨by omega,by simp; omega,?_⟩
          intro t mem
          have := inside t mem
          omega
        split at ok
        · obtain ⟨r,h,e⟩ := Option.bind_eq_some_iff.mp ok
          cases e
          obtain ⟨lo,hi,inside⟩ := ih h
          have fit := limited ends (c::cs)
          simp only [List.length_drop] at hi
          refine ⟨by simp only; omega, by simp only; omega,?_⟩
          intro t mem
          cases mem with
          | head => simp only [List.length_take]; omega
          | tail _ m => have := inside t m; simp only; omega
        obtain ⟨more,tail,later⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨r,h,e⟩ := Option.bind_eq_some_iff.mp later
        cases e
        obtain ⟨lo,hi,inside⟩ := ih h
        have dec := ThorFrontGrammar.commentDecreases tail
        refine ⟨by simp only; omega,by simp only; omega,?_⟩
        intro t mem
        have := inside t mem
        simp only; omega

theorem original {cfg testing raw data tags} (ok : read cfg testing raw = some (data,tags)) :
    tags.lines = data.tags.map Token.text ∧ tags.offset = data.packageAt ∧
    tags.offset ≤ raw.length ∧
    ∀ t ∈ data.tags, t.pos + t.text.length ≤ tags.offset := by
  simp only [read,decoded,bind,Option.bind_some,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨events,scanned,_,_,result,folded,rfl,rfl⟩ := ok
  obtain ⟨atEnd,lines⟩ := kept folded
  obtain ⟨_,fit,inside⟩ := bounds scanned
  have initial : ThorFrontLex.bomWidth raw ≤ raw.length := by
    unfold ThorFrontLex.bomWidth
    split <;> simp
  rw [List.length_drop] at fit
  rw [atEnd]
  exact ⟨lines,rfl,by omega,fun t mem => (inside t mem).2⟩

-- Equal-length programs. Their first tag and the complete legacy header
-- record coincide. Whether to exclude the file depends on the second tag.
def sample (test : Bool) := word ("#+build darwin\n// second\n" ++
  (if test then "#+test" else "#+lazy") ++ "\npackage main\nmain :: proc() {}\n")

def target : Config := ⟨[],[],word "darwin",word "arm64"⟩

theorem requiresEvents (f : Option FileTags → Option Bool) :
    ¬ ∀ test, f (ThorFrontGrammar.readFileTags target false (sample test)) =
      (read target false (sample test)).map (fun r => r.2.active) := by
  intro ok
  have old : ThorFrontGrammar.readFileTags target false (sample false) =
      ThorFrontGrammar.readFileTags target false (sample true) := by decide +kernel
  have eq := (ok false).symm.trans ((congrArg f old).trans (ok true))
  simp only [read,decoded] at eq
  have distinct : (some true : Option Bool) ≠ some false := by decide
  exact distinct eq

end Prologue

-- A successful header selects a physical file, even when its body fails
-- or is inactive. Read the original source once, without re-encoding it
-- or giving the parser the opportunity to pick different pieces.
namespace Physical
open ThorFrontDiscovery (Image Entry Header)
open ThorFrontParse (Packet join thorMode common)
open ThorFrontGrammar (FileHeaders readFileTags)
open ThorPackage (Config FileTags)
open ThorC1Files (fromTokens)

def config (img : Image) : Config := ⟨[],[],word img.system,word img.arch⟩

structure View where
  raw : Bytes
  thor : Bool
  tags : FileTags
  pieces : Option Tokens

def observe (img : Image) (e : Entry) (forced : Bool) : Option View := do
  let tags ← readFileTags (config img) img.testing e.raw
  let words := if tags.active then ThorFrontLex.scan (e.raw.drop tags.offset) tags.offset else none
  return ⟨e.raw,thorMode e.name forced,tags,words⟩

def View.positions (v : View) : Option (List ThorIndexRoute.Span) := do
  let ts ← v.pieces
  let first ← ThorFrontGrammar.prefixDocs v.raw
  let rest ← ThorFrontGrammar.gaps v.tags.offset (v.raw.drop v.tags.offset) ts
  return first ++ rest

def View.tree (v : View) : Option (FileTags × Option Packet) := do
  unless v.tags.active do return (v.tags,none)
  guard (v.raw.all (fun c => c < 256))
  guard (v.tags.offset ≤ v.raw.length)
  let parsed ← fromTokens v.raw (join (← v.pieces))
  if v.thor then return (v.tags,some parsed)
  guard (common parsed)
  return (v.tags,some {parsed with separators := []})

def View.header (v : View) (img : Image) (e : Entry) : Option Header := do
  unless v.tags.active do return {source := e,active := false}
  let pkg::name::semi::ts ← v.pieces | none
  guard (ThorFrontRead.tok pkg "package" && identifier name.text && ThorFrontRead.tok semi ";")
  let (imports,body) ← ThorFrontDiscovery.edges img e.dir (ts.length+1) ts
  return ⟨e,true,v.tags.visibility == some true,imports,body⟩

def discover (img : Image) (e : Entry) (view : Option View) : Option Header := do
  let file : ThorPackage.File :=
    ⟨word e.dir,word ((e.name.dropEnd 5).toString.toLower),e.name.endsWith ".odin",e.raw,true⟩
  if e.name.startsWith "." || !ThorPackage.fileEnabled (config img) file then
    return {source := e,active := false}
  (← view).header img e

theorem discovery (img e forced) :
    discover img e (observe img e forced) = ThorFrontDiscovery.inspect img e := by
  dsimp only [discover,ThorFrontDiscovery.inspect,config]
  simp only [observe,readFileTags,config,ThorFrontDiscovery.tags,bind,Option.bind_assoc,
    pure,Option.bind_some,View.header]
  congr 1
  apply congrArg
  funext tag
  cases active : tag.active <;> rfl

theorem parsing (img e forced) :
    (observe img e forced).bind View.tree =
      ThorFrontGrammar.selectedFile (config img) img.testing forced e.name e.raw := by
  cases read : readFileTags (config img) img.testing e.raw with
  | none => simp [observe,ThorFrontGrammar.selectedFile,read]
  | some tag =>
    have offset := (ThorFrontGrammar.fileOffset
      (ThorFrontGrammar.fileSpan (ThorFrontGrammar.fileHeadersExact.mp read))).1
    cases enabled : tag.active
    · simp [observe,ThorFrontGrammar.selectedFile,read,enabled,View.tree]
    simp only [observe,ThorFrontGrammar.selectedFile,read,View.tree,enabled,ThorFrontParse.forFile,
      ThorC1Files.splitReader,ThorC1Files.scan,ThorC1Files.start,offset,bind,Option.bind_assoc,pure,
      Option.bind_some,Option.bind_map,Function.comp_def]
    cases thorMode e.name forced <;> simp only [ite_true,Bool.false_eq_true,ite_false,Option.bind_assoc,Option.bind_some]

-- This statement quantifies over all results, including failed reads.
-- A tag may suppress the body but it cannot shift a surviving token.
theorem origin {img e forced v} (seen : observe img e forced = some v) :
    v.raw = e.raw ∧ v.thor = thorMode e.name forced ∧
    FileHeaders (config img) img.testing e.raw v.tags ∧
    v.tags.offset = ThorFrontParse.fileStart e.raw ∧ v.tags.offset ≤ e.raw.length ∧
    (v.tags.active = false → v.pieces = none) ∧
    (v.tags.active = true → v.pieces.map join = ThorC1Files.scan e.raw ∧
      ∀ ts, v.pieces.map join = some ts ↔ ThorC1Files.Grammar e.raw ts) := by
  obtain ⟨tag,head,eq⟩ := Option.bind_eq_some_iff.mp seen
  cases eq
  have h := ThorFrontGrammar.fileHeadersExact.mp head
  have bounds := ThorFrontGrammar.fileOffset (ThorFrontGrammar.fileSpan h)
  refine ⟨rfl,rfl,h,bounds.1.symm,bounds.2,?_,?_⟩
  · simp only
    intro off; simp [off]
  · simp only
    intro on
    simp only [on,ite_true,ThorC1Files.scan,ThorC1Files.start,bounds.1,true_and]
    intro ts
    rw [← bounds.1]
    exact ThorC1Files.scanner _ _

-- The scanner's token view has an explicit mode and insertion flag.
-- The grammar projection stays available separately. A difference
-- between these two projections is not evidence of correspondence.
-- Keep prefix errors, even if a parser can still read the body after
-- skipping a malformed byte in a comment. Inactive bodies are never run.
def View.issues (v : View) := Surface.issues 0 v.raw

def View.surface (v : View) (insert : Bool) : Option Surface.Result := do
  guard v.issues.isEmpty
  let ts ← v.pieces
  let cur := Surface.atByte v.raw v.tags.offset false
  guard (expected cur.position.offset (collect (v.raw.length-v.tags.offset) (v.raw.drop v.tags.offset))).isEmpty
  Surface.render ⟨v.thor,insert⟩ cur (v.raw.drop v.tags.offset) true ts

theorem resumed {img e forced v} (seen : observe img e forced = some v)
    (active : v.tags.active = true) (valid : v.issues = []) (insert : Bool) :
    v.surface insert = Surface.fragment ⟨thorMode e.name forced,insert⟩
      (Surface.atByte e.raw v.tags.offset false) (e.raw.drop v.tags.offset) true := by
  obtain ⟨raw,mode,_,_,fit,_⟩ := origin seen
  have pos := (Surface.location e.raw _ false fit).1
  have pieces : v.pieces = ThorFrontLex.scan (e.raw.drop v.tags.offset) v.tags.offset := by
    obtain ⟨tag,head,eq⟩ := Option.bind_eq_some_iff.mp seen
    cases eq
    simp only at active
    simp [active]
  simp only [View.surface,valid,List.isEmpty_nil,raw,mode,pieces,Surface.fragment,pos,List.length_drop]
  cases ThorFrontLex.scan (e.raw.drop v.tags.offset) v.tags.offset <;>
    simp [guard] <;> split <;> rfl

def View.details (v : View) (p : Packet) : Option ThorFrontGrammar.Details := do
  let ts ← v.pieces
  let docs ← v.positions
  let spans ← ThorFrontGrammar.embeddedFields v.raw p
  let inside ← ThorFrontGrammar.fieldEvents v.raw spans
  let (ts,allDocs) := ThorFrontGrammar.mergeStreams ts docs inside
  let d ← p.edits.foldlM (ThorFrontGrammar.recordEdit v.raw p ts)
    (ThorFrontGrammar.initialDetails ts allDocs)
  return ThorFrontGrammar.finishDetails d

theorem details {img e forced v} (seen : observe img e forced = some v)
    (active : v.tags.active = true) (p : Packet) :
    v.details p = ThorFrontGrammar.details e.raw p := by
  have offset := (origin seen).2.2.2.1
  obtain ⟨tag,head,eq⟩ := Option.bind_eq_some_iff.mp seen
  cases eq
  simp only at active offset
  simp only [View.details,View.positions,ThorFrontGrammar.details,active,ite_true,offset]
  cases ThorFrontLex.scan (e.raw.drop (ThorFrontParse.fileStart e.raw)) (ThorFrontParse.fileStart e.raw) <;>
    simp only [bind,Option.bind_assoc,Option.bind_none,Option.bind_some,pure] <;> rfl

-- In particular, neither a parser failure nor a forbidden filename can
-- be converted to success by supplying a different stream.
def Agreement (img : Image) (e : Entry) (forced : Bool) : Prop :=
  let view := observe img e forced
  discover img e view = ThorFrontDiscovery.inspect img e ∧
  view.bind View.tree = ThorFrontGrammar.selectedFile (config img) img.testing forced e.name e.raw ∧
  ∀ v, view = some v →
    FileHeaders (config img) img.testing e.raw v.tags ∧
    v.tags.offset = ThorFrontParse.fileStart e.raw ∧ v.tags.offset ≤ e.raw.length ∧
    (v.tags.active = false → v.pieces = none) ∧
    (v.tags.active = true →
      (∀ p, v.details p = ThorFrontGrammar.details e.raw p) ∧
      (∀ ts, v.pieces.map join = some ts ↔ ThorC1Files.Grammar e.raw ts) ∧
      (v.issues ≠ [] → ∀ insert, v.surface insert = none) ∧
      (v.issues = [] → ∀ insert, v.surface insert = Surface.fragment ⟨thorMode e.name forced,insert⟩
        (Surface.atByte e.raw v.tags.offset false) (e.raw.drop v.tags.offset) true))

theorem agreement (img e forced) : Agreement img e forced := by
  refine ⟨discovery ..,parsing ..,?_⟩
  intro v seen
  obtain ⟨_,_,tags,pos,bound,inactive,body⟩ := origin seen
  exact ⟨tags,pos,bound,inactive,fun active =>
    ⟨details seen active,(body active).2,fun bad _ => by simp [View.surface,guard,List.isEmpty_iff,bad],
      resumed seen active⟩⟩

end Physical

-- The state and byte diagnostic laws hold for all windows. Only the ++
-- branch below has a direct native emission correspondence at this layer.
def ScannerLaws : Prop :=
  (∀ cfg testing raw events tags, Prologue.read cfg testing raw = some (events,tags) →
    tags.lines = events.tags.map Token.text ∧ tags.offset = events.packageAt ∧
    tags.offset ≤ raw.length ∧ ∀ t ∈ events.tags, t.pos + t.text.length ≤ tags.offset) ∧
  (∀ f : Option ThorPackage.FileTags → Option Bool, ¬ ∀ test,
    f (ThorFrontGrammar.readFileTags Prologue.target false (Prologue.sample test)) =
      (Prologue.read Prologue.target false (Prologue.sample test)).map (fun r => r.2.active)) ∧
  (∀ pos raw, Surface.issues pos raw = expected pos (collect raw.length raw) ∧
    Strict pos (Surface.issues pos raw)) ∧
  (∀ opt cur raw eof, Surface.issues cur.position.offset raw ≠ [] →
    Surface.fragment opt cur raw eof = none) ∧
  (∀ raw i j prev, ((raw.drop i).take j).foldl ThorC1Position.byte
    (Surface.atByte raw i prev).position = (Surface.atByte raw (i+j) prev).position) ∧
  (∀ thor prev s, (Surface.fragment ⟨thor,true⟩ ⟨s,prev⟩ [43,43,10] true).map Surface.Result.tokens =
    pair source ThorC15Scan.source thor prev s.offset)

theorem scannerLaws : ScannerLaws :=
  ⟨fun _ _ _ _ _ => Prologue.original, Prologue.requiresEvents, Surface.diagnostics,
    Surface.rejects,Surface.adjacent,Surface.increment⟩

theorem fromRequest (r : Request) (h argv dirs w) :
    Decisions ∧ ScannerLaws ∧
    (∀ prev pos (f : Bytes → Option Tokens), ¬ ∀ thor, f [43,43,10] = pair source ThorC15Scan.source thor prev pos) ∧
    match ThorC1Driver.launch r h argv dirs w with
    | none => ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = none ∨
        ThorC1Input.flags argv.flags = none
    | some result =>
      ∃ img flags, ThorShipReads.run w (ThorShipInput.snapshot argv dirs) = some img ∧
        ThorC1Input.load argv img.disk = some (img,flags) ∧
        ((flags.map ThorC1Input.encode).Sublist argv.flags ∧ ∀ f ∈ flags, f.1 ≠ "") ∧
        (∀ key d, ThorFrontFiles.value flags (.config key d) =
          some ((ThorC1Input.lookup key argv.flags).getD d)) ∧
        ThorC1Input.Target argv img ∧
        (∀ e, e ∈ img.disk ↔ ThorC1Input.Listed w dirs e) ∧
        result = ThorParsedDelivery.dispatch {r with flags} img h ∧
        ThorC1Driver.Claim {r with flags} img h ∧
        (∀ entry ∈ ThorFrontDiscovery.files img, File entry.raw ∧ ∀ forced, Physical.Agreement img entry forced) ∧
        ∀ obs, frontend img r.root flags = some obs →
          ∃ c fs, read img r.root flags = some (c,fs) ∧ Linked c fs obs := by
  obtain ⟨laws,base⟩ := ThorC15Driver.fromRequest r h argv dirs w
  refine ⟨laws,scannerLaws,requiresMode,?_⟩
  cases step : ThorC1Driver.launch r h argv dirs w <;> rw [step] at base
  · exact base
  · obtain ⟨img,f,a,b,c,d,e,g,hit,ok,lookup⟩ := base
    exact ⟨img,f,a,b,c,d,e,g,hit,ok,fun entry _ => ⟨file entry.raw,Physical.agreement img entry⟩,lookup⟩

end ThorC1ScanBoundary
