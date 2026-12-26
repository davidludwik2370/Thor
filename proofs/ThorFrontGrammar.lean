import ThorPackage
import ThorFrontParse

/- Relational source judgments. A lexical derivation is built from byte
   classes, comment delimiters and literal rules. None of its constructors
   requires a successful call to the file scanner. Positions count bytes. -/
namespace ThorFrontGrammar
open ThorInput ThorFrontLex ThorFrontParse
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def extendsWord (c : Nat) (cs w : Bytes) (p : Nat) (ts : Tokens) :=
  part c || (128 ≤ c && c ≤ 255) || extension c cs w p ts || manualBang c cs w

def richStart (c : Nat) (w : Bytes) :=
  (c == 34 || c == 96) && (w == [102] || w == [33,102])

def delimiter (c : Nat) := c == 34 || c == 39 || c == 96

def punctuation (c : Nat) :=
  [33,35,36,37,40,41,42,43,44,45,46,47,58,59,60,61,62,63,64,91,93,123,125,38,94,124,126].contains c

def ordinary (c : Nat) (cs : Bytes) : Prop :=
  (∀ bs, c = 47 → cs = 47::bs → False) ∧ (∀ bs, c = 47 → cs = 42::bs → False) ∧
  (∀ bs, c = 35 → cs = 33::bs → False)

def noTriple (q : Nat) (cs : Bytes) : Prop :=
  ∀ a b rest, cs = a::b::rest → (q != 39 && a == q && b == q) = false

def plain (c q : Nat) (triple : Bool) :=
  !(c == 0 || (!triple && q != 96 && c == 10)) && !(c == 92 && q != 96)

-- The state tracks only the spelling in progress, finished tokens and
-- delimiter context. The result index fixes the complete token sequence.
inductive Lexical : Bytes → Nat → Bytes → Tokens → Mode → Tokens → Prop where
  | endCode : Lexical [] p w ts .code (line p (flush p w ts)).reverse
  | endComment : Lexical [] p [] ts .comment (line p ts).reverse
  | joinStart : Lexical cs (p+1) [] (flush p w ts) .continuation out →
      Lexical (92::cs) p w ts .code out
  | joinPad : (c == 32 || c == 9 || c == 13) = true →
      Lexical cs (p+1) [] ts .continuation out → Lexical (c::cs) p [] ts .continuation out
  | joinLine : Lexical cs (p+1) [] ts .code out → Lexical (10::cs) p [] ts .continuation out
  | newlineComment : Lexical cs (p+1) [] (line p ts) .code out →
      Lexical (10::cs) p [] ts .comment out
  | commentByte : c ≠ 10 → c ≠ 0 → Lexical cs (p+1) [] ts .comment out →
      Lexical (c::cs) p [] ts .comment out
  | commentStart : Lexical cs (p+2) [] (flush p w ts) .comment out →
      Lexical (47::47::cs) p w ts .code out
  | hashComment : Lexical cs (p+2) [] (flush p w ts) .comment out →
      Lexical (35::33::cs) p w ts .code out
  | blockStart : Lexical cs (p+2) [] (flush p w ts) (.block 0) out →
      Lexical (47::42::cs) p w ts .code out
  | nest : Lexical cs (p+2) [] ts (.block (d+1)) out →
      Lexical (47::42::cs) p [] ts (.block d) out
  | unnest : Lexical cs (p+2) [] ts (.block d) out →
      Lexical (42::47::cs) p [] ts (.block (d+1)) out
  | closeBlock : Lexical cs (p+2) [] ts .code out →
      Lexical (42::47::cs) p [] ts (.block 0) out
  | blockByte : c ≠ 0 → (∀ bs, c = 47 → cs = 42::bs → False) →
      (∀ bs, c = 42 → cs = 47::bs → False) →
      Lexical cs (p+1) [] ts (.block d) out → Lexical (c::cs) p [] ts (.block d) out
  | escape : q ≠ 96 → Lexical cs (p+2) (e::92::w) ts (.quoted q triple) out →
      Lexical (92::e::cs) p w ts (.quoted q triple) out
  | quotedByte : plain c q triple = true → (c == q && !triple) = false →
      (∀ a b rest, cs = a::b::rest → (triple && c == q && a == q && b == q) = false) →
      Lexical cs (p+1) (c::w) ts (.quoted q triple) out →
      Lexical (c::cs) p w ts (.quoted q triple) out
  | close : plain q q false = true → literal q false (q::w).reverse = true →
      Lexical cs (p+1) [] (⟨(q::w).reverse,p-w.length⟩::ts) .code out →
      Lexical (q::cs) p w ts (.quoted q false) out
  | closeTriple : plain q q true = true → literal q true (q::q::q::w).reverse = true →
      Lexical cs (p+3) [] (⟨(q::q::q::w).reverse,p-w.length⟩::ts) .code out →
      Lexical (q::q::q::cs) p w ts (.quoted q true) out
  | wordByte : ordinary c cs → extendsWord c cs w p ts = true →
      Lexical cs (p+1) (c::w) ts .code out → Lexical (c::cs) p w ts .code out
  | whitespace : (c == 32 || c == 9 || c == 13) = true →
      Lexical cs (p+1) [] (flush p w ts) .code out → Lexical (c::cs) p w ts .code out
  | newline : Lexical cs (p+1) [] (line p (flush p w ts)) .code out →
      Lexical (10::cs) p w ts .code out
  | symbol : ordinary c cs → extendsWord c cs w p ts = false → punctuation c = true →
      Lexical cs (p+1) [] (⟨[c],p⟩::flush p w ts) .code out →
      Lexical (c::cs) p w ts .code out
  | single : delimiter c = true → richStart c w = false → noTriple c cs →
      Lexical cs (p+1) [c] (flush p w ts) (.quoted c false) out →
      Lexical (c::cs) p w ts .code out
  | triple : (c == 34 || c == 96) = true → richStart c w = false →
      Lexical cs (p+3) [c,c,c] (flush p w ts) (.quoted c true) out →
      Lexical (c::c::c::cs) p w ts .code out
  | interpolation : richStart c w = true →
      Rich cs inside (p+1) (beginString c) parts →
      Lexical cs (p+1+inside.length) [] (⟨(c::w).reverse ++ inside,p+1-(c::w).length⟩::ts) .code out →
      Lexical (c::(inside ++ cs)) p w ts .code out

theorem code {c cs} (p w ts) (a : ordinary c cs) :
    ThorFrontLex.lex (c::cs) p w ts .code =
      if extendsWord c cs w p ts then ThorFrontLex.lex cs (p+1) (c::w) ts .code
      else if richStart c w then ThorFrontLex.lex cs (p+1) (c::w) ts (.rich (beginString c))
      else if delimiter c then
        match cs with
        | x::y::xs =>
          if c != 39 && x == c && y == c then
            ThorFrontLex.lex xs (p+3) [y,x,c] (flush p w ts) (.quoted c true)
          else ThorFrontLex.lex (x::y::xs) (p+1) [c] (flush p w ts) (.quoted c false)
        | rest => ThorFrontLex.lex rest (p+1) [c] (flush p w ts) (.quoted c false)
      else if c == 32 || c == 9 || c == 13 then ThorFrontLex.lex cs (p+1) [] (flush p w ts) .code
      else if c == 10 then ThorFrontLex.lex cs (p+1) [] (line p (flush p w ts)) .code
      else if punctuation c then ThorFrontLex.lex cs (p+1) [] (⟨[c],p⟩::flush p w ts) .code
      else if c == 92 then ThorFrontLex.lex cs (p+1) [] (flush p w ts) .continuation
      else none := by
  match cs with
  | x::y::xs => exact ThorFrontLex.lex.eq_14 _ _ _ _ _ _ _ a.1 a.2.1 a.2.2
  | [] => exact ThorFrontLex.lex.eq_15 _ _ _ _ _ a.1 a.2.1 a.2.2 (by simp)
  | [_] => exact ThorFrontLex.lex.eq_15 _ _ _ _ _ a.1 a.2.1 a.2.2 (by simp)

theorem lexicalTotal {raw p w ts mode out} (h : Lexical raw p w ts mode out) :
    ThorFrontLex.lex raw p w ts mode = some out := by
  induction h with
  | joinStart _ ih => rw [code _ _ _ (by simp [ordinary])]; exact ih
  | joinLine _ ih => exact ih
  | joinPad a _ ih =>
    simp only [Bool.or_eq_true,beq_iff_eq] at a
    rcases a with (rfl|rfl)|rfl <;> exact ih
  | endCode => exact ThorFrontLex.lex.eq_1 _ _ _
  | endComment => exact ThorFrontLex.lex.eq_2 _ _ _
  | newlineComment _ ih => rw [ThorFrontLex.lex.eq_4]; exact ih
  | commentStart _ ih => rw [ThorFrontLex.lex.eq_11]; exact ih
  | hashComment _ ih => rw [ThorFrontLex.lex.eq_13]; exact ih
  | blockStart _ ih => rw [ThorFrontLex.lex.eq_12]; exact ih
  | nest _ ih => rw [ThorFrontLex.lex.eq_6]; exact ih
  | closeBlock _ ih => rw [ThorFrontLex.lex.eq_7]; exact ih
  | unnest _ ih => rw [ThorFrontLex.lex.eq_7]; simp [ih]
  | commentByte h z _ ih => rw [ThorFrontLex.lex.eq_5 _ _ _ _ _ h]; simp [z,ih]
  | blockByte z a b _ ih => rw [ThorFrontLex.lex.eq_8 _ _ _ _ _ _ a b]; simp [z,ih]
  | escape h _ ih => rw [ThorFrontLex.lex.eq_10]; simp [h,ih]
  | @quotedByte c q t cs p w ts out good notEnd no3 _ ih =>
    simp only [plain,Bool.and_eq_true,Bool.not_eq_true'] at good
    match cs with
    | [] =>
      rw [ThorFrontLex.lex.eq_9]
      simp only [good.1,good.2,notEnd,ite_false,Bool.false_eq_true]
      exact ih
    | [_] =>
      rw [ThorFrontLex.lex.eq_10]
      simp only [good.1,good.2,notEnd,ite_false,Bool.false_eq_true]
      exact ih
    | a::b::rest =>
      rw [ThorFrontLex.lex.eq_10]
      simp only [good.1,good.2,notEnd,no3 a b rest rfl,ite_false,Bool.false_eq_true]
      exact ih
  | @close q w cs _ _ _ good valid _ ih =>
    simp only [plain,Bool.and_eq_true,Bool.not_eq_true'] at good
    simp only [Bool.not_false] at good
    cases cs <;> first | rw [ThorFrontLex.lex.eq_9] | rw [ThorFrontLex.lex.eq_10]
    all_goals simp only [good.1,good.2,beq_self_eq_true,Bool.not_false,
      Bool.and_self,valid,ite_true,ite_false,Bool.false_eq_true]; exact ih
  | closeTriple good valid _ ih =>
    simp only [plain,Bool.and_eq_true,Bool.not_eq_true'] at good
    simp only [Bool.not_true] at good
    rw [ThorFrontLex.lex.eq_10]
    simp only [good.1,good.2,beq_self_eq_true,Bool.not_true,
      Bool.and_self,Bool.and_false,valid,ite_true,ite_false,Bool.false_eq_true]
    exact ih
  | wordByte a b _ ih => rw [code _ _ _ a,b]; exact ih
  | whitespace a _ ih =>
    simp only [Bool.or_eq_true,beq_iff_eq] at a
    rcases a with (rfl|rfl)|rfl <;> rw [code _ _ _ (by simp [ordinary])] <;> exact ih
  | newline _ ih => rw [code _ _ _ (by simp [ordinary])]; exact ih
  | @symbol c cs w p ts out a b d _ ih =>
    have x : (c == 34 || c == 96) = false ∧ delimiter c = false ∧
        (c == 32 || c == 9 || c == 13) = false ∧ (c == 10) = false := by
      simp [punctuation] at d
      simp [delimiter] <;> omega
    rw [code _ _ _ a,b,richStart,x.1,Bool.false_and,x.2.1,x.2.2.1,x.2.2.2,d]
    exact ih
  | @single c w cs p ts out a b d _ ih =>
    have e : extendsWord c cs w p ts = false ∧ ordinary c cs := by
      simp [delimiter] at a
      rcases a with (rfl|rfl)|rfl <;> exact ⟨rfl,by simp [ordinary]⟩
    rw [code _ _ _ e.2]
    simp only [e.1,b,a,Bool.false_eq_true,ite_false,ite_true]
    match cs with
    | x::y::xs => simp only [d x y xs rfl, Bool.false_eq_true,ite_false]; exact ih
    | [] | [_] => exact ih
  | triple a b _ ih =>
    simp only [Bool.or_eq_true,beq_iff_eq] at a
    rcases a with rfl|rfl <;> rw [code _ _ _ (by simp [ordinary])] <;>
      simp only [b,Bool.false_eq_true,ite_false] <;> exact ih
  | interpolation a b _ ih =>
    rw [code _ _ _ (by
      simp only [richStart,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at a
      rcases a.1 with rfl|rfl <;> simp [ordinary])]
    simp only [a, ite_true, richToken b]
    simp only [richStart,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at a
    rcases a.1 with rfl|rfl <;> exact ih


-- An import occupies exactly the bytes through its path. Its selection
-- belongs to the token stream, not the declaration's exported span.
def tok (s : String) (pos : Nat) : Token := ⟨word s,pos⟩

inductive Selection : Tokens → Tokens → Token → Prop where
  | last (a s) : isName a = true → Selection [a] [a] (tok ";" s)
  | more (a i xs ns semi) : isName a = true → Selection xs ns semi →
      Selection (a::tok "," i::xs) (a::ns) semi

theorem selected {xs ns semi} (rest : Tokens) (h : Selection xs ns semi) :
    importTail (xs ++ semi::rest) = some (ns,semi::rest) := by
  induction h with
  | last a s h =>
    rw [List.singleton_append, importTail.eq_1]
    rw [h]; rfl
  | more a i xs ns sep h _ ih =>
    rw [List.cons_append,List.cons_append,importTail.eq_1,h]
    change (importTail (xs ++ sep::rest) >>= fun (ys,ts) => some (a::ys,ts)) = _
    rw [ih]
    rfl

def importTree (k p : Token) (alias : Option Token) (attrs : List (String × String) := []) : Item :=
  ⟨annotated (build "Import" (k.pos,finish p) []
    ((alias.toList.map fun a => ("alias",extent a)) ++ [("path",extent p)])
    [("attributes",[])] (txt p) ((alias.map txt).getD "")) attrs⟩

structure PathToken (path : Token) : Prop where
  quote : path.text.head? = some 34
  noName : isName path = false
  noBlank : txt path ≠ "_"

inductive Imports : Tokens → Item → Prop where
  | plain (k path) : PathToken path →
      Imports [tok "import" k,path] (importTree (tok "import" k) path none)
  | star (k star path) : PathToken path →
      Imports [tok "import" k,tok "*" star,path] (importTree (tok "import" k) path none [("wildcard",toString star)])
  | alias (k a path) : (isName a || txt a == "_") = true → starts "*" [a] = false → PathToken path →
      Imports [tok "import" k,a,path] (importTree (tok "import" k) path (some a))

theorem imported {xs d} (h : Imports xs d) (n s : Nat) (tail : Tokens) :
    topLevel (n+1) (xs ++ tok ";" s::tail) = some (d,tok ";" s::tail) := by
  cases h with
  | plain k p h =>
    rw [List.cons_append,List.singleton_append,topLevel.eq_1]
    have noStar : starts "*" (p::tok ";" s::tail) = false := by
      have neq : p.text ≠ word "*" := by
        intro eq
        have q := h.quote
        rw [eq] at q
        contradiction
      exact beq_eq_false_iff_ne.mpr neq
    simp only [noStar,h.noName,Bool.false_or,beq_eq_false_iff_ne.mpr h.noBlank,Bool.false_eq_true,ite_false,h.quote]
    rfl
  | star k i p h =>
    rw [List.cons_append,List.cons_append,List.singleton_append,topLevel.eq_1]
    have starName : (isName (tok "*" i) || txt (tok "*" i) == "_") = false := rfl
    have starYes : starts "*" (tok "*" i::p::tok ";" s::tail) = true := rfl
    simp only [starName,starYes, Bool.false_eq_true,ite_false,ite_true,h.quote]
    rfl
  | alias k a p ha hn h =>
    have ns : starts "*" (a::p::tok ";" s::tail) = false := hn
    rw [List.cons_append,List.cons_append,List.singleton_append,topLevel.eq_1]
    simp only [ha,ite_true,h.quote,ns,Bool.false_eq_true,ite_false]
    rfl

inductive Picks : Tokens → Item → Prop where
  | plain (k path i xs ns) : PathToken path → (∃ s, Selection xs ns (tok ";" s)) →
      Picks (tok "import" k::path::tok "/" i::xs) (importTree (tok "import" k) path none (selection (tok "/" i) ns))
  | alias (k a path i xs ns) : (isName a || txt a == "_") = true → starts "*" [a] = false →
      PathToken path → (∃ s, Selection xs ns (tok ";" s)) →
      Picks (tok "import" k::a::path::tok "/" i::xs) (importTree (tok "import" k) path (some a) (selection (tok "/" i) ns))

theorem reposition {xs ns old} (h : Selection xs ns old) (s : Nat) : Selection xs ns (tok ";" s) := by
  induction h with
  | last a _ h => exact .last a s h
  | more a i xs ns _ h _ ih => exact .more a i xs ns _ h ih

theorem picked {xs d} (h : Picks xs d) (n s : Nat) (tail : Tokens) :
    topLevel (n+1) (xs ++ tok ";" s::tail) = some (d,tok ";" s::tail) := by
  cases h with
  | plain k p i xs ns hp names =>
    have noStar : starts "*" (p::tok "/" i::(xs ++ tok ";" s::tail)) = false := by
      have neq : p.text ≠ word "*" := by
        intro eq
        have q := hp.quote
        rw [eq] at q
        contradiction
      exact beq_eq_false_iff_ne.mpr neq
    obtain ⟨_,chosen⟩ := names
    rw [List.cons_append,List.cons_append,List.cons_append,topLevel.eq_1]
    simp only [noStar,hp.noName,Bool.false_or,beq_eq_false_iff_ne.mpr hp.noBlank,
        Bool.false_eq_true,ite_false,hp.quote]
    change (importTail (xs ++ tok ";" s::tail) >>= fun (ys,rest) =>
      some (importTree (tok "import" k) p none (selection (tok "/" i) ys),rest)) = _
    rw [selected tail (reposition chosen s)]
    rfl
  | alias k a p i xs ns ha noStar hp names =>
    have star : starts "*" (a::p::tok "/" i::(xs ++ tok ";" s::tail)) = false := noStar
    obtain ⟨_,chosen⟩ := names
    simp only [List.cons_append,topLevel.eq_1,ha,ite_true,star,hp.quote]
    change (importTail (xs ++ tok ";" s::tail) >>= fun (ys,rest) =>
      some (importTree (tok "import" k) p (some a) (selection (tok "/" i) ys),rest)) = _
    rw [selected tail (reposition chosen s)]
    rfl

-- Comma-separated binders consume the first colon exactly once.
-- A marker belongs to its own non-discard binder. Keep source order
-- even for partially scoped groups. File declarations require no markers.
inductive Names : Tokens → Tokens → List Nat → Prop where
  | one (x i) : (isName x || txt x == "_") = true → Names [x,tok ":" i] [x] []
  | many (x i) {xs more marks} : (isName x || txt x == "_") = true → Names xs more marks →
      Names (x::tok "," i::xs) (x::more) marks
  | owner (x j i) : isName x = true → Names [x,tok "~" j,tok ":" i] [x] [j]
  | owners (x j i) {xs more marks} : isName x = true → Names xs more marks →
      Names (x::tok "~" j::tok "," i::xs) (x::more) (j::marks)

theorem group {xs names marks} (h : Names xs names marks) (tail : Tokens) :
    nameGroup (xs ++ tail) = some (names,marks,tail) := by
  induction h with
  | one x i hx =>
    rw [List.cons_append,List.singleton_append,nameGroup.eq_def]
    simp only [hx]
    rfl
  | many x i hx _ ih =>
    rw [List.cons_append,List.cons_append,nameGroup.eq_def]
    simp only [hx]
    change (nameGroup _ >>= fun (ys,ms,rest) => some (x::ys,ms,rest)) = _
    rw [ih]
    rfl
  | owner x j i hx =>
    rw [List.cons_append,List.cons_append,List.singleton_append,nameGroup.eq_def]
    simp only [hx]
    rfl
  | owners x j i hx _ ih =>
    rw [List.cons_append,List.cons_append,List.cons_append,nameGroup.eq_def]
    simp only [hx]
    change (nameGroup _ >>= fun (ys,ms,rest) => some (x::ys,j::ms,rest)) = _
    rw [ih]
    rfl

def regular (t : Token) : Prop :=
  txt t ≠ "@" ∧ txt t ≠ "when" ∧ txt t ≠ "foreign" ∧ txt t ≠ "import" ∧ txt t ≠ "#"

theorem declared {x y xs names rhs endTokens v} (n i : Nat)
    (first : regular x) (named : isName x = true) (grouped : Names (x::y::xs) names [])
    (read : value rhs.length rhs = some (v,endTokens))
    (stop : (names.length > 1 && starts "," endTokens) = false) :
    topLevel (n+1) ((x::y::xs) ++ tok ":" i::rhs) =
      (declItem names none (some (tok ":" i)) [v.tree] >>= fun d => some (d,endTokens)) := by
  have parsed := group grouped (tok ":" i::rhs)
  rw [List.cons_append,List.cons_append] at parsed
  rw [List.cons_append,List.cons_append,topLevel.eq_1]
  obtain ⟨h1,h2,h3,h4,h5⟩ := first
  simp only [beq_eq_false_iff_ne.mpr h1,beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3,beq_eq_false_iff_ne.mpr h4,beq_eq_false_iff_ne.mpr h5,
    Bool.false_and,Bool.false_eq_true,ite_false,parsed,Option.pure_def]
  have colon : starts ":" (tok ":" i::rhs) = true := rfl
  have sep : expect ":" (tok ":" i::rhs) = some (tok ":" i,rhs) := rfl
  simp only [bind,Option.bind_some,colon,Bool.not_true,Bool.false_eq_true,ite_false,sep,named,
    guard,ite_true,pure,read,stop]


open ThorIndexFrontend (Wire)
open ThorFrontResolve (Binding interval ancestors)

-- Single-file observations under default configuration. Read condition
-- tokens from the source, never from an expected resolver answer.
def wordsAt (src : Bytes) (span : Nat × Nat) : Option (List String) := do
  let ts ← scan ((src.drop span.1).take (span.2 - span.1)) span.1
  let words := (join ts).map txt
  return if words.getLast? == some ";" then words.dropLast else words

def defaultNat (src : Bytes) (w : Wire) (ds : List Binding) (key : String) : Option Nat := do
  let [b] := ThorFrontResolve.matching ds key | none
  guard (b.frame == 0 && ThorFrontFrames.upId w b.decl == 0)
  let [x,":",":","#","config","(",_,",",v,")"] ← wordsAt src (interval w b.decl) | none
  guard (x == key)
  v.toNat?

def condition (src : Bytes) (w : Wire) (ds : List Binding) (j : Nat) : Option Bool := do
  let r ← w[j]?
  let pos ← r.wire.roles.lookup "cond"
  match ← wordsAt src pos with
  | ["true"] => some true
  | ["false"] => some false
  | [key,op,val] =>
    let a ← defaultNat src w ds key
    let b ← val.toNat?
    match op with
    | "==" => some (a == b)
    | "!=" => some (a != b)
    | _ => none
  | _ => none

def enabled (src : Bytes) (w : Wire) (ds : List Binding) (b : Binding) : Option Bool := do
  let site := interval w b.decl
  for j in (ancestors w w.length b.decl).reverse do
    if ThorFrontFrames.tag w j == "When" then
      let r ← w[j]?
      let span ← r.wire.roles.lookup "body"
      let on ← condition src w ds j
      if decide (span.1 ≤ site.1 ∧ site.2 ≤ span.2) != on then return false
  return true

def register (test : Binding → Option Bool) : List Binding → Option (List Binding)
  | [] => some []
  | x::xs => do
    let on ← test x
    let rest ← register test xs
    return if on then x::rest else rest

theorem registered {test ds live} (ok : register test ds = some live) :
    live = ds.filter (fun b => test b == some true) ∧ ∀ b ∈ ds, test b ≠ none := by
  induction ds generalizing live with
  | nil => simp [register] at ok; simp [ok]
  | cons b ds ih =>
    cases hb : test b with
    | none => simp [register,hb] at ok
    | some flag =>
      cases hr : register test ds with
      | none => simp [register,hb,hr] at ok
      | some rest =>
        obtain ⟨rfl,h⟩ := ih hr
        cases flag <;> simp [register,hb,hr] at ok <;> simp [← ok,hb] <;> exact h

def configured (src : Bytes) (p : ThorFrontResolve.Input) :
    Option (List ThorFrontResolve.Observation) := do
  let w := ThorFrontResolve.rows p
  let a := ThorFrontFrames.build w w.length
  let l := ThorFrontResolve.links p
  let ds := ThorFrontResolve.bindings w a l p.promoted
  let live ← register (enabled src w ds) ds
  return ThorFrontResolve.observations p w a l live


-- Rules for a single-token value before a declaration terminator. These
-- exclude special forms at each dispatch point, independently of parsing.
structure Simple (t : Token) : Prop where
  live : t.text ≠ word "fn" ∧ t.text ≠ word "proc" ∧ t.text ≠ word "switch" ∧ t.text ≠ word "#"
  head : txt t ≠ "#" ∧ txt t ≠ "proc" ∧ txt t ≠ "["
  ty : ["struct","union","matrix","bit_field","distinct","map","enum","bit_set","[","^"].contains (txt t) = false
  ordinary : txt t ≠ "$" ∧ txt t ≠ "cast" ∧ txt t ≠ "transmute" ∧ txt t ≠ "---" ∧
    txt t ≠ "auto_cast" ∧ txt t ≠ "context" ∧ txt t ≠ "."
  plain : pieces t = none

inductive Scalar (t : Token) : Tree → Prop where
  | ref : isName t = true → Scalar t (nameTree t)
  | lit : isName t = false → txt t ≠ "_" → txt t ≠ "{" →
      number t.text = some k → Scalar t (build "Literal" (extent t) (op := k))
  | quoted : isName t = false → txt t ≠ "_" → txt t ≠ "{" →
      number t.text = none → (t.text.head? = some 34 ∨ t.text.head? = some 96) →
      Scalar t (build "Literal" (extent t) (op := "string"))

inductive Stop : Token → Prop where
  | semi (i) : Stop (tok ";" i)
  | close (i) : Stop (tok "}" i)

theorem stopAtom (moreTypes : TypeReader) {t v} (h : Simple t) (a : Scalar t v) (r s : Read) {stop} (mark : Stop stop) (tail) :
    atom moreTypes r s (t::stop::tail) = some (v,stop::tail) := by
  obtain ⟨_,⟨hh,_,hl⟩,_,⟨a1,a2,a3,a4,a5,a6,a7⟩,plain⟩ := h
  have stop : starts "[" (stop::tail) = false := by cases mark <;> rfl
  rw [atom.eq_2]
  simp only [beq_eq_false_iff_ne.mpr a1, beq_eq_false_iff_ne.mpr a2, beq_eq_false_iff_ne.mpr a3,
    beq_eq_false_iff_ne.mpr a4,beq_eq_false_iff_ne.mpr a5,beq_eq_false_iff_ne.mpr a6,
    beq_eq_false_iff_ne.mpr a7,stop,Bool.and_false, Bool.or_self, Bool.false_eq_true,
    ite_false,plain]
  cases a with
  | ref yes => simp [yes]
  | lit no blank brace num => simp [no,blank,brace,hl,hh,num]
  | quoted no blank brace num which =>
    cases which with
    | inl q | inr q => simp [no,blank,brace,hl,hh,num,q]

theorem stopExpr {t v} (h : Simple t) (a : Scalar t v) {stop} (mark : Stop stop) (tail) :
    ∀ reader, exprUsing reader (expressionFuel (t::stop::tail)) {} 1 (t::stop::tail) = some (v,stop::tail) := by
  have positive : ∀ (xs : Tokens) (n : Nat), 0 < n →
      0 < xs.foldl (fun b x => b + (if x.text.head? == some 102 &&
        x.text[1]?.any (fun c => c == 33 || c == 34 || c == 96) then x.text.length else 1)) n := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => intro n hn; rw [List.foldl_cons]; apply ih; omega
  have pos : 0 < expressionFuel (t::stop::tail) := positive _ _ (by decide)
  obtain ⟨f,pr,sw,ha⟩ := h.live
  intro reader
  cases eq : expressionFuel (t::stop::tail) with
  | zero => omega
  | succ n =>
    rw [exprUsing.eq_2]
    simp only [starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,
      beq_eq_false_iff_ne.mpr pr, beq_eq_false_iff_ne.mpr sw, beq_eq_false_iff_ne.mpr ha,
      Bool.false_and,Bool.or_self,Bool.false_eq_true,ite_false,stopAtom reader.explicitType h a _ _ mark]
    cases mark <;> rfl



theorem scalarAtom (moreTypes : TypeReader) {t v} (h : Simple t) (a : Scalar t v) (r s : Read) (i tail) :
    atom moreTypes r s (t::tok ";" i::tail) = some (v,tok ";" i::tail) :=
  stopAtom moreTypes h a r s (.semi i) tail

theorem scalarExpr {t v} (h : Simple t) (a : Scalar t v) (i tail) :
    expression (t::tok ";" i::tail) = some (v,tok ";" i::tail) :=
  stopExpr h a (.semi i) tail _

-- The second colon fixes mutability, and the first identifier fixes the
-- start and the separator's source mapping, even for grouped names.
def constant (x : Token) (more : Tokens) (v : Tree) (j : Nat) : Item :=
  let names := x::more
  let tree := build "Declaration" (x.pos,v.span.2) (names.map nameTree ++ [v]) []
    [("attributes",[]),("names",names.map extent),("values",[v.span])]
  let .node r cs fs info := tree
  ⟨.node r cs fs {info with separators := [(x.pos,j,j+1)], mutableName := false}⟩

theorem constantItem (x more v j) :
    declItem (x::more) none (some (tok ":" j)) [v] = some (constant x more v j) := by
  simp only [declItem, Option.toList_none, List.append_nil]
  rfl

-- Read a signature, the body and the source positions independently. The
-- type and block of a zero-argument procedure do not consume a following
-- declaration, even with a run of directives before the keyword.
def nullary (k r : Nat) : Tree :=
  build "ProcedureType" (k,r+1) [build "Fields" (r,r)] [("params",(r,r))]

def procedure (k r left right : Nat) (body : List Tree) : Tree :=
  let ty := nullary k r
  let block := build "Block" (left,right+1) body
  build "Procedure" (k,right+1) [ty,block] [("body",block.span),("type",ty.span)] [("where",[])]

-- An arbitrary nonempty list of typed, individually named parameters.
-- Syntactic exclusions distinguish name tokens from type constructors,
-- calling conventions, modifiers, defaults and other dispatch forms.
structure BinderName (x : Token) : Prop where
  valid : isName x = true
  bare : txt x ≠ "using" ∧ txt x ≠ "#" ∧ txt x ≠ "$"
  openField : x.text ≠ word ")"

theorem binderHead {x} (h : BinderName x) (j rest n) :
    paramNames (n+1) (x::tok ":" j::rest) = some ([nameTree x],rest) := by
  obtain ⟨yes,⟨a,b,c⟩,_⟩ := h
  rw [paramNames.eq_1]
  simp only [unmodified.eq_1,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
    beq_eq_false_iff_ne.mpr c,yes,Bool.false_and,Bool.true_or,Bool.false_eq_true,ite_false]
  rfl

structure TypeName (t : Token) : Prop where
  valid : isName t = true
  bare : ["typeid","..","matrix","#","bit_field","[","distinct","map","set","bit_set",
    "proc","fn","$","^","enum","struct","union"].contains (txt t) = false
  ordinary : t.text ≠ word ">" ∧ t.text ≠ word "=" ∧ t.text ≠ word ".." ∧ t.text ≠ word "!" ∧ t.text ≠ word "("

theorem typeNameRead {t} (h : TypeName t) (n stop rest)
    (a : stop.text ≠ word ".") (b : stop.text ≠ word "(") :
    typeTree (n+1) (t::stop::rest) = some (nameTree t,stop::rest) := by
  obtain ⟨yes,hh,_⟩ := h
  simp at hh
  rw [typeTree.eq_1]
  rcases hh with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  simp [*,expect]
  rfl

structure Formal where
  x : Token
  colon : Nat
  ty : Token
  binder : BinderName x
  typ : TypeName ty

def Formal.item (p : Formal) : Item := ⟨fieldNode [nameTree p.x] (nameTree p.ty)⟩

def formals (p : Formal) : List (Nat × Formal) → Tokens
  | [] => [p.x,tok ":" p.colon,p.ty]
  | (i,q)::qs => p.x::tok ":" p.colon::p.ty::tok "," i::formals q qs

def formalItems (p : Formal) (ps : List (Nat × Formal)) :=
  p.item :: ps.map (fun pair => pair.2.item)

def finishFields (readTy : TypeReader) (readVal : StatementReader) (fuel : Nat)
    (field : Item) (ts : Tokens) : Option (List Item × Token × Tokens) := do
  if let some (_,more) := expect "," ts then
    let (fs,close,tail) ← fieldItems readTy readVal ")" true fuel more
    return (field::fs,close,tail)
  let (close,tail) ← expect ")" ts
  return ([field],close,tail)

theorem formalHead (n : Nat) (readVal : StatementReader) (p : Formal) (stop : Token) (tail fuel)
    (dot : stop.text ≠ word ".") (call : stop.text ≠ word "(") (eq : stop.text ≠ word "=") :
    fieldItems (typeTree (n+1)) readVal ")" true (fuel+1)
      (p.x::tok ":" p.colon::p.ty::stop::tail) =
    finishFields (typeTree (n+1)) readVal fuel p.item (stop::tail) := by
  have a := p.binder.openField
  obtain ⟨b,c,d,_⟩ := p.typ.ordinary
  have ty := typeNameRead p.typ n stop tail dot call
  simp only [fieldItems.eq_2,
    expect.eq_2,beq_eq_false_iff_ne.mpr a,Bool.false_eq_true,ite_false,ite_true,
    List.length_cons,binderHead p.binder,starts,List.head?_cons,Option.any_some,
    beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d,
    ty,Bool.and_false,Bool.or_self,Option.bind_some,bind,pure,beq_eq_false_iff_ne.mpr eq]
  have take : (p.x::tok ":" p.colon::p.ty::stop::tail).take
      ((p.ty::stop::tail).length+1+1-(p.ty::stop::tail).length) = [p.x,tok ":" p.colon] := by
    rw [show (p.ty::stop::tail).length+1+1-(p.ty::stop::tail).length = 2 by omega]
    rfl
  simp only [List.length_cons] at take
  obtain ⟨u,h,_⟩ := p.binder.bare
  simp only [take,fieldEdits,List.any_cons,beq_eq_false_iff_ne.mpr h,
    beq_eq_false_iff_ne.mpr u,Bool.false_and,Bool.false_eq_true,ite_false]
  have flags : fieldFlags [p.x, tok ":" p.colon] = [] := by
    simp [fieldFlags,h]
  simp only [flags]
  rfl

theorem formalRead (n : Nat) (readVal : StatementReader) (p : Formal) (ps : List (Nat × Formal)) (r tail)
    {fuel} (enough : ps.length < fuel) :
    fieldItems (typeTree (n+1)) readVal ")" true fuel (formals p ps ++ tok ")" r::tail) =
      some (formalItems p ps,tok ")" r,tail) := by
  induction ps generalizing p fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [formals,List.cons_append,List.nil_append]
      rw [formalHead]
      · rfl
      all_goals change word ")" ≠ _; decide
  | cons pair ps ih =>
    obtain ⟨i,q⟩ := pair
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [formals,List.cons_append]
      rw [formalHead]
      · change (fieldItems (typeTree (n+1)) readVal ")" true fuel
          (formals q ps ++ tok ")" r::tail) >>= fun (fs,cl,rest) =>
            some (p.item::fs,cl,rest)) = _
        rw [ih q (by simp at enough; omega)]
        rfl
      all_goals change word "," ≠ _; decide

theorem formalLength (p : Formal) (ps : List (Nat × Formal)) : ps.length ≤ (formals p ps).length := by
  induction ps generalizing p with
  | nil => exact Nat.zero_le _
  | cons pair ps ih =>
    obtain ⟨_,q⟩ := pair
    specialize ih q
    simp only [formals,List.length_cons]
    omega

def typedSignature (k r : Nat) (p : Formal) (ps) (t : Token) :=
  let args := build "Fields" (p.x.pos,r) ((formalItems p ps).map Item.tree)
  let out := build "Fields" (extent t) [fieldNode [] (nameTree t)]
  build "ProcedureType" (k,finish t) [args,out] [("params",args.span),("results",out.span)]

theorem signatureRead (n) (readVal : StatementReader) (kw : Token) (l p ps r arrow)
    {t} (h : TypeName t) (a tail) :
    signatureWith (typeTree (n+1)) readVal kw
      (tok "(" l::(formals p ps ++ tok ")" r::tok "->" arrow::t::tok "{" a::tail)) =
    some (Item.mk (typedSignature kw.pos r p ps t),tok "{" a::tail) := by
  let ts := formals p ps ++ tok ")" r::tok "->" arrow::t::tok "{" a::tail
  have hd : ts.head? = some p.x := by cases ps <;> rfl
  have named : (paramNames ts.length ts).isSome = true := by
    unfold ts
    cases ps <;> simp only [formals,List.cons_append,List.length_cons,binderHead p.binder] <;> rfl
  have read : fieldItems (typeTree (n+1)) readVal ")" true (ts.length+1) ts =
      some (formalItems p ps,tok ")" r,tok "->" arrow::t::tok "{" a::tail) :=
    formalRead n readVal p ps r _ (by unfold ts; rw [List.length_append]; have := formalLength p ps; omega)
  have ty := typeNameRead h n (tok "{" a) tail
    (by change word "{" ≠ _; decide) (by change word "{" ≠ _; decide)
  change signatureWith _ _ _ (tok "(" l::ts) = _
  simp only [signatureWith,show (tok "(" l::ts).head?.filter (fun t => t.text.head? == some 34 || t.text.head? == some 96) = none from rfl,
    Option.isSome_none,Bool.false_eq_true,ite_false,show expect "(" (tok "(" l::ts) = some (tok "(" l,ts) from rfl,
    bind,Option.bind_some,named,read,hd,show expect "->" (tok "->" arrow::t::tok "{" a::tail) =
      some (tok "->" arrow,t::tok "{" a::tail) from rfl,
    show expect "!" (t::tok "{" a::tail) = none by simp [expect,h.ordinary.2.2.2.1],
    show expect "(" (t::tok "{" a::tail) = none by simp [expect,h.ordinary.2.2.2.2],ty,pure]
  rfl

inductive Ending : Tokens → Nat → Tokens → Prop where
  | direct (b tail) : Ending (tok "}" b::tail) b tail
  | separated (i b tail) : Ending (tok ";" i::tok "}" b::tail) b tail

structure ResultWord (t : Token) (v : Tree) : Prop where
  simple : Simple t
  scalar : Scalar t v
  value : t.text ≠ word ";" ∧ t.text ≠ word "}"

theorem lastExpr {t v rest b tail} (h : ResultWord t v) (term : Ending rest b tail) (reader) :
    resultList (exprUsing reader (expressionFuel (t::rest)) {}) (t::rest).length (t::rest) =
    some ([v],rest) := by
  cases term with
  | direct b tail =>
    rw [List.length_cons,resultList.eq_2,stopExpr h.simple h.scalar (.close b)]
    rfl
  | separated i b tail =>
    rw [List.length_cons,resultList.eq_2,stopExpr h.simple h.scalar (.semi i)]
    rfl

theorem explicitRead {t v rest b tail} (h : ResultWord t v) (term : Ending rest b tail)
    (n : Nat) (implicitTail : Bool) (i) :
    statement (n+1) implicitTail (tok "return" i::t::rest) =
      some (Item.mk (ret i v.span.2 [v]),rest) := by
  have bd : boundary (t::rest) = false := by simp [boundary,starts,h.value.1,h.value.2]
  let reader := literalReader (fun f => blockWith (statement n f))
  cases implicitTail <;>
    change (if boundary (t::rest) then some (Item.mk (ret i (i+6) []),t::rest) else do
      let (xs,after) ← resultList (exprUsing reader (expressionFuel (t::rest)) {}) (t::rest).length (t::rest)
      return (Item.mk (ret i (← xs.getLast?).span.2 xs),after)) = _
  all_goals rw [bd,lastExpr h term]; rfl

structure TailWord (t : Token) (v : Tree)  : Prop extends ResultWord t v where
  plain : ["@","switch","#","{","if","when","for","defer","return","using","break","continue"].contains (txt t) = false

theorem implicitRead {t v rest b tail} (h : TailWord t v) (term : Ending rest b tail)
    (n : Nat) :
    statement (n+1) true (t::rest) =
      some (Item.mk (ret v.span.1 v.span.2 [v]),rest) := by
  have plain := h.plain
  simp at plain
  rcases plain with ⟨a,b',c,d,e,f,g,i,j,k,l,m⟩
  have group : nameGroup (t::rest) = none := by
    cases term <;> rw [nameGroup.eq_def] <;> dsimp only <;> cases (isName t || txt t == "_") <;> rfl
  have read := lastExpr h.toResultWord term (literalReader (fun f => blockWith (statement n f)))
  rw [statement.eq_2]
  cases term with
  | direct => cases tail <;> simp [stmt,simpleWith, *] at * <;> try rw [read]
              all_goals rfl
  | separated => simp [stmt,simpleWith, *] at *; rfl

-- The statement reader leaves the terminator. The enclosing block owns
-- both the optional semicolon and the closing brace.
theorem oneReturn {rest b tail} (term : Ending rest b tail)
    (n : Nat) (flag : Bool) (x : Token) (xs out a)
    (start : x.text ≠ word "}")
    (read : statement (n+1) flag (x::xs) = some (Item.mk out,rest)) :
    block (n+1) flag (tok "{" a::x::xs) =
      some (Item.mk (build "Block" (a,b+1) [out]),tail) := by
  have first : expect "}" (x::xs) = none := by simp [expect,start]
  change (do
    let (items,r,after) ← statements (statement (n+1) flag) ((x::xs).length+1) (x::xs)
    return (Item.mk (build "Block" (a,finish r) (items.map Item.tree)),after)) = _
  rw [statements.eq_2,first]
  simp only [read]
  cases term <;> rfl

inductive Closing : Tokens → Nat → Prop where
  | direct (b) : Closing [tok "}" b] b
  | separated (i b) : Closing [tok ";" i,tok "}" b] b

theorem endingAppend {xs b} (h : Closing xs b) (tail) : Ending (xs ++ tail) b tail := by
  cases h with
  | direct => exact .direct _ _
  | separated => exact .separated _ _ _

inductive Returns : Bool → Tokens → Nat → Tree → Prop where
  | explicit (flag i) : ResultWord t v → Closing xs b →
      Returns flag (tok "return" i::t::xs) b (ret i v.span.2 [v])
  | implicit : TailWord t v → Closing xs b → Returns true (t::xs) b (ret v.span.1 v.span.2 [v])

theorem returnBlock {flag xs b out} (h : Returns flag xs b out) (n a tail) :
    block (n+1) flag (tok "{" a::(xs ++ tail)) =
      some (Item.mk (build "Block" (a,b+1) [out]),tail) := by
  cases h with
  | explicit flag i val cl =>
    exact oneReturn (endingAppend cl tail) n flag _ _ _ a (by change word "return" ≠ _; decide)
      (explicitRead val (endingAppend cl tail) n flag i)
  | implicit val cl =>
    exact oneReturn (endingAppend cl tail) n true _ _ _ a val.value.2
      (implicitRead val (endingAppend cl tail) n)

def callable (flag : Bool) (k : Nat) := if flag then tok "fn" k else tok "proc" k

def typedProcedure (k r : Nat) (p : Formal) (ps) (t : Token) (a b : Nat) (result : Tree) :=
  let sig := typedSignature k r p ps t
  let body := build "Block" (a,b+1) [result]
  build "Procedure" (k,b+1) [sig,body] [("body",body.span),("type",sig.span)] [("where",[])]

theorem procedureRead {flag xs b out t} (h : TypeName t) (body : Returns flag xs b out)
    (n depth k l p ps r arrow a tail) :
    valueWith (block (depth+1)) (n+1)
      (callable flag k::tok "(" l::(formals p ps ++ tok ")" r::tok "->" arrow::t::tok "{" a::(xs ++ tail))) =
    some (Item.mk (typedProcedure k r p ps t a b out),tail) := by
  let ts := formals p ps ++ tok ")" r::tok "->" arrow::t::tok "{" a::(xs ++ tail)
  let reader := valueWith (block (depth+1)) n
  have sig := signatureRead ts.length reader (callable flag k) l p ps r arrow h a (xs ++ tail)
  have read := returnBlock body depth a tail
  dsimp only [ts,reader] at sig
  rw [valueWith.eq_2]
  unfold readValue
  simp only [List.length_cons,sig,bind,Option.bind_some]
  have mode : (txt (callable flag k) == "fn") = flag := by cases flag <;> rfl
  rw [mode]
  suffices done : (block (depth+1) flag (tok "{" a::(xs ++ tail)) >>= fun (it,after) =>
      some (Item.mk (build "Procedure" (k,it.tree.span.2) [typedSignature k r p ps t,it.tree]
        [("body",it.tree.span),("type",(typedSignature k r p ps t).span)] [("where",[])]),after)) = some (Item.mk (typedProcedure k r p ps t a b out),tail) by
    cases flag <;> exact done
  rw [read]
  rfl

open ThorFrontParser (Context rank)

-- A subterm judgment carries precedence and range context. Its meaning
-- does not depend on a reader, a choice of fuel or a candidate AST.
abbrev Subterm := Context → Nat → Tokens → Tree → Tokens → Prop
def Realizes (e : Subterm) (readTerm : Nested) : Prop :=
  ∀ ⦃c lo ts v rest⦄, e c lo ts v rest → readTerm c lo ts = some (v,rest)

def keyed (a b : Tree) :=
  build "FieldValue" (a.span.1,b.span.2) [a,b] [("field",a.span),("value",b.span)]

-- Argument lists, compound elements and enumeration members use the
-- same positional and named syntax, including the trailing comma.
inductive ArgEnd where
  | paren | brace | square

def ArgEnd.mark : ArgEnd → String
  | .paren => ")"
  | .brace => "}"
  | .square => "]"

inductive Actuals (endAt : ArgEnd) (e : Subterm) (c : Context) :
    Tokens → List Tree → Nat → Tokens → Prop where
  | empty (i tail) : Actuals endAt e c (tok endAt.mark i::tail) [] i tail
  | last {x : Token} : x.text ≠ word endAt.mark → x.text ≠ word ".." →
      e c 1 (x::xs) a (tok endAt.mark i::tail) → Actuals endAt e c (x::xs) [a] i tail
  | more {x : Token} {xs rest : Tokens} : x.text ≠ word endAt.mark → x.text ≠ word ".." →
      e c 1 (x::xs) a (tok "," j::rest) → rest.length ≤ xs.length →
      Actuals endAt e c rest vs i tail → Actuals endAt e c (x::xs) (a::vs) i tail
  | named {x : Token} (j) : x.text ≠ word endAt.mark → x.text ≠ word ".." →
      e c 1 (x::xs) a (tok "=" j::rhs) → e c 1 rhs b (tok endAt.mark i::tail) →
      Actuals endAt e c (x::xs) [keyed a b] i tail
  | namedMore {x : Token} {xs rest : Tokens} (j k) : x.text ≠ word endAt.mark → x.text ≠ word ".." →
      e c 1 (x::xs) a (tok "=" j::rhs) → e c 1 rhs b (tok "," k::rest) →
      rest.length ≤ xs.length → Actuals endAt e c rest vs i tail → Actuals endAt e c (x::xs) (keyed a b::vs) i tail

theorem actualsRead {endAt e r c ts vs i tail} (reads : Realizes e r)
    (h : Actuals endAt e c ts vs i tail) {n} (fuel : ts.length < n) :
    arguments (r c) endAt.mark n ts = some (vs,none,tok endAt.mark i,tail) := by
  induction h generalizing n with
  | empty i tail => cases n with
    | zero => omega
    | succ n => cases endAt <;> rfl
  | last close spread a =>
    cases n with
    | zero => omega
    | succ n =>
      rw [arguments.eq_2]
      simp only [expect.eq_2,beq_eq_false_iff_ne.mpr close,beq_eq_false_iff_ne.mpr spread,
        Bool.false_eq_true,ite_false,ite_self,Option.map_none,Option.getD_none,reads a]
      cases endAt <;> rfl
  | more close spread a len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      have later := ih (n := n) (by omega)
      rw [arguments.eq_2]
      simp only [expect.eq_2,beq_eq_false_iff_ne.mpr close,beq_eq_false_iff_ne.mpr spread,
        Bool.false_eq_true,ite_false,ite_self,Option.map_none,Option.getD_none,reads a]
      change (arguments (r c) endAt.mark n _ >>= _) = _
      rw [later]
      cases endAt <;> rfl
  | named j close spread a b =>
    cases n with
    | zero => omega
    | succ n =>
      rw [arguments.eq_2]
      simp only [expect.eq_2,beq_eq_false_iff_ne.mpr close,beq_eq_false_iff_ne.mpr spread,
        Bool.false_eq_true,ite_false,ite_self,Option.map_none,Option.getD_none,reads a]
      change (r c 1 _ >>= _) = _
      rw [reads b]
      cases endAt <;> rfl
  | namedMore j k close spread a b len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      have later := ih (n := n) (by omega)
      rw [arguments.eq_2]
      simp only [expect.eq_2,beq_eq_false_iff_ne.mpr close,beq_eq_false_iff_ne.mpr spread,
        Bool.false_eq_true,ite_false,ite_self,Option.map_none,Option.getD_none,reads a]
      change (r c 1 _ >>= _) = _
      rw [reads b]
      change (arguments (r c) endAt.mark n _ >>= _) = _
      rw [later]
      cases endAt <;> rfl

structure PostEnd (t : Token) : Prop where
  call : t.text ≠ word "("
  literal : t.text ≠ word "{"
  index : t.text ≠ word "["
  branch : ["or_panic","or_return","or_break","or_continue"].contains (txt t) = false
  deref : t.text ≠ word "^"
  dot : t.text ≠ word "."
  arrow : t.text ≠ word "->"

def invoked (x : Tree) (vs : List Tree) (i : Nat) :=
  let call := build "Call" (x.span.1,i+1) (x::vs) [("callee",x.span)] [("args",vs.map Tree.span)]
  let .node row _ _ _ := x
  if row.kind == "Selector" && row.op == "->" then build "Other" call.span [x,call] else call

def indexed (x i : Tree) (j : Nat) :=
  build "Index" (x.span.1,j+1) [x,i] [("expr",x.span),("index",i.span)]

def fieldOf (x : Tree) (t : Token) :=
  build "Selector" (x.span.1,finish t) [x,nameTree t] [("expr",x.span),("field",extent t)] [] "."

def sliced (x : Tree) (lo hi : Option Tree) (j : Nat) :=
  let roles := [("expr",x.span)] ++ hi.toList.map (fun v => ("high",v.span)) ++
     lo.toList.map (fun v => ("low",v.span))
  build "Slice" (x.span.1,j+1) ([x] ++ lo.toList ++ hi.toList) roles

inductive Subscript (e : Subterm) (c : Context) (x : Tree) : Tokens → Tree → Tokens → Prop where
  | all (k j) : Subscript e c x (tok ":" k::tok "]" j::tail) (sliced x none none j) tail
  | lower (k j) : starts ":" ts = false → e c 1 ts lo (tok ":" k::tok "]" j::tail) →
      Subscript e c x ts (sliced x (some lo) none j) tail
  | upper (k j) : starts "]" ts = false → e c 1 ts hi (tok "]" j::tail) →
      Subscript e c x (tok ":" k::ts) (sliced x none (some hi) j) tail
  | both (k j) : starts ":" ts = false → e c 1 ts lo (tok ":" k::more) →
      starts "]" more = false → e c 1 more hi (tok "]" j::tail) →
      Subscript e c x ts (sliced x (some lo) (some hi) j) tail
  | matrix (k j) : starts ":" ts = false → e c 1 ts a (tok "," k::more) →
      e c 1 more b (tok "]" j::tail) →
      Subscript e c x ts (build "MatrixIndex" (x.span.1,j+1) [x,a,b]
        [("column",b.span),("expr",x.span),("row",a.span)]) tail

theorem subscriptRead {e r c x ts v tail} (reads : Realizes e r)
    (h : Subscript e c x ts v tail) : bracket (r c) x ts = some (v,tail) := by
  unfold bracket
  cases h with
  | all => rfl
  | lower k j left a =>
    simp only [left,Bool.false_eq_true,ite_false,reads a]
    rfl
  | upper k j right b =>
    have begin : ∀ ts, starts ":" (tok ":" k::ts) = true := by intro; rfl
    have col : ∀ ts, expect ":" (tok ":" k::ts) = some (tok ":" k,ts) := by intro; rfl
    simp only [begin,ite_true,bind,Option.bind_some,pure,col,right,Bool.false_eq_true,ite_false,reads b]
    rfl
  | @both ts lo more hi tail k j left a right b =>
    have col : expect ":" (tok ":" k::more) = some (tok ":" k,more) := rfl
    simp only [left,Bool.false_eq_true,ite_false,reads a,bind,Option.bind_some,pure,col,right,reads b]
    rfl
  | @matrix ts a more b tail k j left row col =>
    simp only [left,Bool.false_eq_true,ite_false,reads row]
    change (r c 1 more >>= _) = _
    rw [reads col]
    rfl

theorem notExpected {name ts} (h : starts name ts = false) : expect name ts = none := by
  cases ts <;> simp [starts,expect] at h ⊢
  exact h

def literal (l i : Nat) (vs : List Tree) :=
  build "Compound" (l,i+1) vs [("open",(l,l+1))] [("elems",vs.map Tree.span)]

def construct (x : Tree) (l i : Nat) (vs : List Tree) :=
  build "Compound" (x.span.1,i+1) (x::vs) [("open",(l,l+1)),("type",x.span)]
    [("elems",vs.map Tree.span)]

def constructible : Tree → Bool
  | .node head _ _ _ => head.kind == "Ident" || head.kind == "Selector" ||
    head.kind == "ArrayType" || head.kind == "DynamicArrayType" ||
    head.kind == "MapType" || head.kind == "Call"

def NoLoop (ts : Tokens) := starts "for" (ts.drop (beforeTop ["for"] 0 ts).length) = false

theorem noComprehension {ts} (h : NoLoop ts) (a b ty l) : comprehension a b ty l ts = none := by
  unfold NoLoop at h
  simp [comprehension,notExpected h]

theorem elementsRead {endAt e r c ts vs i tail} (reads : Realizes e r)
    (h : Actuals endAt e c ts vs i tail) {n} (fuel : ts.length < n) :
    args (r c) endAt.mark n ts = some (vs,tok endAt.mark i,tail) := by
  unfold args
  rw [actualsRead reads h fuel]
  rfl

-- Nested types in expressions use the expression type reader. Keep this
-- grammar distinct from type annotations in declarations.
inductive ElementType : Nat → Tokens → Tree → Tokens → Prop where
  | name : isName t = true → txt t ≠ "^" → txt t ≠ "typeid" → txt t ≠ "[" →
      starts "." tail = false → ElementType 1 (t::tail) (nameTree t) tail
  | member (l) : isName t = true → txt t ≠ "^" → txt t ≠ "typeid" → txt t ≠ "[" →
      isName f = true → ElementType 1 (t::tok "." l::f::tail) (fieldOf (nameTree t) f) tail
  | id (i) : ElementType 1 (tok "typeid" i::tail) (build "TypeidType" (i,i+6)) tail
  | pointer (i) : ElementType d ts v tail → ElementType (d+1) (tok "^" i::ts)
      (build "PointerType" (i,v.span.2) [v] [("elem",v.span)]) tail
  | slice (i j) : ElementType d ts v tail → ElementType (d+1) (tok "[" i::tok "]" j::ts)
      (arrayNode i none v) tail
  | fixed (i j) : starts "]" (x::tok "]" j::ts) = false → isName x = false →
      number x.text = some "integer" → ElementType d ts v tail →
      ElementType (d+1) (tok "[" i::x::tok "]" j::ts)
        (arrayNode i (some (build "Literal" (extent x) (op := "integer"))) v) tail

theorem elementTypeRead {d ts x tail} (h : ElementType d ts x tail)
    {n} (ok : d ≤ n) : expressionType n ts = some (x,tail) := by
  induction h generalizing n with
  | name yes a b c endAt =>
    cases n with
    | zero => omega
    | succ => simp [expressionType,a,b,c,yes,guard,notExpected endAt]
  | @member t f tail l yes a b c fld =>
    cases n with
    | zero => omega
    | succ =>
      have dot : expect "." (tok "." l::f::tail) = some (tok "." l,f::tail) := rfl
      simp [expressionType,a,b,c,yes,guard,dot,fld]
      rfl
  | id => cases n with
    | zero => omega
    | succ => rfl
  | @pointer d ts v tail i _ ih | @slice d ts v tail i _ _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [expressionType.eq_def]
      change (expressionType n ts >>= _) = _
      rw [ih (by omega)]
      rfl
  | @fixed x ts d v tail i j ne no num a ih =>
    cases n with
    | zero => omega
    | succ n =>
      have stop : expect "]" (tok "]" j::ts) = some (tok "]" j,ts) := rfl
      rw [expressionType.eq_def]
      simp [show txt (tok "[" i) = "[" from rfl,ne,no,num,stop,ih (n := n) (by omega)]
      rfl

theorem delimitedRead {n ts ty k tail} (more : TypeReader)
    (h : expressionType n ts = some (ty,tok ")" k::tail)) :
    delimitedType more n ts = some (ty,tok ")" k::tail) := by
  rw [delimitedType,h]
  rfl

inductive Generator (second : Bool) :
    Tokens → Tree → ThorIndexRoute.Span → Option ThorIndexRoute.Span → Tokens → Prop where
  | plain {x : Token} : x.text ≠ word "(" → x.text ≠ word "&" →
      (isName x || txt x == "_") = true → starts ":" ts = false →
      Generator second (x::ts) (nameTree x) (extent x) none ts
  | ref (i) : (isName x || txt x == "_") = true → starts ":" ts = false →
      Generator second (tok "&" i::x::ts) (unary (tok "&" i) (nameTree x)) (i,finish x) none ts
  | typed {x : Token} {ts : Tokens} (i) : second = false → x.text ≠ word "(" → x.text ≠ word "&" →
      (isName x || txt x == "_") = true → ElementType d ts v rest → d ≤ ts.length+1 →
      Generator second (x::tok ":" i::ts) (keyed (nameTree x) v) (extent x) (some v.span) rest
  | grouped {x : Token} {ts : Tokens} (a i b) : x.text ≠ word "&" →
      (isName x || txt x == "_") = true → ElementType d ts v (tok ")" b::rest) → d ≤ ts.length+1 →
      Generator second (tok "(" a::x::tok ":" i::ts)
        (build "FieldValue" (a,v.span.2) [nameTree x,v] [("field",extent x),("value",v.span)])
        (extent x) (some v.span) rest

theorem generatorRead {second ts x a ty rest} (h : Generator second ts x a ty rest) :
    iterHead ts second = some (x,a,ty,rest) := by
  have skip (a : Token) (ts : Tokens) (n : String) (no : a.text ≠ word n) :
      expect n (a::ts) = none := by simp [expect,no]
  have colon (i ts) : starts ":" (tok ":" i::ts) = true := rfl
  cases h with
  | plain l r ok stop => simp [iterHead,skip _ _ _ l,skip _ _ _ r,ok,stop,guard]; rfl
  | ref i ok stop =>
    have op (ts) : expect "&" (tok "&" i::ts) = some (tok "&" i,ts) := rfl
    have no (ts) : expect "(" (tok "&" i::ts) = none := rfl
    simp [iterHead,op,no,ok,stop,guard]
    rfl
  | typed i first l r ok ty len =>
    subst second
    simp [iterHead,skip _ _ _ l,skip _ _ _ r,ok,colon,guard,elementTypeRead ty len]
    constructor <;> rfl
  | grouped a i b r ok ty len =>
    have op (ts) : expect "(" (tok "(" a::ts) = some (tok "(" a,ts) := rfl
    have close (ts) : expect ")" (tok ")" b::ts) = some (tok ")" b,ts) := rfl
    simp [iterHead,op,close,skip _ _ _ r,ok,colon,guard,elementTypeRead ty len]
    constructor <;> rfl
inductive GeneratedValue (e : Subterm) (c : Context) :
    Tokens → Bool → Tree → List Tree → Tree → Prop where
  | plain : starts ".." ts = false → e c 1 ts v [] → GeneratedValue e c ts false v [] v
  | spread (i) : e c 1 ts v [] → GeneratedValue e c (tok ".." i::ts) true v [] v
  | pair (i) : starts ".." ts = false → e c 1 ts k (tok "=" i::rest) → e c 1 rest v [] →
      GeneratedValue e c ts false k [k] v

theorem generatedValueRead {e r c ts unpack x ks v} (reads : Realizes e r)
    (h : GeneratedValue e c ts unpack x ks v) :
    comprehensionOutput (r c) ts = some (unpack,x,ks,v) := by
  cases h with
  | plain no a => simp only [comprehensionOutput,no,Bool.false_eq_true,ite_false,reads a]; rfl
  | spread i a =>
    have yes (ts) : starts ".." (tok ".." i::ts) = true := rfl
    simp only [comprehensionOutput,yes,ite_true,List.tail_cons,reads a]
    rfl
  | pair i no a b =>
    have eq (ts) : expect "=" (tok "=" i::ts) = some (tok "=" i,ts) := rfl
    simp only [comprehensionOutput,no,Bool.false_eq_true,ite_false,reads a,bind,Option.bind_some,
      eq,reads b]
    rfl

inductive GeneratedBindings : Tokens → Tree → ThorIndexRoute.Span →
    Option ThorIndexRoute.Span → List Tree → List ThorIndexRoute.Span →
    Option ThorIndexRoute.Span → Tokens → Prop where
  | one (i) : Generator false ts x a ty (tok "in" i::rest) →
      GeneratedBindings ts x a ty [] [] none rest
  | two (j i) : Generator false ts x a ty (tok "," j::more) →
      Generator true more y b iy (tok "in" i::rest) →
      GeneratedBindings ts x a ty [y] [b] iy rest

theorem generatedBindingsRead {ts x a ty ys bs iy rest}
    (h : GeneratedBindings ts x a ty ys bs iy rest) :
    comprehensionBindings ts = some (x,a,ty,ys,bs,iy,rest) := by
  cases h with
  | one i first =>
    unfold comprehensionBindings
    rw [generatorRead first]
    rfl
  | two j i first second =>
    unfold comprehensionBindings
    rw [generatorRead first]
    have comma (ts) : expect "," (tok "," j::ts) = some (tok "," j,ts) := rfl
    simp only [bind,Option.bind_some,comma,generatorRead second]
    rfl

inductive GeneratedSource (e : Subterm) (c : Context) :
    Tokens → Tree → Option Tree → Tokens → Prop where
  | unfiltered : beforeTop ["if",";"] 0 (ts ++ tail) = ts →
      e c 1 ts src [] → starts ";" tail = false → starts "if" tail = false →
      GeneratedSource e c (ts ++ tail) src none tail
  | filtered {cond : Tree} (i) : beforeTop ["if",";"] 0 (ts ++ tok "if" i::more) = ts →
      e c 1 ts src [] → e c 1 more cond tail →
      GeneratedSource e c (ts ++ tok "if" i::more) src (some cond) tail

theorem generatedSourceRead {e r c ts x cond rest} (reads : Realizes e r)
    (h : GeneratedSource e c ts x cond rest) :
    comprehensionSource (r c) ts = some (x,cond,rest) := by
  cases h with
  | unfiltered clip a no ne => simp [comprehensionSource,clip,reads a,no,notExpected ne]
  | filtered i clip a b =>
    have yes (ts) : expect "if" (tok "if" i::ts) = some (tok "if" i,ts) := rfl
    have no (ts) : starts ";" (tok "if" i::ts) = false := rfl
    simp [comprehensionSource,clip,reads a,no,yes,reads b]

inductive Collection (e : Subterm) (c : Context) (ty : Option Tree) (l : Token) :
    Tokens → Tree → Tokens → Prop where
  | loop (i j) : beforeTop ["for"] 0 (hd ++ tok "for" i::vars) = hd →
      GeneratedValue e c hd unpack first key v →
      GeneratedBindings vars x a atTy xs names itTy ys →
      GeneratedSource e {c with ranges := true} ys src filterExpr
        (tok (if txt l == "[" then "]" else "}") j::rest) →
      Collection e c ty l (hd ++ tok "for" i::vars)
        (comprehensionTree ty l (tok "for" i) (tok (if txt l == "[" then "]" else "}") j)
          unpack first key v x a atTy xs names itTy src filterExpr) rest

theorem collectionTreeRead {e r c ty l ts v rest} (reads : Realizes e r)
    (h : Collection e c ty l ts v rest) :
    comprehension (r c) (r {c with ranges := true}) ty l ts = some (v,rest) := by
  cases h with
  | loop i j clip out vars input =>
    have yes (ts) : expect "for" (tok "for" i::ts) = some (tok "for" i,ts) := rfl
    simp only [comprehension,clip,List.drop_left,yes,bind,Option.bind_some,List.head?_cons,
      generatedValueRead reads out,generatedBindingsRead vars,generatedSourceRead reads input]
    split <;> rfl

inductive ExitWord where
  | panic | returnValue | breakLoop | continueLoop

def ExitWord.spelling : ExitWord → String
  | .panic => "or_panic"
  | .returnValue => "or_return"
  | .breakLoop => "or_break"
  | .continueLoop => "or_continue"

def propagated (x : Tree) (op : ExitWord) (i : Nat) :=
  let kind := match op with
    | .panic => "OrPanic"
    | .returnValue => "OrReturn"
    | _ => "OrBranch"
  build kind (x.span.1,finish (tok op.spelling i)) [x] [("expr",x.span)]

abbrev LiteralSyntax := Tokens → Tree → Tokens → Prop

structure Extensions where
  routine : LiteralSyntax := fun _ _ _ => False
  closed : Nat → LiteralSyntax := fun _ _ _ _ => False

def ClosedReader (p : Extensions) (more : TypeReader) :=
  ∀ ⦃n ts ty tail⦄, p.closed n ts ty tail → delimitedType more n ts = some (ty,tail)

inductive Post (p : Extensions) (e : Subterm) (c : Context) : Tree → Tokens → Tree → Tokens → Prop where
  | done : Post p e c x [] x []
  | stop : PostEnd t → Post p e c x (t::ts) x (t::ts)
  | call {args rest : Tokens} (l) : Actuals .paren e c args vs i rest → rest.length ≤ args.length →
      Post p e c (invoked x vs i) rest y tail → Post p e c x (tok "(" l::args) y tail
  | generate {args rest : Tokens} (l) : constructible x = true →
      Collection e c (some x) (tok "{" l) args v rest → rest.length ≤ args.length →
      Post p e c v rest y tail → Post p e c x (tok "{" l::args) y tail
  | compound {args rest : Tokens} (l) : constructible x = true → NoLoop args →
      Actuals .brace e c args vs i rest → rest.length ≤ args.length →
      Post p e c (construct x l i vs) rest y tail → Post p e c x (tok "{" l::args) y tail
  | index {t : Token} {ts rest : Tokens} (l) : t.text ≠ word ":" →
      e c 1 (t::ts) i (tok "]" j::rest) → rest.length ≤ ts.length →
      Post p e c (indexed x i j) rest y tail → Post p e c x (tok "[" l::t::ts) y tail
  | subscript {ts rest : Tokens} (l) : Subscript e c x ts v rest → rest.length ≤ ts.length →
      Post p e c v rest y tail → Post p e c x (tok "[" l::ts) y tail
  | field {t : Token} (l) : isName t = true → t.text ≠ word "(" →
      Post p e c (fieldOf x t) rest y tail → Post p e c x (tok "." l::t::rest) y tail
  | deref (l) : Post p e c (build "Deref" (x.span.1,l+1) [x] [("expr",x.span)]) rest y tail →
      Post p e c x (tok "^" l::rest) y tail
  | propagate (op : ExitWord) (l) : Post p e c (propagated x op l) ts y tail →
      Post p e c x (tok op.spelling l::ts) y tail
  | assertType {ts rest : Tokens} (i j k) : ElementType d ts ty (tok ")" k::rest) →
      d ≤ ts.length+2 → rest.length ≤ ts.length →
      Post p e c (build "TypeAssertion" (x.span.1,k+1) [x,ty] [("expr",x.span),("type",ty.span)]) rest y tail →
      Post p e c x (tok "." i::tok "(" j::ts) y tail
  | assertFull {ts rest : Tokens} (i j k) : p.closed (ts.length+2) ts ty (tok ")" k::rest) →
      rest.length ≤ ts.length →
      Post p e c (build "TypeAssertion" (x.span.1,k+1) [x,ty] [("expr",x.span),("type",ty.span)]) rest y tail →
      Post p e c x (tok "." i::tok "(" j::ts) y tail
  | method (i j) : isName t = true →
      Post p e c (build "Selector" (x.span.1,finish t) [x,nameTree t]
        [("expr",x.span),("field",extent t)] [] "->") (tok "(" j::ts) y tail →
      Post p e c x (tok "->" i::t::tok "(" j::ts) y tail

theorem postRead {p} (moreTypes : TypeReader) (closed : ClosedReader p moreTypes) {e r c x ts y tail} (reads : Realizes e r)
    (h : Post p e c x ts y tail) {n} (fuel : ts.length < n) :
    suffixes moreTypes (r {c with ranges := true}) (r c) n x ts = some (y,tail) := by
  induction h generalizing n with
  | propagate op i _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      cases op <;> rw [suffixes.eq_2] <;> exact ih (n := n) (by omega)
  | @assertType d ty x y tail ts rest i j k tyProof depth len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      change (delimitedType moreTypes (ts.length+2) ts >>= _) = _
      rw [delimitedRead moreTypes (elementTypeRead tyProof depth)]
      exact ih (n := n) (by omega)
  | @assertFull ty x y tail ts rest i j k proof len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      change (delimitedType moreTypes (ts.length+2) ts >>= _) = _
      rw [closed proof]
      exact ih (n := n) (by omega)
  | @method t x ts y tail i j name _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      have arrow : (expect "." (tok "->" i::t::tok "(" j::ts) <|> expect "->" (tok "->" i::t::tok "(" j::ts)) =
          some (tok "->" i,t::tok "(" j::ts) := rfl
      simp only [arrow,name,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ih (n := n) (by simp only [List.length_cons]; omega)
  | done => cases n with
    | zero => omega
    | succ n => rfl
  | stop h =>
    cases n with
    | zero => omega
    | succ n =>
      rw [suffixes.eq_2]
      simp only [expect.eq_2,starts,List.head?_cons,Option.any_some,
        beq_eq_false_iff_ne.mpr h.call,beq_eq_false_iff_ne.mpr h.literal,
        beq_eq_false_iff_ne.mpr h.index,h.branch,beq_eq_false_iff_ne.mpr h.deref,
        beq_eq_false_iff_ne.mpr h.dot,beq_eq_false_iff_ne.mpr h.arrow,
        Bool.false_eq_true,ite_false,Bool.false_and]
      rfl
  | @call vs i x y tail args rest l as len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      have hd := actualsRead reads as (Nat.lt_succ_self _)
      simp only [ArgEnd.mark] at hd
      cases x
      change (arguments (r c) ")" (args.length+1) args >>= _) = _
      rw [hd]
      exact ih (n := n) (by omega)
  | @generate x v y tail args rest l ok gen len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      cases x with
      | node head xs tags details =>
        change (guard (constructible (.node head xs tags details)) >>= _) = _
        rw [ok]
        simp only [guard,ite_true,pure,bind,Option.bind_some,collectionTreeRead reads gen]
        exact ih (n := n) (by omega)
  | @compound x vs i y tail args rest l ok no as len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      have hd : ThorFrontParse.args (r c) "}" (args.length+1) args =
          some (vs,tok "}" i,rest) := elementsRead reads as (Nat.lt_succ_self _)
      rw [suffixes.eq_2]
      cases x with
      | node head xs tags details =>
        change (guard (constructible (.node head xs tags details)) >>= _) = _
        rw [ok]
        simp only [guard,ite_true,pure,bind,Option.bind_some,noComprehension no,hd]
        exact ih (n := n) (by omega)
  | @index i j x y tail t ts rest l colon a len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      have hd : bracket (r c) x (t::ts) = some (indexed x i j,rest) := by
        unfold bracket
        simp only [starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr colon,
          Bool.false_eq_true,ite_false,reads a]
        rfl
      rw [suffixes.eq_2]
      change (bracket (r c) x (t::ts) >>= _) = _
      rw [hd]
      exact ih (n := n) (by omega)
  | @subscript x v y tail ts rest l idx len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      change (bracket (r c) x ts >>= _) = _
      rw [subscriptRead reads idx]
      exact ih (n := n) (by omega)
  | @field x rest y tail t l name paren _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      have hpar : starts "(" (tok "." l :: t :: rest).tail = false := by
        simp [starts,paren]
      rw [hpar,Bool.and_false]
      simp only [Bool.false_eq_true,ite_false]
      have dot : (expect "." (tok "." l::t::rest) <|> expect "->" (tok "." l::t::rest)) =
          some (tok "." l,t::rest) := rfl
      simp only [dot,name,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ih (n := n) (by omega)
  | deref l _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [suffixes.eq_2]
      exact ih (n := n) (by omega)

def featureTree (tag callee : String) (start stop : Nat) (xs : List Tree) :=
  let f := build "Ident" (start,start) (name := callee)
  tagged (build "Call" (start,stop) (f::xs) [("callee",f.span)] [("args",xs.map Tree.span)]) tag

def membership (neg : Bool) := if neg then "not_in" else "in"

-- The same list syntax is a list of fallbacks only with at least two
-- results. Membership distinguishes a list, a range and an ordinary RHS.
inductive InfixRhs (e : Subterm) (c : Context) : String → Tokens → Tree → Tokens → Prop where
  | fallback : starts "(" ts = false → e c (rank c "or_else") ts v tail →
      InfixRhs e c "or_else" ts v tail
  | single (a b) : Actuals .paren e c ts [v] b rest →
      e c (rank c "or_else") (tok "(" a::ts) y tail →
      InfixRhs e c "or_else" (tok "(" a::ts) y tail
  | many (a b) : Actuals .paren e c ts (v::w::xs) b rest →
      InfixRhs e c "or_else" (tok "(" a::ts)
        (featureTree "FallbackList" "__thor_fallback_list" a (b+1) (v::w::xs)) rest
  | member (neg) : starts "[" ts = false → rangeAhead 0 ts = false →
      e {c with ranges := true} (rank c (membership neg)+1) ts v tail →
      InfixRhs e c (membership neg) ts v tail
  | range {op : Token} (neg) : starts "[" ts = false → rangeAhead 0 ts = true →
      e {c with stopIn := true} 6 ts low (op::mid) → ThorFrontParse.interval (txt op) = true →
      e {c with stopIn := true} 6 mid high tail →
      InfixRhs e c (membership neg) ts (binary (txt op) low high) tail
  | list (neg a b) : Actuals .square e c ts vs b rest → starts "{" rest = false →
      rest.head?.any (fun t => isName t && starts "{" rest.tail) = false →
      InfixRhs e c (membership neg) (tok "[" a::ts)
        (build "Compound" (a,b+1) vs [("open",(a,a+1))] [("elems",vs.map Tree.span)]) rest

theorem infixRead {e r c op ts v rest} (reads : Realizes e r)
    (h : InfixRhs e c op ts v rest) (x) :
    step r c x op (rank c op) ts = some (binary op x v,rest) := by
  have mb (neg) : memberOp (membership neg) = true ∧
      ["?","if","when"].contains (membership neg) = false ∧
      membership neg ≠ "or_else" ∧ membership neg ≠ "**" := by
    cases neg <;> decide
  cases h with
  | fallback no a =>
    simp [step,notExpected no,memberOp,rightMin,reads a]
  | @single ts v after y tail a b group single =>
    have g := elementsRead reads group (Nat.lt_succ_self _)
    simp only [ArgEnd.mark] at g
    have op : expect "(" (tok "(" a::ts) = some (tok "(" a,ts) := rfl
    simp [step,op,g,memberOp,rightMin,reads single]
  | @many ts v w xs tail a b group =>
    have g := elementsRead reads group (Nat.lt_succ_self _)
    simp only [ArgEnd.mark] at g
    have op : expect "(" (tok "(" a::ts) = some (tok "(" a,ts) := rfl
    simp [step,op,g]
    rfl
  | member neg no ahead a =>
    obtain ⟨m,q,o,p⟩ := mb neg
    simp only [step,q,beq_eq_false_iff_ne.mpr o,m,no,ahead,Bool.and_false,
      Bool.false_eq_true,ite_false,ite_true,rightMin,beq_eq_false_iff_ne.mpr p,Bool.or_self,reads a]
    rfl
  | range neg no ahead a isRange b =>
    obtain ⟨m,q,o,_⟩ := mb neg
    simp only [step,q,beq_eq_false_iff_ne.mpr o,m,no,ahead,Bool.and_false,Bool.and_self,
      Bool.false_eq_true,ite_false,ite_true,reads a,bind,Option.bind_some,isRange,guard,pure,reads b]
  | @list ts vs tail neg a b group no next =>
    have g := elementsRead reads group (Nat.lt_succ_self _)
    simp only [ArgEnd.mark] at g
    obtain ⟨m,q,o,_⟩ := mb neg
    have l : starts "[" (tok "[" a::ts) = true := rfl
    simp only [step,q,beq_eq_false_iff_ne.mpr o,m,l,Bool.and_self,
      Bool.false_eq_true,ite_false,ite_true,g,no,next,Bool.or_self]
    rfl

inductive Operators (e : Subterm) (c : Context) (lo : Nat) :
    Tree → Tokens → Tree → Tokens → Prop where
  | done : Operators e c lo x [] x []
  | stop : rank c (txt t) < lo → Operators e c lo x (t::ts) x (t::ts)
  | contextual {ts rest : Tokens} : lo ≤ rank c (txt t) →
      (c.stopIn && memberOp (txt t)) = false → InfixRhs e c (txt t) ts y rest →
      rest.length ≤ ts.length → Operators e c lo (binary (txt t) x y) rest z tail →
      Operators e c lo x (t::ts) z tail
  | binaryOp {ts rest : Tokens} : lo ≤ rank c (txt t) →
      ["?","if","when"].contains (txt t) = false → txt t ≠ "or_else" → memberOp (txt t) = false →
      e c (rightMin (txt t) (rank c (txt t))) ts y rest → rest.length ≤ ts.length →
      Operators e c lo (binary (txt t) x y) rest z tail → Operators e c lo x (t::ts) z tail
  | alternate {ts rest : Tokens} : lo ≤ rank c (txt t) →
      ["?","if","when"].contains (txt t) = true → memberOp (txt t) = false →
      e c 1 ts b (tok (if txt t == "?" then ":" else "else") i::mid) →
      e c 1 mid y rest → rest.length ≤ ts.length →
      Operators e c lo (ternary (txt t) x b y) rest z tail → Operators e c lo x (t::ts) z tail

theorem operatorRead {e r c lo x ts y tail} (reads : Realizes e r)
    (h : Operators e c lo x ts y tail) {n} (fuel : ts.length < n) :
    tails r c lo n x ts = some (y,tail) := by
  induction h generalizing n with
  | done => cases n with
    | zero => omega
    | succ n => rfl
  | stop lt => cases n with
    | zero => omega
    | succ n => exact weaker lt
  | contextual fits ok rhs len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [consumes fits ok,infixRead reads rhs]
      exact ih (n := n) (by omega)
  | binaryOp fits plain other mb a len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [consumes fits (by rw [mb,Bool.and_false])]
      simp only [step,plain,beq_eq_false_iff_ne.mpr other,mb,Bool.false_and,Bool.false_eq_true,
        ite_false,reads a]
      exact ih (n := n) (by omega)
  | alternate fits yes mb a b len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fuel
      rw [consumes fits (by rw [mb,Bool.and_false])]
      simp only [step,yes,ite_true,reads a,bind,Option.bind_some,expect.eq_2,tok,beq_self_eq_true,reads b]
      exact ih (n := n) (by omega)

-- Both the list of expressions and the tagged source ranges must result
-- from one traversal, including nested strings and width expressions.
inductive FormatTrace : Bytes → Nat → Nat → Interpolation → List (Nat × Nat) → Props → Prop where
  | done : st.stack = [] → FormatTrace [] p start st st.parts.reverse []
  | take : nextByte st p c cs = some next →
      formatStep st next p start = (newProps,newStart) →
      FormatTrace cs (p+1) newStart next spans properties →
      FormatTrace (c::cs) p start st spans (newProps ++ properties)

theorem formatTraceRead {cs p start st spans properties} (h : FormatTrace cs p start st spans properties) :
    ThorFrontLex.fields cs p st = some spans ∧ formatRanges cs p start st = some properties := by
  induction h with
  | done closed => simp [ThorFrontLex.fields,formatRanges,closed]
  | take tick edit _ ih =>
    simp [ThorFrontLex.fields,formatRanges,tick,edit,ih.1,ih.2]

theorem widthStep (q lo p start : Nat) (a b : Bool) (parts nextParts : List (Nat × Nat)) :
    formatStep ⟨[.field lo [] true,.format a,.text q],0,parts⟩
      ⟨[.format b,.text q],0,nextParts⟩ p start = ([located "width" (lo,p)],start) := rfl

theorem valueStep (q lo p start : Nat) (parts nextParts : List (Nat × Nat)) :
    formatStep ⟨[.field lo [] false,.text q],0,parts⟩
      ⟨[.text q],0,nextParts⟩ p start =
      ([located "field" (lo,p),("format","-1:-1")],p+1) := rfl

theorem formattedStep (q lo p start : Nat) (parts nextParts : List (Nat × Nat)) :
    formatStep ⟨[.field lo [] false,.text q],0,parts⟩
      ⟨[.format true,.text q],0,nextParts⟩ p start =
      ([located "field" (lo,p)],p+1) := rfl

theorem formatClose (q p start : Nat) (init : Bool) (parts : List (Nat × Nat)) :
    formatStep ⟨[.format init,.text q],0,parts⟩ ⟨[.text q],0,parts⟩ p start =
      ([located "format" (start,p)],p+1) := rfl

inductive Interpolated : Token → List (Nat × Nat) → Props → Prop where
  | text (i) : (q == 34 || q == 96) = true → q ≠ 33 →
      FormatTrace bytes (i+2) (i+2) (beginString q) spans properties →
      Interpolated ⟨102::q::bytes,i⟩ spans properties
  | manual (i) : (q == 34 || q == 96) = true →
      FormatTrace bytes (i+3) (i+3) (beginString q) spans properties →
      Interpolated ⟨102::33::q::bytes,i⟩ spans (("manual_lifetime","true")::properties)

theorem interpolationRead {t spans properties} (h : Interpolated t spans properties) :
    pieces t = some spans ∧ ∃ ranges, interpolationRanges t = some ranges ∧
      (if t.text[1]? == some 33 then [("manual_lifetime","true")] else []) ++ ranges = properties := by
  cases h with
  | text i ok ne trail =>
    obtain ⟨parts,ranges⟩ := formatTraceRead trail
    simp [pieces,ne,ok,guard,parts,interpolationRanges,ranges]
  | manual i ok trail =>
    obtain ⟨parts,ranges⟩ := formatTraceRead trail
    simp [pieces,ok,guard,parts,interpolationRanges,ranges]

-- A closed field scan determines every range and lifetime marker.
-- In particular the metadata reader cannot fail after pieces succeeds.
theorem traceComplete {bytes p st spans} (h : ThorFrontLex.fields bytes p st = some spans)
    (start : Nat) : ∃ props, FormatTrace bytes p start st spans props := by
  induction bytes generalizing st p start with
  | nil =>
    cases stop : st.stack with
    | nil =>
      simp [ThorFrontLex.fields,stop] at h
      subst spans
      exact ⟨[],.done stop⟩
    | cons => simp [ThorFrontLex.fields,stop] at h
  | cons c cs ih =>
    cases tick : nextByte st p c cs with
    | none => simp [ThorFrontLex.fields,tick] at h
    | some next =>
      simp only [ThorFrontLex.fields,tick,bind,Option.bind_some] at h
      generalize eq : formatStep st next p start = update
      obtain ⟨marks,after⟩ := update
      obtain ⟨more,trace⟩ := ih h after
      exact ⟨marks ++ more,.take tick eq trace⟩

theorem interpolationExact {t spans} :
    pieces t = some spans ↔ ∃ props, Interpolated t spans props := by
  constructor
  · intro parsed
    rcases t with ⟨raw,pos⟩
    obtain _ | ⟨c,rest⟩ := raw
    · contradiction
    by_cases f : c = 102
    · subst c
      obtain _ | ⟨q,cs⟩ := rest
      · contradiction
      by_cases manual : q = 33
      · subst q
        obtain _ | ⟨q,cs⟩ := cs
        · contradiction
        cases good : (q == 34 || q == 96) with
        | false => simp [pieces,good,guard] at parsed; contradiction
        | true =>
          simp [pieces,good,guard] at parsed
          obtain ⟨props,h⟩ := traceComplete parsed (pos+3)
          exact ⟨_,.manual pos good h⟩
      · cases good : (q == 34 || q == 96) with
        | false => simp [pieces,manual,good,guard] at parsed; contradiction
        | true =>
          simp [pieces,manual,good,guard] at parsed
          obtain ⟨props,h⟩ := traceComplete parsed (pos+2)
          exact ⟨_,.text pos good manual h⟩
    · simp [pieces,f] at parsed
  · rintro ⟨_,h⟩
    exact (interpolationRead h).1

theorem interpolationUnique {t spans props more extra}
    (h : Interpolated t spans props) (g : Interpolated t more extra) :
    spans = more ∧ props = extra := by
  obtain ⟨a,_,b,rfl⟩ := interpolationRead h
  obtain ⟨c,_,d,rfl⟩ := interpolationRead g
  have eq := Option.some.inj (b.symm.trans d)
  exact ⟨Option.some.inj (a.symm.trans c),by rw [eq]⟩

inductive Embedded (e : Subterm) (c : Context) (t : Token) : List (Nat × Nat) → List Tree → Prop where
  | empty : Embedded e c t [] []
  | field : t.pos < i → i < j → j < finish t →
      Lexical ((t.text.drop (i-t.pos)).take (j-i)) i [] [] .code ts →
      e c 1 (continuationsAt t.text t.pos (join ts)) v rest →
      (rest = [] ∨ rest = [tok ";" j]) → Embedded e c t spans vs →
      Embedded e c t ((i,j)::spans) (v::vs)

theorem embeddedRead {e r c t spans vs} (reads : Realizes e r) (h : Embedded e c t spans vs) :
    spans.mapM (fieldExpression (r c) t) = some vs := by
  induction h with
  | empty => rfl
  | @field i j ts v rest spans vs lo pos hi lexed a suffix _ ih =>
    have scan : ThorFrontLex.scan ((t.text.drop (i-t.pos)).take (j-i)) i = some ts := lexicalTotal lexed
    have one : fieldExpression (r c) t (i,j) = some v := by
      simp only [fieldExpression,lo,pos,hi,decide_true,Bool.and_self,guard,ite_true,
        bind,pure,Option.bind_some,scan,reads a]
      rcases suffix with rfl | rfl
      · rfl
      · simp [starts,tok]
    simp [one,ih]

inductive UnaryWord where
  | positive | complement | logicalNot | address | unpack

def UnaryWord.spelling : UnaryWord → String
  | .positive => "+"
  | .complement => "~"
  | .logicalNot => "!"
  | .address => "&"
  | .unpack => "**"

inductive Primary (e : Subterm) (c : Context) : Tokens → Tree → Tokens → Prop where
  | comprehension (l) : Collection e c none (tok "[" l) ts v tail →
      Primary e c (tok "[" l::ts) v tail
  | array {rest : Tokens} (l j) : NoLoop ts → starts "dynamic" ts = false →
      starts "?" ts = false → Actuals .square e c ts vs j rest → vs.length ≤ 1 →
      ElementType d rest elem tail → d ≤ rest.length+1 →
      (starts "(" tail || starts "[" tail) = false →
      Primary e c (tok "[" l::ts) (arrayNode l vs.head? elem) tail
  | map {ts : Tokens} (k l j) : ElementType d ts key (tok "]" j::rest) →
      ElementType q rest v tail → max d q ≤ ts.length+1 →
      (starts "(" tail || starts "[" tail) = false →
      Primary e c (tok "map" k::tok "[" l::ts)
        (build "MapType" (k,v.span.2) [key,v] [("key",key.span),("value",v.span)]) tail
  | interpolated {t : Token} : t.text ≠ word "proc" → t.text ≠ word "fn" →
      t.text ≠ word "switch" → t.text ≠ word "#" →
      txt t ≠ "$" → txt t ≠ "cast" → txt t ≠ "transmute" →
      Interpolated t spans properties → Embedded e c t spans vs →
      Primary e c (t::ts) (annotated (featureTree "Interpolation" "__thor_interpolation"
        t.pos (finish t) vs) properties) ts
  | select (i) : isName t = true →
      Primary e c (tok "." i::t::ts) (build "ImplicitSelector" (i,finish t) [nameTree t]) ts
  | autoCast (i) : e c 8 ts v tail → Primary e c (tok "auto_cast" i::ts)
      (build "AutoCast" (i,v.span.2) [v] [("expr",v.span)]) tail
  | compound (l) : Actuals .brace e c ts vs i tail →
      Primary e c (tok "{" l::ts) (literal l i vs) tail
  | scalar : Simple t → txt t ≠ "set" → Scalar t x → Primary e c (t::ts) x ts
  | group (l r) : e c 1 ts x (tok ")" r::tail) →
      Primary e c (tok "(" l::ts) (build "Paren" (l,r+1) [x] [("expr",x.span)]) tail
  | negate (l) : e c 8 ts x tail → Primary e c (tok "-" l::ts) (unary (tok "-" l) x) tail
  | context (i) : Primary e c (tok "context" i::ts)
      (build "Implicit" (i,i+7) (name := "context")) ts
  | uninitialized (i) : Primary e c (tok "---" i::ts) (build "Unsafe" (i,i+3)) ts
  | polyName (i) : isName t = true → Primary e c (tok "$" i::t::ts) (poly (tok "$" i) t) ts
  | setType (i l b) : e c 1 ts v (tok "]" b::rest) →
      Primary e c (tok "set" i::tok "[" l::ts)
        (featureTree "SetType" "__thor_set_type" i (b+1) [v]) rest
  | convert {ts : Tokens} (mode : Bool) (i l j) :
      ElementType d ts ty (tok ")" j::rest) → d ≤ ts.length+1 →
      e c 8 rest v tail →
      Primary e c (tok (if mode then "transmute" else "cast") i::tok "(" l::ts)
        (build "Cast" (i,v.span.2) [ty,v] [("expr",v.span),("type",ty.span)] []
          (if mode then "transmute" else "cast")) tail
  | prefixOp (op : UnaryWord) (i) : e c 8 ts v tail →
      Primary e c (tok op.spelling i::ts) (unary (tok op.spelling i) v) tail

theorem atomRead (moreTypes : TypeReader) {e r c ts x tail} (reads : Realizes e r) (h : Primary e c ts x tail)
    : atom moreTypes (r {c with ranges := true}) (r c) ts = some (x,tail) := by
  cases h with
  | context | uninitialized => rw [atom.eq_def]; rfl
  | @polyName t ts i ok =>
    rw [atom.eq_def]
    change (guard (isName t) >>= _) = _
    rw [ok]
    rfl
  | @setType ts v rest i l b elem =>
    rw [atom.eq_def]
    change (r c 1 ts >>= _) = _
    rw [reads elem]
    rfl
  | @convert d ty rest v tail ts mode i l j elem depth arg =>
    cases mode <;> rw [atom.eq_def] <;>
      change (delimitedType moreTypes (ts.length+1) ts >>= _) = _ <;>
      rw [delimitedRead moreTypes (elementTypeRead elem depth)] <;>
      change (r c 8 rest >>= _) = _ <;> rw [reads arg] <;> rfl
  | @prefixOp ts v tail op i expr =>
    cases op <;> rw [atom.eq_def] <;> change (r c 8 ts >>= _) = _ <;> rw [reads expr] <;> rfl
  | @comprehension ts v tail l gen =>
    rw [atom.eq_def]
    have eq := collectionTreeRead reads gen
    simp only [show txt (tok "[" l) = "[" from rfl,eq]
    rfl
  | @array ts vs d elem tail rest l j plain dyn query values len ty depth stop =>
    have argsRead : args (r c) "]" (ts.length+1) ts = some (vs,tok "]" j,rest) :=
      elementsRead reads values (Nat.lt_succ_self _)
    rw [atom.eq_def]
    have token : txt (tok "[" l) = "[" := rfl
    have none : pieces (tok "[" l) = none := rfl
    have plainName : isName (tok "[" l) = false := rfl
    simp only [Bool.or_eq_false_iff] at stop
    simp [token,none,plainName,noComprehension plain,dyn,query,argsRead,len,memberType,elementTypeRead ty depth,stop.1,stop.2]
    rfl
  | @map d key rest q v tail ts k l j a b depth stop =>
    rw [atom.eq_def]
    have keyRead : memberType moreTypes (ts.length+1) ts = some (key,tok "]" j::rest) := by
      rw [memberType,elementTypeRead a (by omega)]
      rfl
    have valRead : memberType moreTypes (ts.length+1) rest = some (v,tail) := by
      rw [memberType,elementTypeRead b (by omega)]
      simp only [stop,Bool.false_eq_true,ite_false]
    change (memberType moreTypes (ts.length+1) ts >>= _) = _
    rw [keyRead]
    change (memberType moreTypes (ts.length+1) rest >>= _) = _
    rw [valRead]
    rfl
  | @interpolated spans properties vs ts t _ _ _ _ dollar cast trans trace embedded =>
    obtain ⟨ss,ranges,detail,combine⟩ := interpolationRead trace
    have inner := embeddedRead reads embedded
    rw [atom.eq_def]
    simp only [beq_eq_false_iff_ne.mpr dollar,beq_eq_false_iff_ne.mpr cast,
      beq_eq_false_iff_ne.mpr trans,Bool.or_self,Bool.false_eq_true,ite_false,ss,inner,
      bind,Option.bind_some,detail,combine]
    rfl
  | @select t ts i name =>
    rw [atom.eq_def]
    change (guard (isName t) >>= _) = _
    rw [name]
    rfl
  | @autoCast ts v tail i a =>
    rw [atom.eq_def]
    change (r c 8 ts >>= _) = _
    rw [reads a]
    rfl
  | @compound ts vs i tail l vals =>
    have hd : args (r c) "}" (ts.length+1) ts = some (vs,tok "}" i,tail) :=
      elementsRead reads vals (Nat.lt_succ_self _)
    rw [atom.eq_def]
    change (args (r c) "}" (ts.length+1) ts >>= _) = _
    rw [hd]
    rfl
  | @scalar t x ts h set a =>
    obtain ⟨_,⟨hh,_,hl⟩,ty,⟨a1,a2,a3,a4,a5,a6,a7⟩,plain⟩ := h
    have map : txt t ≠ "map" := by intro eq; rw [eq] at ty; contradiction
    rw [atom.eq_def]
    simp only [beq_eq_false_iff_ne.mpr a1, beq_eq_false_iff_ne.mpr a2, beq_eq_false_iff_ne.mpr a3,
      beq_eq_false_iff_ne.mpr a4,beq_eq_false_iff_ne.mpr a5,beq_eq_false_iff_ne.mpr a6,
      beq_eq_false_iff_ne.mpr a7,beq_eq_false_iff_ne.mpr set,beq_eq_false_iff_ne.mpr map,
      Bool.false_and, Bool.or_self, Bool.false_eq_true,ite_false,plain]
    cases a with
    | ref yes => simp [yes]
    | lit no blank brace num => simp [no,blank,brace,hl,hh,num]
    | quoted no blank brace num which =>
      cases which with
      | inl q | inr q => simp [no,blank,brace,hl,hh,num,q]
  | @group ts x tail l i a =>
    rw [atom.eq_def]
    change (r c 1 ts >>= _) = _
    rw [reads a]
    rfl
  | @negate ts x tail l a =>
    rw [atom.eq_def]
    change (r c 8 ts >>= _) = _
    rw [reads a]
    rfl

inductive CaseTest (e : Subterm) (c : Context) (selected : Bool) :
    Tokens → Tree → Tokens → Prop where
  | plain : t.text ≠ word ":" → ["<",">","<=",">=","==","!="].contains (txt t) = false →
      e c 1 (t::ts) x rest → CaseTest e c selected (t::ts) x rest
  | compare : t.text ≠ word ":" → ["<",">","<=",">=","==","!="].contains (txt t) = true →
      txt t ≠ "==" → selected = true → e c 1 ts x rest → CaseTest e c selected (t::ts)
        (build "CaseComparison" (t.pos,x.span.2) [x] [("expr",x.span)] [] (txt t)) rest

inductive CaseTests (e : Subterm) (c : Context) (selected : Bool) :
    Tokens → List Tree → Nat → Tokens → Prop where
  | fallback (i) : CaseTests e c selected (tok ":" i::tail) [] i tail
  | last : CaseTest e c selected ts x (tok ":" i::tail) → CaseTests e c selected ts [x] i tail
  | next {ts more : Tokens} (j) : CaseTest e c selected ts x (tok "," j::more) →
      more.length < ts.length → CaseTests e c selected more xs i tail →
      CaseTests e c selected ts (x::xs) i tail

theorem labelsRead {e r c sel ts xs i tail} (reads : Realizes e r)
    (h : CaseTests e c sel ts xs i tail) {n} (fit : ts.length ≤ n) :
    readLabels (r c) sel n ts = some (xs,tok ":" i,tail) := by
  induction h generalizing n with
  | fallback => cases n with
    | zero => simp at fit
    | succ n => rfl
  | last x =>
    cases n with
    | zero => cases x <;> simp at fit
    | succ n =>
      cases x with
      | plain col op a =>
        rw [readLabels.eq_2]
        simp only [expect.eq_2,beq_eq_false_iff_ne.mpr col,op,Bool.false_eq_true,ite_false,reads a]
        rfl
      | compare col op ne yes a =>
        rw [readLabels.eq_2]
        simp only [expect.eq_2,beq_eq_false_iff_ne.mpr col,op,yes,ite_true,Bool.false_eq_true,
          ite_false,reads a,bne_iff_ne.mpr ne]
        rfl
  | @next x xs i tail ts more j head small _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      have rest := ih (n := n) (by omega)
      cases head with
      | plain col op a =>
        rw [readLabels.eq_2]
        simp only [expect.eq_2,beq_eq_false_iff_ne.mpr col,op,Bool.false_eq_true,ite_false,reads a]
        change (readLabels _ _ n more >>= _) = _
        rw [rest]
        rfl
      | compare col op ne yes a =>
        rw [readLabels.eq_2]
        simp only [expect.eq_2,beq_eq_false_iff_ne.mpr col,op,yes,ite_true,Bool.false_eq_true,
          ite_false,reads a,bne_iff_ne.mpr ne]
        change (readLabels _ _ n more >>= _) = _
        rw [yes] at rest
        rw [rest]
        rfl

def casePayload (k : Nat) (xs : List Tree) (v : Tree) :=
  located "case" (k,v.span.2) :: (xs.map fun e => located "match" e.span) ++ [located "result" v.span]

inductive ArmEnding : Tokens → Tokens → Prop where
  | semi (i) : ArmEnding (tok ";" i::tail) tail
  | close (b) : ArmEnding (tok "}" b::tail) (tok "}" b::tail)

inductive Arms (e : Subterm) (c : Context) (selected : Bool) :
    Tokens → List Tree → List Tree → Props → Nat → Tokens → Prop where
  | done (r) : Arms e c selected (tok "}" r::tail) [] [] [] r tail
  | arm {t : Token} {ts next : Tokens} (k j) :
      CaseTests e {c with ranges := true} selected ts tests j (t::rhs) →
      t.text ≠ word "break" → e c 1 (t::rhs) v rest → ArmEnding rest next →
      next.length ≤ ts.length → Arms e c selected next vs matchesList propsList r tail →
      Arms e c selected (tok "case" k::ts) (v::vs) (tests ++ matchesList)
        (casePayload k tests v ++ propsList) r tail

theorem armsRead {e r c sel ts vs xs propsList i tail} (reads : Realizes e r)
    (h : Arms e c sel ts vs xs propsList i tail) {n} (fit : ts.length < n) :
    switchArms (r c) (r {c with ranges := true}) sel n ts =
      some (vs,xs,propsList,tok "}" i,tail) := by
  induction h generalizing n with
  | done => cases n with
    | zero => omega
    | succ => rfl
  | @arm tests rhs v rest vs xs propsList i tail t ts next k j labels ordinary result stop len _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fit
      have more := ih (n := n) (by omega)
      have results : resultList (r c) (t::rhs).length (t::rhs) = some ([v],rest) := by
        rw [List.length_cons,resultList.eq_2,reads result]
        cases stop <;> rfl
      have noBreak : expect "break" (t::rhs) = none := by simp [expect,ordinary]
      rw [switchArms.eq_2]
      change (readLabels _ _ ts.length ts >>= _) = _
      rw [labelsRead reads labels (Nat.le_refl _)]
      simp only [bind,Option.bind_some,noBreak,results]
      cases stop <;>
        change (switchArms _ _ _ n _ >>= _) = _ <;>
        erw [more] <;> rfl

inductive SwitchForm where
  | ordinary (k : Nat)
  | compileTime (k s : Nat)
  | nonExhaustive (k i s : Nat)

def SwitchForm.start : SwitchForm → Token
  | .ordinary k => tok "switch" k
  | .compileTime k _ | .nonExhaustive k _ _ => tok "#" k

def SwitchForm.follow : SwitchForm → Tokens
  | .ordinary _ => []
  | .compileTime _ s => [tok "switch" s]
  | .nonExhaustive _ i s => [tok "partial" i,tok "switch" s]

def valueChoice (form : SwitchForm) (r : Nat) (pick : Option Tree) (vs xs : List Tree)
    (labels : Props) :=
  let k := form.start.pos
  let callee := build "Ident" (k,k) (name := "__thor_switch_expression")
  let children := vs ++ pick.toList ++ xs
  let call := build "Call" (k,r+1) (callee::children) [("callee",callee.span)]
    [("args",children.map Tree.span)]
  let tag := match form with | .compileTime .. => "CompileSwitchExpr" | _ => "SwitchExpr"
  let edits := match form with | .nonExhaustive .. => ("partial","true")::labels | _ => labels
  annotated (tagged call tag (pick.map Tree.span)) edits

inductive Selector (e : Subterm) (c : ThorFrontParser.Context) : Tokens → Option Tree → Prop where
  | none : Selector e c [] none
  | value : hd ≠ [] → e c 1 hd x [] → Selector e c hd (some x)

theorem valueChoiceRead {e r c hd ts pick v vs xs propsList i tail} (reads : Realizes e r)
    (form : SwitchForm) (a : Nat) (header : beforeBody (hd ++ tok "{" a::ts) = hd)
    (selector : Selector e c hd pick)
    (arms : Arms e c pick.isSome ts (v::vs) xs propsList i tail) :
    switchValue (r c) (r {c with ranges := true}) form.start
      (form.follow ++ (hd ++ tok "{" a::ts)) =
      some (valueChoice form i pick (v::vs) xs propsList,tail) := by
  have brace : expect "{" (tok "{" a::ts) = some (tok "{" a,ts) := rfl
  have hash (k) : txt (tok "#" k) = "#" := rfl
  have sw (k) : txt (tok "switch" k) = "switch" := rfl
  have no (k rest) : starts "partial" (tok "switch" k::rest) = false := rfl
  have part (k rest) : starts "partial" (tok "partial" k::rest) = true := rfl
  have matched := armsRead reads arms (Nat.lt_succ_self _)
  cases selector with
  | none =>
    simp only [List.nil_append] at header
    simp only [Option.isSome] at matched
    cases form <;> simp [-List.map_append,valueChoice,guard,switchValue,SwitchForm.start,SwitchForm.follow,hash,sw,no,part,
      header,brace,matched] <;> rfl
  | value ne x =>
    simp only [Option.isSome] at matched
    cases form <;> simp [-List.map_append,valueChoice,guard,switchValue,SwitchForm.start,SwitchForm.follow,hash,sw,no,part,
      header,brace,matched,ne,reads x] <;> rfl

def switchTree (k r : Nat) (pick : Tree) (vs xs : List Tree) (propsList : Props) :=
  valueChoice (.ordinary k) r (some pick) vs xs propsList

def evalTree (runtime : Bool) (i : Nat) (v : Tree) :=
  let callee := build "Ident" (i,i) (name := if runtime then "__thor_runtime" else "__thor_run")
  let app := build "Call" (i,v.span.2) [callee,v] [("callee",callee.span)] [("args",[v.span])]
  tagged app (if runtime then "Runtime" else "Run") (some (0,0))

def evalKeyword (runtime : Bool) (i : Nat) := if runtime then tok "runtime" (i+1) else tok "run" (i+1)

theorem evalRead (moreTypes : TypeReader) {e r c ts v rest} (reads : Realizes e r) (a : e c 8 ts v rest)
    (i rt) (range : Read) :
    atom moreTypes range (r c) (tok "#" i::evalKeyword rt i::ts) = some (evalTree rt i v,rest) := by
  have pos : (finish (tok "#" i) == (evalKeyword rt i).pos) = true := by
    cases rt <;> change (i+1 == i+1) = true <;> simp
  rw [atom.eq_2]
  change (guard (finish (tok "#" i) == (evalKeyword rt i).pos) >>= _) = _
  rw [pos]
  cases rt <;> change (r c 8 ts >>= _) = _ <;> rw [reads a] <;> rfl


def Recognizes (p : Extensions) (reader : Readers) :=
  (∀ ⦃ts v rest⦄, p.routine ts v rest → reader.procedure ts = some (v,rest)) ∧ ClosedReader p reader.explicitType

inductive Head (p : Extensions) (e : Subterm) (c : Context) : Tokens → Tree → Tokens → Prop where
  | directiveName {d : Token} (i) : d.pos = i+1 → d.text ≠ word "switch" →
      d.text ≠ word "partial" → txt d ≠ "run" → txt d ≠ "runtime" →
      ["config","assert","hash","load","exists","defined","caller_expression","caller_location",
        "file","directory","line","procedure","branch_location","location"].contains (txt d) = true →
      Head p e c (tok "#" i::d::ts)
        (build "Directive" (i,finish d) (name := txt d)) ts
  | convertFull {ts : Tokens} (mode : Bool) (i l j) :
      p.closed (ts.length+1) ts ty (tok ")" j::rest) → e c 8 rest v tail →
      Head p e c (tok (if mode then "transmute" else "cast") i::tok "(" l::ts)
        (build "Cast" (i,v.span.2) [ty,v] [("expr",v.span),("type",ty.span)] []
          (if mode then "transmute" else "cast")) tail
  | procedure (mode k l) : p.routine (callable mode k::tok "(" l::ts) v rest →
      Head p e c (callable mode k::tok "(" l::ts) v rest
  | directive (rt i) : e c 8 ts v rest →
      Head p e c (tok "#" i::evalKeyword rt i::ts) (evalTree rt i v) rest
  | primary : Primary e c ts x rest → Head p e c ts x rest
  | switchForm (form : SwitchForm) (a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      Selector e c hd pick → Arms e c pick.isSome ts (v::vs) xs propsList r tail →
      Head p e c (form.start::(form.follow ++ (hd ++ tok "{" a::ts)))
        (valueChoice form r pick (v::vs) xs propsList) tail

theorem Head.choice {p e c hd ts pick v vs xs propsList r tail} (k a)
    (header : beforeBody (hd ++ tok "{" a::ts) = hd) (ne : hd ≠ []) (x : e c 1 hd pick [])
    (arms : Arms e c true ts (v::vs) xs propsList r tail) :
    Head p e c (tok "switch" k::(hd ++ tok "{" a::ts)) (switchTree k r pick (v::vs) xs propsList) tail :=
  .switchForm (.ordinary k) a header (.value ne x) arms

theorem choiceRead {e r c hd ts pick v vs xs propsList i tail} (reads : Realizes e r)
    (k a) (header : beforeBody (hd ++ tok "{" a::ts) = hd) (nonempty : hd ≠ [])
    (selector : e c 1 hd pick []) (arms : Arms e c true ts (v::vs) xs propsList i tail) :
    switchValue (r c) (r {c with ranges := true}) (tok "switch" k) (hd ++ tok "{" a::ts) =
      some (switchTree k i pick (v::vs) xs propsList,tail) := by
  exact valueChoiceRead reads (.ordinary k) a header (.value nonempty selector) arms

theorem Head.scalar {p e c ts t x} (h : Simple t) (no : txt t ≠ "set") (a : Scalar t x) :
    Head p e c (t::ts) x ts := .primary (.scalar h no a)

theorem nonemptyHead {p e c x rest} (h : Head p e c [] x rest) : False := by
  cases h with
  | primary a => cases a

-- Depth bounds only recursive nesting. Each tail follows a consumed
-- delimiter or operator, so a token-length budget suffices there.
def TermWith (p : Extensions) : Nat → Subterm
  | 0 => fun _ _ _ _ _ => False
  | d+1 => fun c lo ts z tail =>
    let nested := {c with stopIn := false}
    ∃ x rest y right, Head p (TermWith p d) nested ts x rest ∧
      Post p (TermWith p d) nested x rest y right ∧ Operators (TermWith p d) c lo y right z tail

theorem primaryStart {e c ts x tail} (h : Primary e c ts x tail) :
    starts "proc" ts = false ∧ starts "fn" ts = false ∧
    starts "switch" ts = false ∧ starts "#" ts = false := by
  cases h with
  | scalar h _ _ =>
    obtain ⟨f,p,w,d⟩ := h.live
    simp [starts,p,f,w,d]
  | interpolated p f sw sharp _ _ _ _ _ => simp [starts,p,f,sw,sharp]
  | convert mode _ _ _ _ _ _ => cases mode <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | prefixOp op _ _ => cases op <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | context | uninitialized | polyName | setType | group | negate | compound | select | autoCast
  | comprehension | array | map => exact ⟨rfl,rfl,rfl,rfl⟩

theorem expressionRead {d n : Nat} {p reader} (accept : Recognizes p reader) (fuel : d ≤ n) :
    Realizes (TermWith p d) (exprUsing reader n) := by
  induction d generalizing n with
  | zero => intro _ _ _ _ _ h; contradiction
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro c lo ts v tail h
      obtain ⟨x,rest,y,right,a,p,t⟩ := h
      have reads := ih (n := n) (by omega)
      rw [exprUsing.eq_def]
      cases a with
      | @directiveName rest d i pos sw partialTag run rt known =>
        let ctx := {c with stopIn := false}
        have first : atom reader.explicitType (exprUsing reader n {ctx with ranges := true}) (exprUsing reader n ctx)
            (tok "#" i::d::rest) = some (build "Directive" (i,finish d) (name := txt d),rest) := by
          rw [atom.eq_def]
          change (guard (finish (tok "#" i) == d.pos) >>= _) = _
          have atPos : finish (tok "#" i) = d.pos := pos.symm
          simp only [atPos,beq_self_eq_true,guard,ite_true,bind,Option.bind_some,
            beq_eq_false_iff_ne.mpr run,beq_eq_false_iff_ne.mpr rt,Bool.or_self,
            Bool.false_eq_true,ite_false,known,pure]
          rfl
        have noSwitch : starts "switch" (d::rest) = false := by simp [starts,sw]
        have noPartial : starts "partial" (d::rest) = false := by simp [starts,partialTag]
        simp only [List.tail_cons,noSwitch,noPartial,Bool.false_and,Bool.or_false]
        change (atom _ _ _ (tok "#" i::d::rest) >>= _) = _
        rw [first]
        change (suffixes _ _ _ (rest.length+1) _ rest >>= _) = _
        rw [postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)]
        exact operatorRead reads t (Nat.lt_succ_self _)
      | @convertFull ty arg v tail ts mode i l j typeProof value =>
        cases mode <;>
          change (atom _ _ _ _ >>= _) = _ <;>
          rw [atom.eq_def] <;>
          change ((delimitedType reader.explicitType (ts.length+1) ts >>= _) >>= _) = _ <;>
          rw [accept.2 typeProof]
        all_goals
          change ((exprUsing reader n _ 8 arg >>= _) >>= _) = _
          rw [reads value]
          change (suffixes _ _ _ (rest.length+1) _ rest >>= _) = _
          erw [postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)]
          exact operatorRead reads t (Nat.lt_succ_self _)
      | @procedure ts v rest mode k l defn =>
        have hit := accept.1 defn
        cases mode <;> change (reader.procedure _ >>= _) = _ <;> rw [hit]
        all_goals
          change (suffixes _ _ _ (rest.length+1) _ rest >>= _) = _
          rw [postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)]
          exact operatorRead reads t (Nat.lt_succ_self _)
      | primary a =>
        obtain ⟨pr,f,sw,dir⟩ := primaryStart a
        simp only [pr,f,sw,dir,Bool.false_and,Bool.or_self,Bool.false_eq_true,ite_false,
          atomRead reader.explicitType reads a,bind,Option.bind_some,postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)]
        exact operatorRead reads t (Nat.lt_succ_self _)
      | @directive ts x rest rt i a =>
        have start : starts "proc" (tok "#" i::evalKeyword rt i::ts) = false ∧
            starts "fn" (tok "#" i::evalKeyword rt i::ts) = false ∧
            starts "switch" (tok "#" i::evalKeyword rt i::ts) = false ∧
            starts "switch" (evalKeyword rt i::ts) = false ∧
            starts "partial" (evalKeyword rt i::ts) = false := by
          cases rt <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
        obtain ⟨pr,f,sw,now,part⟩ := start
        simp only [pr,f,sw,List.tail_cons,now,part,Bool.false_and,Bool.and_false,Bool.or_self,
          Bool.false_eq_true,ite_false,evalRead reader.explicitType reads a i rt,bind,Option.bind_some,
          postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)]
        exact operatorRead reads t (Nat.lt_succ_self _)
      | @switchForm hd ts pick v vs xs propsList i rest form a header test arms =>
        let ctx := {c with stopIn := false}
        have chosen := valueChoiceRead reads form a header test arms
        cases form <;>
          change (switchValue (exprUsing reader n ctx) (exprUsing reader n {ctx with ranges := true})
            _ _ >>= _) = _ <;>
          rw [chosen] <;>
          change (suffixes _ _ _ (rest.length+1) _ rest >>= _) = _ <;>
          rw [postRead reader.explicitType accept.2 reads p (Nat.lt_succ_self _)] <;>
          exact operatorRead reads t (Nat.lt_succ_self _)

theorem noLiteral (reader : Readers) : Recognizes {} reader :=
  ⟨fun {_ _ _} h => h.elim,fun {_ _ _ _} h => h.elim⟩

abbrev Term := TermWith {}

theorem termRead {d n : Nat} (reader : Readers) (fuel : d ≤ n) :
    Realizes (Term d) (exprUsing reader n) :=
  expressionRead (noLiteral reader) fuel

theorem exprFuel (ts : Tokens) : ts.length < expressionFuel ts := by
  suffices grow : ∀ (xs : Tokens) (i : Nat),
      i + xs.length ≤ xs.foldl (fun b x => b + (if x.text.head? == some 102 &&
        x.text[1]?.any (fun c => c == 33 || c == 34 || c == 96) then x.text.length else 1)) i by
    have h := grow ts 1
    unfold expressionFuel
    omega
  intro xs
  induction xs with
  | nil => intro i; exact Nat.le_refl _
  | cons x xs ih =>
    intro i
    rw [List.length_cons,List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    split
    · rename_i h
      have ne : x.text ≠ [] := by intro e; simp [e] at h
      have len : 0 < x.text.length := by cases t : x.text <;> simp_all
      omega
    · omega

-- A single interpolation token may contain many nested operations. Use
-- the actual reader allowance and prove that the rest of a list fits
-- by splitting at a physical comma, not by comparing token counts.
def weight (t : Token) :=
  if t.text.head? == some 102 && t.text[1]?.any (fun c => c == 33 || c == 34 || c == 96)
  then t.text.length else 1

def cost (ts : Tokens) := (ts.map weight).sum

theorem costAppend (xs ys : Tokens) : cost (xs ++ ys) = cost xs + cost ys := by
  simp [cost]

theorem costCons (x : Token) (xs : Tokens) : cost (x::xs) = weight x + cost xs := by
  simp [cost]

theorem fuelCost (ts : Tokens) : expressionFuel ts = 1 + cost ts := by
  change ts.foldl (fun n t => n + weight t) 1 = _
  generalize (1 : Nat) = n
  induction ts generalizing n with
  | nil => simp [cost]
  | cons t ts ih => rw [List.foldl_cons,ih,costCons,Nat.add_assoc]

theorem weightPositive (t : Token) : 0 < weight t := by
  unfold weight
  split
  · rename_i h
    cases eq : t.text with
    | nil => simp [eq] at h
    | cons => simp
  · decide

-- Statement-oriented lists stop before the separator. The final token
-- belongs to the block, not to the last expression.
inductive ExprValues (p : Extensions) : Tokens → List Tree → Tokens → Prop where
  | single {ts : Tokens} : d ≤ expressionFuel ts → TermWith p d {} 1 ts x rest →
      starts "," rest = false → ExprValues p ts [x] rest
  | more {front next : Tokens} : d ≤ expressionFuel (front ++ tok "," j::next) →
      TermWith p d {} 1 (front ++ tok "," j::next) x (tok "," j::next) →
      next ≠ [] → ExprValues p next xs rest → ExprValues p (front ++ tok "," j::next) (x::xs) rest

theorem ExprValues.last {p d x rest} {ts : Tokens} (len : d ≤ ts.length + 1)
    (term : TermWith p d {} 1 ts x rest) (endAt : starts "," rest = false) :
    ExprValues p ts [x] rest := .single (Nat.le_trans len (exprFuel ts)) term endAt

theorem exprValuesRead {p reader} (accept : Recognizes p reader) {ts xs rest} (h : ExprValues p ts xs rest)
    {n fuel} (budget : ts.length ≤ n) (fit : expressionFuel ts ≤ fuel) (ne : ts ≠ []) :
    resultList (exprUsing reader fuel {}) n ts = some (xs,rest) := by
  induction h generalizing n with
  | @single d x rest ts depth a stop =>
    cases n with
    | zero => simp_all
    | succ n =>
      rw [resultList.eq_2,expressionRead accept (by omega) a]
      have endMark : expect "," rest = none := by
        cases rest <;> simp [starts,expect] at stop ⊢
        exact stop
      simp [endMark]
  | @more _ j _ _ _ front next depth a nonempty h ih =>
    have smaller : next.length < (front ++ tok "," j::next).length := by simp; omega
    have suffix : expressionFuel next ≤ fuel := by
      rw [fuelCost,costAppend,costCons] at fit
      rw [fuelCost]
      omega
    cases n with
    | zero => omega
    | succ n =>
      rw [resultList.eq_2,expressionRead accept (by omega) a]
      have later := ih (n := n) (by omega) suffix nonempty
      change (resultList _ n _ >>= _) = _
      rw [later]
      rfl

theorem readExprValues {p reader} (accept : Recognizes p reader) {ts xs rest} (h : ExprValues p ts xs rest) (ne : ts ≠ []) :
    resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts = some (xs,rest) :=
  exprValuesRead accept h (Nat.le_refl _) (Nat.le_refl _) ne

abbrev Values := ExprValues {}

theorem readValues {ts xs rest} (h : Values ts xs rest) (reader : Readers) (ne : ts ≠ []) :
    resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts = some (xs,rest) :=
  readExprValues (noLiteral reader) h ne

structure Ordinary (x : Token) : Prop where
  wordOK : ["@","switch","#","{","if","when","for","defer","return","using","break","continue"].contains (txt x) = false

theorem plainStmt {x} (h : Ordinary x) (tail n flag) :
    statement (n+1) flag (x::tail) =
    simpleWith (literalReader (fun f => blockWith (statement n f))) flag (x::tail) := by
  have a := h.wordOK
  simp at a
  rcases a with ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩
  rw [statement.eq_2]
  simp [stmt, *]


theorem returnRead {p ts vs rest last} (i n flag)
    (accept : Recognizes p (literalReader (fun f => blockWith (statement n f)))) (args : ExprValues p ts vs rest)
    (value : boundary ts = false) (endAt : vs.getLast? = some last) :
    statement (n+1) flag (tok "return" i::ts) =
    some (Item.mk (ret i last.span.2 vs),rest) := by
  have ne : ts ≠ [] := by
    intro eq
    cases args with
    | more => simp at eq
    | @single d x rest ts depth t =>
      subst ts
      cases d with
      | zero => contradiction
      | succ => obtain ⟨_,_,_,_,hd,_⟩ := t; exact (nonemptyHead hd).elim
  let reader := literalReader (fun f => blockWith (statement n f))
  cases flag <;>
    change (if boundary ts then some (Item.mk (ret i (i+6) []),ts) else do
      let (xs,after) ← resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts
      return (Item.mk (ret i (← xs.getLast?).span.2 xs),after)) = _
  all_goals rw [value,readExprValues accept args ne]; simp [endAt]

-- The declaration tree is shared by both scopes. Immutable Thor bindings
-- retain the separator edit to an Odin variable, not a constant declaration.
def variableItem (x : Token) (more : Tokens) (ty : Option Tree) (eq : Option Token)
    (vs : List Tree) (last : Tree) : Item :=
  let names := x::more
  let tree := build "Declaration" (x.pos,last.span.2) (names.map nameTree ++ ty.toList ++ vs)
    (ty.toList.map fun t => ("type",t.span))
    [("attributes",[]),("names",names.map extent),("values",vs.map Tree.span)]
  let .node r cs fs info := tree
  let edits := eq.toList.filterMap fun e => if txt e == ">" then some (e.pos,finish e,"=") else none
  ⟨.node r cs fs {info with separators := eq.toList.map fun t => (x.pos,t.pos,finish t), mutableName := true, edits}⟩

def binding (x : Token) (j : Nat) (vs : List Tree) (last : Tree) :=
  variableItem x [] none (some (tok "=" j)) vs last

-- Reject a declaration introducer before treating a leading name as
-- a value. An optional terminator still belongs to the enclosing block.
structure NonDecl (t u : Token) : Prop extends Ordinary t where
  second : txt u ≠ ":" ∧ txt u ≠ "," ∧ txt u ≠ "~"

theorem invocationStmt {p x y ts v rest} (n flag)
    (accept : Recognizes p (literalReader (fun f => blockWith (statement n f)))) (h : NonDecl x y)
    (args : ExprValues p (x::y::ts) [v] rest) (endMark : (∃ b tail, Ending rest b tail) ∨ (flag = false ∧ ThorFrontParse.boundary rest = true))
    (body : flag = true ∨ (let .node r cs _ _ := v; invokeStmt r cs = true)) :
    statement (n+1) flag (x::y::ts) =
      some (Item.mk (if flag then ret v.span.1 v.span.2 [v] else
        build "ExpressionStatement" v.span [v] [("expr",v.span)]),rest) := by
  rw [plainStmt h.toOrdinary]
  have a := h.wordOK
  simp at a
  rcases a with ⟨_,_,_,_,_,_,_,_,q,u,k,c⟩
  obtain ⟨col,comma,scopeOff⟩ := h.second
  have names : nameGroup (x::y::ts) = none := by
    rw [nameGroup.eq_def]
    simp only [beq_eq_false_iff_ne.mpr col,beq_eq_false_iff_ne.mpr comma,
      beq_eq_false_iff_ne.mpr scopeOff,Bool.false_and,Bool.false_eq_true,ite_false]
    cases (isName x || txt x == "_") <;> rfl
  let reader := literalReader (fun f => blockWith (statement n f))
  have read := readExprValues accept args (by simp)
  cases ts with
  | nil | cons =>
    simp [simpleWith,q,u,k,c,names] at *
    rw [read]
    rcases endMark with ⟨b,tail,hend⟩ | ⟨rfl,bd⟩
    · cases hend <;> cases flag <;> cases v <;> first | rfl | simp at body; rename_i r cs fs info; simp [body,guard]; rfl
    · cases v with
      | node r cs fs info =>
        simp at body
        have valid : ∀ (t : Token) ts, t :: ts = rest → txt t = ";" ∨ txt t = "}" := by
          intro t ts e
          subst rest
          simp [ThorFrontParse.boundary,starts] at bd
          rcases bd with h|h <;> simp [txt,h] <;> decide
        cases rest with
        | nil => contradiction
        | cons t ts =>
          obtain h|h := valid t ts rfl
          all_goals simp [h,body,guard]; rfl

theorem expressionStmt {p x y ts v rest} (n flag)
    (accept : Recognizes p (literalReader (fun f => blockWith (statement n f)))) (h : NonDecl x y)
    (args : ExprValues p (x::y::ts) [v] rest) (endMark : (∃ b tail, Ending rest b tail) ∨ (flag = false ∧ ThorFrontParse.boundary rest = true))
    (body : flag = true ∨ (let .node r _ _ _ := v; r.kind = "Call")) :
    statement (n+1) flag (x::y::ts) =
      some (Item.mk (if flag then ret v.span.1 v.span.2 [v] else
        build "ExpressionStatement" v.span [v] [("expr",v.span)]),rest) := by
  apply invocationStmt n flag accept h args endMark
  cases v
  simp [invokeStmt] at *
  grind

theorem simpleAssignment {x y ts vs us rest last right} (reader : Readers) (flag : Bool) (op : Token)
    (assign : ["=","+=","-=","*=","/=","%=","&=","|=","~=","%%=","&~=","<<=",">>=","||=","&&=","**="].contains (txt op) = true) (h : NonDecl x y)
    (lhs : Values (x::y::ts) vs (op::right)) (args : Values right us rest)
    (ne : right ≠ []) (endAt : us.getLast? = some last) :
    simpleWith reader flag (x::y::ts) = some (Item.mk (build "Assignment" (x.pos,last.span.2)
      (vs ++ us) [] [("lhs",vs.map Tree.span),("rhs",us.map Tree.span)] (txt op)),rest) := by
  have a := h.wordOK
  simp at a
  rcases a with ⟨_,_,_,_,_,_,_,_,q,u,k,c⟩
  obtain ⟨col,comma,scopeOff⟩ := h.second
  have names : nameGroup (x::y::ts) = none := by
    rw [nameGroup.eq_def]
    simp only [beq_eq_false_iff_ne.mpr col,beq_eq_false_iff_ne.mpr comma,
      beq_eq_false_iff_ne.mpr scopeOff,Bool.false_and,Bool.false_eq_true,ite_false]
    cases (isName x || txt x == "_") <;> rfl
  have read := readValues lhs reader (by simp)
  have rhs := readValues args reader ne
  cases ts with
  | nil | cons =>
    simp [simpleWith,q,u,k,c,names] at *
    rw [read]
    simp only [Option.bind_some,assign,ite_true]
    change (resultList (exprUsing reader (expressionFuel right) {}) right.length right >>= _) = _
    rw [rhs]
    change (us.getLast? >>= _) = _
    rw [endAt]
    rfl

theorem assignmentRead {x y ts vs us rest last right} (n flag j) (h : NonDecl x y)
    (lhs : Values (x::y::ts) vs (tok "=" j::right)) (args : Values right us rest)
    (ne : right ≠ []) (endAt : us.getLast? = some last) :
    statement (n+1) flag (x::y::ts) = some (Item.mk (build "Assignment" (x.pos,last.span.2)
      (vs ++ us) [] [("lhs",vs.map Tree.span),("rhs",us.map Tree.span)] "="),rest) := by
  rw [plainStmt h.toOrdinary]
  exact simpleAssignment _ flag (tok "=" j) rfl h lhs args ne endAt

theorem switchStmt {ts v rest b tail} (i n) (a : Values (tok "switch" i::ts) [v] rest)
    (endMark : Ending rest b tail) :
    statement (n+1) true (tok "switch" i::ts) =
      some (Item.mk (ret v.span.1 v.span.2 [v]),rest) := by
  let reader := literalReader (fun f => blockWith (statement n f))
  have read := readValues a reader (by simp)
  have simple : simpleWith reader true (tok "switch" i::ts) =
      some (Item.mk (ret v.span.1 v.span.2 [v]),rest) := by
    have name : nameGroup (tok "switch" i::ts) = none := by rw [nameGroup.eq_def]; rfl
    have txtS : txt (tok "switch" i) = "switch" := rfl
    have notName : isName (tok "switch" i) = false := rfl
    rcases ts with _|⟨_,_ | _⟩ <;>
      simp [simpleWith,name,txtS,notName] at * <;>
      rw [read] <;> cases endMark <;> rfl
  rw [statement.eq_2]
  have txtS : txt (tok "switch" i) = "switch" := rfl
  unfold reader at simple
  simp [stmt,txtS,simple]

inductive Binders : Tokens → List Tree → Prop where
  | single (i) : BinderName x → Binders [x,tok ":" i] [nameTree x]
  | polyName (k i) : isName x = true → Binders [tok "$" k,x,tok ":" i] [poly (tok "$" k) x]
  | more (i) : BinderName x → Binders ts vs → Binders (x::tok "," i::ts) (nameTree x::vs)

theorem bindersRead {ts vs} (h : Binders ts vs) (tail) {n} (enough : ts.length ≤ n) :
    paramNames n (ts ++ tail) = some (vs,tail) := by
  induction h generalizing n with
  | single i name =>
    cases n with
    | zero => simp at enough
    | succ => exact binderHead name i tail _
  | @polyName x k i name => cases n with
    | zero => simp at enough
    | succ n =>
      rw [paramNames.eq_1]
      change (guard (isName x) >>= _) = _
      rw [name]
      rfl
  | @more x ts vs i name _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.length_cons] at enough
      obtain ⟨ok,⟨b,c,d⟩,_⟩ := name
      simp only [List.cons_append,paramNames.eq_1,unmodified.eq_1,beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d,ok,Bool.false_and,Bool.true_or,
        Bool.false_eq_true,ite_false]
      change (paramNames n (ts ++ tail) >>= _) = _
      rw [ih (by omega)]
      rfl

-- Allow ordinary values, including nested expressions, as defaults.
inductive ValueTerm : Tokens → Tree → Tokens → Prop where
  | term {ts : Tokens} : Simple x → Term d {} 1 (x::ts) v tail → d ≤ ts.length+2 →
      ValueTerm (x::ts) v tail

  | ordinary {ts : Tokens} : x.text ≠ word "fn" → x.text ≠ word "proc" →
      txt x ≠ "proc" → txt x ≠ "#" → txt x ≠ "[" →
      ["struct","union","matrix","bit_field","distinct","map","enum","bit_set","[","^"].contains (txt x) = false →
      Term d {} 1 (x::ts) v tail → d ≤ ts.length+2 → ValueTerm (x::ts) v tail
  | bracket {ts : Tokens} (i) : Term d {} 1 (tok "[" i::ts) v tail → d ≤ ts.length+2 →
      (boundary tail || starts "," tail || starts ")" tail) = true →
      ValueTerm (tok "[" i::ts) v tail
  | directive {ts : Tokens} {name : Token} (i) :
      ["force_inline","force_no_inline","bounds_check","no_bounds_check"].contains (txt name) = false →
      starts "type" (name::ts) = false → starts "row_major" (name::ts) = false →
      starts "column_major" (name::ts) = false →
      Term d {} 1 (tok "#" i::name::ts) v tail → d ≤ ts.length+3 →
      ValueTerm (tok "#" i::name::ts) v tail

theorem defaultExpr {ts v tail} (reader : Readers) (h : ValueTerm ts v tail) :
    exprUsing reader (expressionFuel ts) {} 1 ts = some (v,tail) := by
  have budget := exprFuel ts
  cases h with
  | term _ t fit | ordinary _ _ _ _ _ _ t fit | bracket _ t fit _ | directive _ _ _ _ _ t fit =>
    exact termRead reader (Nat.le_trans fit budget) t

def DefaultReader (val : StatementReader) :=
  ∀ ⦃ts v tail⦄, ValueTerm ts v tail → val ts = some (Item.mk v,tail)

theorem plainDefault : DefaultReader plainValue := by
  intro ts v tail h
  unfold plainValue expression expr
  rw [defaultExpr _ h]
  rfl

theorem defaultRead (readBody : BlockReader) (n : Nat) : DefaultReader (valueWith readBody (n+1)) := by
  intro ts v tail h
  have ex : valueExpr (valueWith readBody n) ts = some (v,tail) := defaultExpr _ h
  cases h with
  | term simple _ _ =>
    obtain ⟨f,pr,_,_⟩ := simple.live
    obtain ⟨ha,hp,hl⟩ := simple.head
    simp only [valueWith.eq_2,readValue,beq_eq_false_iff_ne.mpr ha,
      beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hl,simple.ty, Bool.false_and,
      starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,beq_eq_false_iff_ne.mpr pr,
      Bool.or_self,Bool.false_eq_true,ite_false,ex]
    rfl
  | ordinary f pr hp ha hl ty _ _ =>
    simp only [valueWith.eq_2,readValue,beq_eq_false_iff_ne.mpr ha,
      beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hl,ty,Bool.false_and,
      starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,beq_eq_false_iff_ne.mpr pr,
      Bool.or_self,Bool.false_eq_true,ite_false,ex]
    rfl
  | bracket i _ _ stop =>
    simp only [valueWith.eq_2,readValue,ex,stop,ite_true]
    rfl
  | directive i skip helper row col _ _ =>
    simp only [valueWith.eq_2,readValue,ex,skip,helper,row,col]
    rfl

def inferredField (pre : Tokens) (first : Tree) (others : List Tree) (auto : Bool)
    (i : Nat) (v : Tree) : Item :=
  let field := build "Field" (first.span.1,v.span.2) ((first::others) ++ [v])
    [("default",v.span)] [("names",(first::others).map Tree.span)]
  let .node r cs fs info := field
  let edits := if auto then fieldEdits pre ++ [(i-1,i+1,":=")] else fieldEdits pre
  ⟨.node r cs fs {info with edits := edits ++ info.edits
                            promoted := pre.any (fun t => txt t == "using")
                            attributes := [] ++ fieldFlags pre ++ []}⟩

inductive FieldPrefix : Bool → Tokens → List Tree → Prop where
  | blank : FieldPrefix false [] []
  | named : Binders ts vs → FieldPrefix true ts vs

inductive Fallback : Bool → Tokens → Option Tree → Tokens → Prop where
  | absent : starts "=" ts = false → Fallback named ts none ts
  | present (i) : ValueTerm ts v rest → Fallback true (tok "=" i::ts) (some v) rest

def fieldEntry (pre : Tokens) (names : List Tree) (named : Bool) (ty : Tree)
    (value : Option Tree) (variadic : Bool) : Item :=
  let ns := if named then names else [build "Ident" (ty.span.1,ty.span.1) (name := "_")]
  let .node r cs fs info := fieldNode ns ty value
  ⟨.node r cs fs {info with edits := fieldEdits pre ++ info.edits
                            promoted := pre.any (fun t => txt t == "using")
                            attributes := [] ++ fieldFlags pre ++ (if variadic then [("variadic","true")] else [])}⟩

def continueFields (ty : TypeReader) (val : StatementReader) (named : Bool)
    (n : Nat) (it : Item) (ts : Tokens) : Option (List Item × Token × Tokens) := do
  if let some (_,more) := expect "," ts then
    let (fs,close,tail) ← fieldItems ty val ")" named n more
    return (it::fs,close,tail)
  let (close,tail) ← expect ")" ts
  return ([it],close,tail)

-- Named and anonymous lists are disambiguated before reading fields.
-- An anonymous list may begin with arbitrarily many comma-separated
-- identifiers as long as no colon closes that sequence.
inductive Anonymous : Tokens → Prop where
  | punctuation : unmodified ts = t::rest → txt t ≠ "$" → isName t = false → txt t ≠ "_" → Anonymous ts
  | endName (x y : Token) : BinderName x → y.text ≠ word ":" → y.text ≠ word "," →
      Anonymous (x::y::ts)
  | more (x i) : BinderName x → Anonymous ts → Anonymous (x::tok "," i::ts)

theorem anonymousRead {ts} (h : Anonymous ts) (n) : paramNames n ts = none := by
  induction h generalizing n with
  | punctuation hd no name blank =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [paramNames.eq_1,hd]
      simp [no,name,blank,guard]
  | endName x y h col comma =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨ok,⟨b,c,d⟩,_⟩ := h
      rw [paramNames.eq_1]
      simp [unmodified,b,c,d,ok,expect,col,comma]
  | @more ts x i h _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨ok,⟨b,c,d⟩,_⟩ := h
      simp only [paramNames.eq_1,unmodified.eq_1,beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d,ok,Bool.false_and,Bool.true_or,
        Bool.false_eq_true,ite_false]
      change (paramNames n ts >>= _) = _
      rw [ih]
      rfl

inductive ListMode : Tokens → Bool → Prop where
  | named : Binders pre names → ListMode (pre ++ rest) true
  | anon : Anonymous ts → ListMode ts false

theorem modeRead {ts named} (h : ListMode ts named) : (paramNames ts.length ts).isSome = named := by
  cases h with
  | named h => rw [bindersRead h _ (by simp)]; rfl
  | anon h => rw [anonymousRead h]; rfl

def paramTree (ts : Tokens) (fs : List Item) (r : Nat) :=
  let bounds := match fs.head?,fs.getLast? with
    | some a,some _ => ((ts.head?.map Token.pos).getD a.tree.span.1,r)
    | _,_ => (r,r)
  build "Fields" bounds (fs.map Item.tree)

def resultsTree (fs : List Item) (r : Nat) :=
  build "Fields" ((fs.head?.map (fun x => x.tree.span.1)).getD r,r) (fs.map Item.tree)

def resultSig (k : Nat) (args out : Tree) (hi : Nat) :=
  build "ProcedureType" (k,hi) [args,out] [("params",args.span),("results",out.span)]

-- Record tags contribute metadata but are outside the field's span.
def recordEntry (pre : Tokens) (names : List Tree) (ty : Tree) (tag : Option Token) : Item :=
  let .node r cs fs info := fieldNode names ty
  ⟨.node r cs fs {info with edits := fieldEdits pre ++ info.edits
                            promoted := pre.any (fun t => txt t == "using")
                            attributes := tag.toList.map (fun t => ("field_tag",txt t)) ++ fieldFlags pre ++ []}⟩

inductive FieldEnd : Tokens → Option Token → Tokens → Prop where
  | comma (k) : FieldEnd (tok "," k::ts) none (tok "," k::ts)
  | close (k) : FieldEnd (tok "}" k::ts) none (tok "}" k::ts)
  | tagged {t : Token} : (t.text.head? == some 96 || t.text.head? == some 34) = true → t.text ≠ word "=" →
      FieldEnd (t::ts) (some t) ts

def recordTree (k : Nat) (ps : List Tree) (start i : Nat) (fs : List Item) (flags : List String) :=
  let group := build "Fields" (start,i) (fs.map Item.tree)
  let node := build "StructType" (k,i+1) (ps ++ [group])
    ([("fields",group.span)] ++ ps.map (fun p => ("params",p.span))) [("where",[])]
  let flagsText := (if flags.contains "packed" then " #packed" else "") ++
    (if flags.contains "all_or_none" then " #all_or_none" else "")
  if flags.isEmpty then node else annotated node [("struct_flags",flagsText)]

def unionTree (k : Nat) (ps : List Tree) (i : Nat) (vs : List Tree) :=
  build "UnionType" (k,i+1) (ps ++ vs) (ps.map fun a => ("params",a.span))
    [("variants",vs.map Tree.span),("where",[])]

inductive Layout : Tokens → List String → Tokens → Prop where
  | stop (l) : Layout (tok "{" l::ts) [] (tok "{" l::ts)
  | flag (k) : ["packed","all_or_none"].contains (txt t) = true → Layout ts flags tail →
      Layout (tok "#" k::t::ts) (txt t::flags) tail

theorem layoutRead {ts flags tail} (h : Layout ts flags tail) : structFlags ts = (flags,tail) := by
  induction h with
  | @stop ts l => cases ts <;> rfl
  | flag k ok _ ih =>
    rw [structFlags.eq_1]
    simp only [show txt (tok "#" k) = "#" from rfl,beq_self_eq_true,ok,Bool.and_self,ite_true,ih]

def typeSelector (t f : Token) :=
  build "Selector" (t.pos,finish f) [nameTree t,nameTree f]
    [("expr",extent t),("field",extent f)] [] "."

inductive TypeSuffix (start : Nat) (head : Tree) : Tokens → Tree → Tokens → Prop where
  | plain : starts "(" ts = false → TypeSuffix start head ts head ts
  | apply {xs : Tokens} (l r) : Actuals .paren (Term d) {} xs vs r tail → d ≤ xs.length+1 →
      TypeSuffix start head (tok "(" l::xs)
        (build "Call" (start,r+1) (head::vs) [("callee",head.span)]
          [("args",vs.map Tree.span)]) tail

def typeApplication (start : Nat) (head : Tree) (ts : Tokens) : Option (Tree × Tokens) := do
  if let some (_,more) := expect "(" ts then
    let (vs,r,rest) ← args (expr (more.length+1) {}) ")" (more.length+1) more
    return (build "Call" (start,finish r) (head::vs) [("callee",head.span)]
      [("args",vs.map Tree.span)],rest)
  return (head,ts)

theorem typeApplicationRead {start head ts v tail} (h : TypeSuffix start head ts v tail) :
    typeApplication start head ts = some (v,tail) := by
  cases h with
  | plain no => simp [typeApplication,notExpected no]
  | @apply d vs _ xs l r a fit =>
    have hd : args (expr (xs.length+1) {}) ")" (xs.length+1) xs =
        some (vs,tok ")" r,tail) := elementsRead (termRead _ fit) a (Nat.lt_succ_self _)
    unfold typeApplication
    change (args (expr (xs.length+1) {}) ")" (xs.length+1) xs >>= _) = _
    rw [hd]
    rfl

theorem namedTypeRead {t ts} (h : TypeName t) (n : Nat) :
    typeTree (n+1) (t::ts) =
      (do
        let (head,rest) ← if let some (_,f::rest) := expect "." ts then do
            guard (isName f)
            pure (typeSelector t f,rest)
          else some (nameTree t,ts)
        typeApplication t.pos head rest) := by
  obtain ⟨yes,hh,_⟩ := h
  simp at hh
  rcases hh with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  cases ts <;> rw [typeTree.eq_def] <;> simp [*,typeSelector,typeApplication,guard] <;> rfl

def Convention (name : Token) :=
  (name.text.head? == some 34 || name.text.head? == some 96) = true

def conventionTree (name : Token) (sig : Tree) :=
  annotated sig [("calling_convention",((txt name).drop 1 |>.dropEnd 1).toString)]

theorem conventionRead {ty val kw l argsIn sig tail name}
    (spelling : Convention name)
    (h : signatureWith ty val kw (tok "(" l::argsIn) = some (Item.mk sig,tail)) :
    signatureWith ty val kw (name::tok "(" l::argsIn) =
      some (Item.mk (conventionTree name sig),tail) := by
  have clean : (tok "(" l::argsIn).head?.filter
      (fun t => t.text.head? == some 34 || t.text.head? == some 96) = none := rfl
  have quoted : (name::tok "(" l::argsIn).head?.filter
      (fun t => t.text.head? == some 34 || t.text.head? == some 96) = some name := by
    simp [Option.filter,show (name.text.head? == some 34 || name.text.head? == some 96) = true from spelling]
  have start : expect "(" (tok "(" l::argsIn) = some (tok "(" l,argsIn) := rfl
  simp only [signatureWith,clean,quoted,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    ite_false,ite_true,List.tail_cons,start,bind,Option.bind_some] at h ⊢
  cases f : fieldItems ty val ")" (paramNames argsIn.length argsIn).isSome (argsIn.length+1) argsIn with
  | none => simp [f] at h
  | some a =>
    obtain ⟨fields,r,rest⟩ := a
    simp only [f,Option.bind_some] at h ⊢
    cases arrow : expect "->" rest with
    | none =>
      simp only [arrow,pure,Option.some.injEq,Prod.mk.injEq,Item.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | some a =>
      obtain ⟨_,more⟩ := a
      cases bang : expect "!" more with
      | some a =>
        obtain ⟨_,after⟩ := a
        simp only [arrow,bang,pure,Option.some.injEq,Prod.mk.injEq,Item.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [bang]
        rfl
      | none =>
        cases group : expect "(" more with
        | some a =>
          obtain ⟨_,after⟩ := a
          cases read : ThorFrontParse.params ty after with
          | none => simp [arrow,bang,group,read] at h
          | some a =>
            obtain ⟨_,_,_⟩ := a
            simp [arrow,bang,group,read] at h
            obtain ⟨rfl,rfl⟩ := h
            simp only [bang,group,read]
            rfl
        | none =>
          cases read : ty more with
          | none => simp [arrow,bang,group,read] at h
          | some a =>
            obtain ⟨_,_⟩ := a
            simp [arrow,bang,group,read] at h
            obtain ⟨rfl,rfl⟩ := h
            simp only [bang,group,read]
            rfl

-- Type depth is independent of the number of fields in a signature.
mutual
inductive Ty : Nat → Tokens → Tree → Tokens → Prop where
  | name : TypeName t → u.text ≠ word "." → u.text ≠ word "(" →
      Ty 1 (t::u::tail) (nameTree t) (u::tail)
  | typeId (i) : Ty 1 (tok "typeid" i::tail) (build "TypeidType" (i,i+6)) tail
  | generic (i) : isName t = true → starts "/" tail = false →
      Ty 1 (tok "$" i::t::tail) (poly (tok "$" i) t) tail
  | specialize (i j) : isName t = true → Ty d ts v tail →
      Ty (d+1) (tok "$" i::t::tok "/" j::ts)
        (build "PolyType" (i,v.span.2) [nameTree t,v] [("specialization",v.span)] [] "" (txt t)) tail
  | pointer (i) : Ty d ts v tail → Ty (d+1) (tok "^" i::ts)
      (build "PointerType" (i,v.span.2) [v] [("elem",v.span)]) tail
  | many (i j k) : Ty d ts v tail → Ty (d+1) (tok "[" i::tok "^" j::tok "]" k::ts)
      (build "MultiPointerType" (i,v.span.2) [v] [("elem",v.span)]) tail
  | distinct (i) : Ty d ts v tail → Ty (d+1) (tok "distinct" i::ts)
      (build "DistinctType" (i,v.span.2) [v] [("type",v.span)]) tail
  | dynamic (i j k) : Ty d ts v tail → Ty (d+1) (tok "[" i::tok "dynamic" j::tok "]" k::ts)
      (dynamicType i [] v) tail
  | slice (i j) : Ty d ts v tail → Ty (d+1) (tok "[" i::tok "]" j::ts)
      (arrayNode i none v) tail
  | array {ts : Tokens} (i j) : starts "^" ts = false → starts "]" ts = false →
      starts "dynamic" ts = false → Term k {} 1 ts len (tok "]" j::rest) → k ≤ ts.length+1 →
      Ty d rest v tail → Ty (d+1) (tok "[" i::ts) (arrayNode i (some len) v) tail
  | map (i l r) : Ty k ts a (tok "]" r::rest) → Ty d rest b tail →
      Ty (max k d+1) (tok "map" i::tok "[" l::ts) (build "MapType" (i,b.span.2) [a,b]
        [("key",a.span),("value",b.span)]) tail

  | matrix {ts more : Tokens} (k a b c) :
      Term d {} 1 ts rows (tok "," b::more) →
      d ≤ ts.length+1 → Term q {} 1 more cols (tok "]" c::xs) → q ≤ more.length+1 →
      Ty n xs el tail → Ty (n+1) (tok "matrix" k::tok "[" a::ts)
        (build "MatrixType" (k,el.span.2) [rows,cols,el]
          [("columns",cols.span),("elem",el.span),("rows",rows.span)]) tail
  | layout (k i) (row : Bool) : Ty n xs el tail →
      Ty (n+1) (tok "#" k::tok (if row then "row_major" else "column_major") i::xs)
        (tagged (build "HelperType" (k,el.span.2) [el] [("expr",el.span)] [] (if row then "row_major" else "column_major"))
          (if row then "MatrixRowMajor" else "MatrixColumnMajor")) tail
  | set (k l r) : Ty d ts t (tok "]" r::tail) →
      Ty (d+1) (tok "set" k::tok "[" l::ts) (featureTree "SetType" "__thor_set_type" k (r+1) [t]) tail
  | bits {ts : Tokens} (k l r) :
      Term d {ranges := true} 1 ts el (tok "]" r::tail) → d ≤ ts.length+2 →
      Ty 1 (tok "bit_set" k::tok "[" l::ts)
        (build "BitSetType" (k,r+1) [el] [("elem",el.span)]) tail
  | bitsAs {ts : Tokens} (k l j r) :
      Term d {ranges := true} 1 ts el (tok ";" j::xs) → d ≤ ts.length+2 →
      Ty n xs base (tok "]" r::tail) → Ty (n+1) (tok "bit_set" k::tok "[" l::ts)
        (build "BitSetType" (k,r+1) [el,base] [("elem",el.span),("underlying",base.span)]) tail
  | bitField (k l) : Ty d ts base (tok "{" l::fieldsIn) → BitMembers q fieldsIn fs i tail →
      Ty (max d q+1) (tok "bit_field" k::ts)
        (build "BitFieldType" (k,i+1) (base::fs)
          [("base",base.span)] [("fields",fs.map Tree.span)]) tail
  | named : TypeName t → starts "." ts = false → TypeSuffix t.pos (nameTree t) ts v tail →
      Ty 1 (t::ts) v tail
  | qualified (j) : TypeName t → isName f = true → TypeSuffix t.pos (typeSelector t f) ts v tail →
      Ty 1 (t::tok "." j::f::ts) v tail
  | variadic (i) : Ty d ts v tail → Ty (d+1) (tok ".." i::ts)
      (build "Ellipsis" v.span [v] [("expr",v.span)]) tail
  | abi {name : Token} (flag k l) : Convention name → Signature (callable flag k) d (tok "(" l::ts) v tail →
      Ty (d+1) (callable flag k::name::tok "(" l::ts) (conventionTree name v) tail
  | callback (flag k) : Signature (callable flag k) d ts v tail →
      Ty (d+1) (callable flag k::ts) v tail
  | enumeration {ts : Tokens} (k l) : Actuals .brace (Term d) {} ts vs i tail →
      d ≤ ts.length+1 → Ty 1 (tok "enum" k::tok "{" l::ts)
        (build "EnumType" (k,i+1) vs [] [("members",vs.map Tree.span)]) tail

  | record {x : Token} (k a) : TypeParams d ts ps labels →
      Layout labels flags (tok "{" a::x::xs) → RecordFields q (x::xs) fs i tail →
      Ty (max d q + 1) (tok "struct" k::ts) (recordTree k ps x.pos i fs flags) tail
  | variants {body : Tokens} (k a) : TypeParams d ts ps (tok "{" a::body) → VariantList q body vs i tail →
      Ty (max d q + 1) (tok "union" k::ts) (unionTree k ps i vs) tail

inductive BitMember : Nat → Tokens → Tree → Tokens → Prop where
  | mk {x : Token} {more : Tokens} (i j) : x.text ≠ word "}" →
      (isName x || txt x == "_") = true → Ty d xs ty (tok "|" j::more) →
      Term k {} 1 more width tail → k ≤ more.length+1 →
      BitMember d (x::tok ":" i::xs)
        (build "Field" (x.pos,width.span.2) [nameTree x,ty,width]
          [("bit_size",width.span),("type",ty.span)] [("names",[extent x])]) tail

inductive BitMembers : Nat → Tokens → List Tree → Nat → Tokens → Prop where
  | empty (i) : BitMembers 0 (tok "}" i::tail) [] i tail
  | last : BitMember d ts v (tok "}" i::tail) → BitMembers d ts [v] i tail
  | more {ts next : Tokens} (j) : BitMember d ts v (tok "," j::next) → next.length < ts.length →
      BitMembers q next vs i tail → BitMembers (max d q) ts (v::vs) i tail

inductive TypeParams : Nat → Tokens → List Tree → Tokens → Prop where
  | bare : starts "(" ts = false → TypeParams 0 ts [] ts
  | generic (l i) : ListMode ts named → Slots named d ts fs i tail →
      TypeParams d (tok "(" l::ts) [resultsTree fs i] tail

inductive VariantList : Nat → Tokens → List Tree → Nat → Tokens → Prop where
  | empty (i) : VariantList 0 (tok "}" i::tail) [] i tail
  | last : starts "}" ts = false → Ty d ts v (tok "}" i::tail) → VariantList d ts [v] i tail
  | more {ts rest : Tokens} (k) : starts "}" ts = false → Ty d ts v (tok "," k::rest) →
      rest.length < ts.length → VariantList q rest vs i tail →
      VariantList (max d q) ts (v::vs) i tail

inductive RecordField : Nat → Tokens → Item → Tokens → Prop where
  | mk : Binders pre names → starts "}" (pre ++ ts) = false →
      starts ">" ts = false → starts "=" ts = false → starts ".." ts = false →
      Ty d ts v suffix → FieldEnd suffix tag tail →
      RecordField d (pre ++ ts) (recordEntry pre names v tag) tail

inductive RecordFields : Nat → Tokens → List Item → Nat → Tokens → Prop where
  | empty (i) : RecordFields 0 (tok "}" i::tail) [] i tail
  | last : RecordField d ts f (tok "}" i::tail) → RecordFields d ts [f] i tail
  | more {ts rest : Tokens} (k) : RecordField d ts f (tok "," k::rest) →
      rest.length < ts.length → RecordFields q rest fs i tail →
      RecordFields (max d q) ts (f::fs) i tail

inductive Slot : Bool → Nat → Tokens → Item → Tokens → Prop where
  | mk : FieldPrefix named pre names → starts ")" (pre ++ ts) = false →
      starts ">" ts = false → starts "=" ts = false →
      Ty depth ts t more → Fallback named more v rest →
      Slot named depth (pre ++ ts) (fieldEntry pre names named t v (starts ".." ts)) rest

  | inferred (auto : Bool) (i) : Binders pre (first::others) →
      starts ")" (pre ++ tok (if auto then ">" else "=") i::ts) = false →
      ValueTerm ts v rest →
      Slot true 0 (pre ++ tok (if auto then ">" else "=") i::ts)
        (inferredField pre first others auto i v) rest

inductive Slots : Bool → Nat → Tokens → List Item → Nat → Tokens → Prop where
  | empty (i) : Slots named 0 (tok ")" i::rest) [] i rest
  | last : Slot named d ts f (tok ")" i::rest) → Slots named d ts [f] i rest
  | more {ts next : Tokens} (j) : Slot named d ts f (tok "," j::next) →
      next.length < ts.length → Slots named k next fs i rest →
      Slots named (max d k) ts (f::fs) i rest

inductive Signature : Token → Nat → Tokens → Tree → Tokens → Prop where
  | none (l r) : ListMode ts named → Slots named d ts fs r rest → starts "->" rest = false →
      Signature kw d (tok "(" l::ts)
        (build "ProcedureType" (kw.pos,r+1) [paramTree ts fs r] [("params",(paramTree ts fs r).span)]) rest
  | diverging (l r j b) : ListMode ts named →
      Slots named d ts fs r (tok "->" j::tok "!" b::rest) →
      Signature kw d (tok "(" l::ts)
        (annotated (build "ProcedureType" (kw.pos,b+1) [paramTree ts fs r]
          [("params",(paramTree ts fs r).span)]) [("diverging","true")]) rest
  | single (l r j) : ListMode ts named → Slots named d ts fs r (tok "->" j::out) →
      starts "!" out = false → starts "(" out = false → Ty k out v rest →
      Signature kw (max d k) (tok "(" l::ts)
        (resultSig kw.pos (paramTree ts fs r) (build "Fields" v.span [fieldNode [] v]) v.span.2) rest
  | multiple (l r j a b) : ListMode ts named →
      Slots named d ts fs r (tok "->" j::tok "(" a::out) →
      ListMode out marked → Slots marked k out vs b rest →
      Signature kw (max d k) (tok "(" l::ts)
        (resultSig kw.pos (paramTree ts fs r) (resultsTree vs b) (b+1)) rest

end

def ReadsType (n : Nat) :=
  ∀ ⦃d ts v tail⦄, Ty d ts v tail → d ≤ n → typeTree n ts = some (v,tail)

theorem slotRead {n} (read : ReadsType n) {named d ts it rest} (h : Slot named d ts it rest)
    {val} (rv : DefaultReader val) (fuel) (ok : d ≤ n) :
    fieldItems (typeTree n) val ")" named (fuel+1) ts =
    continueFields (typeTree n) val named fuel it rest := by
  cases h with
  | @mk _ pre names ts _ t more v rest ns stop gt eq ty deflt =>
    have head : (if named then paramNames (pre ++ ts).length (pre ++ ts)
          else some ([],pre ++ ts)) = some (names,ts) := by
      cases ns with
      | blank => rfl
      | named h => exact bindersRead h ts (by simp)
    have take : (pre ++ ts).take ((pre ++ ts).length-ts.length) = pre := by simp
    rw [fieldItems.eq_2,notExpected stop]
    cases deflt with
    | absent h =>
      cases named <;> simp only [ite_true,Bool.false_eq_true,ite_false] at head
      all_goals
        simp only [head,bind,Option.bind_some,take,gt,eq,Bool.and_false,Bool.or_self,
          Bool.false_eq_true,ite_false,ite_true,read ty ok,pure,notExpected h]
        cases rest <;> rfl
    | present i h =>
      simp only [ite_true] at head
      have eqMark : ∀ xs, expect "=" (tok "=" i::xs) = some (tok "=" i,xs) := by intro; rfl
      simp only [head,bind,Option.bind_some,take,gt,eq,Bool.and_false,Bool.or_self,
        Bool.false_eq_true,ite_false,ite_true,read ty ok,pure,eqMark,rv h]
      cases rest <;> rfl

  | @inferred pre first others ts v rest auto i names stop term =>
    let op := tok (if auto then ">" else "=") i
    have ps := bindersRead names (op::ts) (n := (pre ++ op::ts).length) (by simp)
    have take : (pre ++ op::ts).take ((pre ++ op::ts).length-(op::ts).length) = pre := by simp
    rw [fieldItems.eq_2,notExpected stop]
    change (paramNames _ (pre ++ op::ts) >>= _) = _
    rw [ps]
    dsimp only [op] at take ⊢
    simp only [bind, Option.bind_some,take]
    cases auto <;> change (val ts >>= _) = _ <;> rw [rv term] <;> cases rest <;> rfl

theorem slotsRead {n} (read : ReadsType n) {named depth ts fs i tail} (h : Slots named depth ts fs i tail)
    {val} (rv : DefaultReader val) {fuel} (ok : depth ≤ n) (fit : ts.length < fuel) :
    fieldItems (typeTree n) val ")" named fuel ts = some (fs,tok ")" i,tail) := by
  induction fuel generalizing depth ts fs i tail with
  | zero => omega
  | succ f ih =>
    cases h with
    | empty => rfl
    | last a => rw [slotRead read a rv f ok]; rfl
    | @more _ d item k fs i rest ts next j a len later =>
      rw [slotRead read a rv f (n := n) (by omega)]
      change (fieldItems _ _ _ _ f next >>= _) = _
      rw [ih later (by omega) (by omega)]
      rfl

theorem resultFields {n} (read : ReadsType n) {ts named d fs r rest} (mode : ListMode ts named) (h : Slots named d ts fs r rest)
    (ok : d ≤ n) :
    params (typeTree n) ts = some (resultsTree fs r,tok ")" r,rest) := by
  simp only [ThorFrontParse.params,ThorFrontParse.fields,modeRead mode,slotsRead read h plainDefault ok (Nat.lt_succ_self _),
    bind,Option.bind_some,pure]
  cases fs with
  | nil => rfl
  | cons x xs =>
    simp [resultsTree,List.getLast?_cons]
    cases xs <;> simp [tok]

theorem fieldSpan {named d ts fs r rest} (h : Slots named d ts fs r rest) :
    (match fs.head?,fs.getLast? with
    | some a,some _ => ((ts.head?.map Token.pos).getD a.tree.span.1,r)
    | _,_ => (r,r)) = ((if fs.isEmpty then r else (ts.head?.map Token.pos).getD r),r) := by
  have ne : ts ≠ [] := by
    cases h with
    | empty => simp
    | last a | more _ a _ _ =>
      cases a with
      | mk ns _ _ _ ty _ => cases ty <;> simp
      | inferred => simp
  cases ts with
  | nil => contradiction
  | cons x xs =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      have someLast := List.getLast?_eq_some_getLast (l := f::fs) (by simp)
      rw [someLast]
      rfl

theorem signatureUsing {n} (read : ReadsType n) {d kw ts v rest} (h : Signature kw d ts v rest)
    {val} (rv : DefaultReader val) (ok : d ≤ n) :
    signatureWith (typeTree n) val kw ts = some (Item.mk v,rest) := by
  have start : ∀ l ts, expect "(" (tok "(" l::ts) = some (tok "(" l,ts) := by intro l ts; rfl
  have conv : ∀ l ts, (tok "(" l::ts).head?.filter
      (fun t => t.text.head? == some 34 || t.text.head? == some 96) = none := by intro l ts; rfl
  have arrow : ∀ j ts, expect "->" (tok "->" j::ts) = some (tok "->" j,ts) := by intro j ts; rfl
  cases h with
  | none l r mode fs no =>
    simp only [signatureWith,conv,Option.isSome_none,Bool.false_eq_true,ite_false,start,
      bind,Option.bind_some,modeRead mode,slotsRead read fs rv ok (Nat.lt_succ_self _),
      notExpected no]
    rfl
  | diverging l r j b mode fs =>
    have bang : expect "!" (tok "!" b::rest) = some (tok "!" b,rest) := rfl
    simp only [signatureWith,conv,Option.isSome_none,Bool.false_eq_true,ite_false,start,
      bind,Option.bind_some,modeRead mode,slotsRead read fs rv ok (Nat.lt_succ_self _),arrow,bang]
    rfl
  | single l r j mode fs bang left ty =>
    simp only [signatureWith,conv,Option.isSome_none,Bool.false_eq_true,ite_false,start,
      bind,Option.bind_some,modeRead mode,slotsRead read fs rv (n := n) (by omega) (Nat.lt_succ_self _),
      arrow,notExpected bang,notExpected left,read ty (by omega),pure]
    rfl
  | multiple l r j a b mode fs mode2 vs =>
    have noBang : ∀ ts, expect "!" (tok "(" a::ts) = none := by intro; rfl
    simp only [signatureWith,conv,Option.isSome_none,Bool.false_eq_true,ite_false,start,
      bind,Option.bind_some,modeRead mode,slotsRead read fs rv (n := n) (by omega) (Nat.lt_succ_self _),
      arrow,noBang,resultFields read mode2 vs (n := n) (by omega),pure]
    rfl

def recordNext (n fuel : Nat) (f : Item) (ts : Tokens) : Option (List Item × Token × Tokens) := do
  if let some (_,more) := expect "," ts then
    let (fs,close,tail) ← fieldItems (typeTree n) plainValue "}" true fuel more
    return (f::fs,close,tail)
  let (close,tail) ← expect "}" ts
  return ([f],close,tail)

theorem recordFieldRead {n} (read : ReadsType n) {d ts f tail}
    (h : RecordField d ts f tail) (ok : d ≤ n) (fuel) :
    fieldItems (typeTree n) plainValue "}" true (fuel+1) ts = recordNext n fuel f tail := by
  cases h with
  | @mk pre names ts d ty suffix tag rest namesOk start gt eq var head finish =>
    have binders := bindersRead namesOk ts (n := (pre ++ ts).length) (by simp)
    have take : (pre ++ ts).take ((pre ++ ts).length-ts.length) = pre := by simp
    rw [fieldItems.eq_2,notExpected start]
    simp only [ite_true,binders,bind,Option.bind_some,take,gt,eq,var,Bool.true_and,
      Bool.or_self,Bool.false_eq_true,ite_false,read head ok,pure]
    cases finish with
    | comma => rfl
    | close => rfl
    | tagged quoted no =>
      simp only [expect.eq_2,beq_eq_false_iff_ne.mpr no,Bool.false_eq_true,ite_false,
        Option.map_none,List.head?_cons,Option.filter,beq_self_eq_true,quoted,Bool.and_self,ite_true]
      rfl

theorem recordFieldsRead {n} (read : ReadsType n) {d ts fs i tail}
    (h : RecordFields d ts fs i tail) (ok : d ≤ n) {f} (fit : ts.length < f) :
    fieldItems (typeTree n) plainValue "}" true f ts = some (fs,tok "}" i,tail) := by
  induction f generalizing d ts fs i tail with
  | zero => omega
  | succ f ih =>
    cases h with
    | empty => rfl
    | last a => rw [recordFieldRead read a ok f]; rfl
    | @more d item q fs i rest ts next j a len later =>
      rw [recordFieldRead read a (by omega) f]
      change (fieldItems _ _ _ _ f next >>= _) = _
      rw [ih later (by omega) (by omega)]
      rfl

theorem variantListRead {n} (read : ReadsType n) {d ts vs i tail}
    (h : VariantList d ts vs i tail) (ok : d ≤ n) {f} (fit : ts.length < f) :
    typeList (typeTree n) false f ts = some (vs,tok "}" i,tail) := by
  induction f generalizing d ts vs i tail with
  | zero => omega
  | succ f ih =>
    cases h with
    | empty => rfl
    | last start a =>
      obtain _ | ⟨t,more⟩ := ts
      · cases a
      rw [typeList.eq_2,notExpected start]
      change (typeTree n _ >>= _) = _
      rw [read a ok]
      rfl
    | @more d v q vs i rest ts next j start a len later =>
      obtain _ | ⟨t,more⟩ := ts
      · cases a
      rw [typeList.eq_2,notExpected start]
      change (typeTree n _ >>= _) = _
      rw [read a (by omega)]
      change (typeList _ _ f next >>= _) = _
      rw [ih later (by omega) (by omega)]
      rfl

def bitRest (n f : Nat) (item : Tree) (ts : Tokens) : Option (List Tree × Token × Tokens) := do
  if let some (_,tail) := expect "," ts then
    let (others,close,tail) ← typeList (typeTree n) true f tail
    return (item::others,close,tail)
  let (close,tail) ← expect "}" ts
  return ([item],close,tail)

theorem bitMemberRead {n} (read : ReadsType n) {d ts v rest}
    (h : BitMember d ts v rest) (ok : d ≤ n) (f) :
    typeList (typeTree n) true (f+1) ts = bitRest n f v rest := by
  cases h with
  | @mk d xs ty k width tail x more i j start name child sz len =>
    have count : expression more = some (width,rest) := termRead _ (Nat.le_trans len (exprFuel more)) sz
    have stop : expect "}" (x::tok ":" i::xs) = none := by simp [expect,start]
    rw [typeList.eq_2,stop]
    simp only [name,guard,ite_true,bind,Option.bind_some,pure]
    change (typeTree n xs >>= _) = _
    rw [read child ok]
    change (expression more >>= _) = _
    rw [count]
    rfl

theorem bitMembersRead {n} (read : ReadsType n) {d ts vs i tail}
    (h : BitMembers d ts vs i tail) (ok : d ≤ n) {f} (fit : ts.length < f) :
    typeList (typeTree n) true f ts = some (vs,tok "}" i,tail) := by
  induction f generalizing d ts vs i tail with
  | zero => omega
  | succ f ih =>
    cases h with
    | empty => rfl
    | last a => rw [bitMemberRead read a ok f]; rfl
    | @more d v q vs i rest ts next j a len later =>
      have shorter : next.length < f := by
        cases a
        simp only [List.length_cons] at fit len
        omega
      rw [bitMemberRead read a (by omega) f]
      change (typeList _ _ f next >>= _) = _
      rw [ih later (by omega) shorter]
      rfl

theorem typeRead {d ts v tail} (h : Ty d ts v tail) {n} (fuel : d ≤ n) :
    typeTree n ts = some (v,tail) := by
  induction n generalizing d ts v tail with
  | zero => cases h <;> omega
  | succ n ih =>
    have read : ReadsType n := fun {_ _ _ _} a b => ih a b
    cases h with
    | name ok dot call => exact typeNameRead ok n _ _ dot call
    | typeId => rfl
    | @generic t tail i name skip =>
      rw [typeTree.eq_def]
      change (guard (isName t) >>= _) = _
      rw [name]
      have no := notExpected skip
      rw [no]
      rfl
    | @specialize t d ts v tail i j name child =>
      rw [typeTree.eq_def]
      change (guard (isName t) >>= _) = _
      rw [name]
      change (typeTree n ts >>= _) = _
      rw [read child (by omega)]
      rfl
    | @pointer _ ts _ _ _ child | @many _ ts _ _ _ _ _ child | @distinct _ ts _ _ _ child | @slice _ ts _ _ _ _ child | @dynamic _ ts _ _ _ _ _ child =>
      rw [typeTree.eq_def]
      change (typeTree n ts >>= _) = _
      rw [read child (by omega)]
      rfl
    | @array k len rest d v tail ts i j ptr close dyn a fit child =>
      have count : expression ts = some (len,tok "]" j::rest) :=
        termRead _ (Nat.le_trans fit (exprFuel ts)) a
      rw [typeTree.eq_def]
      have sq : txt (tok "[" i) = "[" := rfl
      have endAt : expect "]" (tok "]" j::rest) = some (tok "]" j,rest) := rfl
      simp [sq,ptr,close,dyn,count,endAt,read child (by omega)]
      rfl
    | @map k ts a rest d b tail i l r left right =>
      rw [typeTree.eq_def]
      change (typeTree n ts >>= _) = _
      rw [read left (by omega)]
      change (typeTree n rest >>= _) = _
      rw [read right (by omega)]
      rfl
    | @matrix d rows q cols xs dep el _ ts more k a b c row len col len2 child =>
      have left : expression ts = some (rows,tok "," b::more) :=
        termRead _ (Nat.le_trans len (exprFuel ts)) row
      have right : expression more = some (cols,tok "]" c::xs) :=
        termRead _ (Nat.le_trans len2 (exprFuel more)) col
      rw [typeTree.eq_def]
      change (expression ts >>= _) = _
      rw [left]
      change (expression more >>= _) = _
      rw [right]
      change (typeTree n xs >>= _) = _
      rw [read child (by omega)]
      rfl
    | @layout dep xs el _ k i row child =>
      cases row <;> rw [typeTree.eq_def] <;>
        change (typeTree n xs >>= _) = _ <;> rw [read child (by omega)] <;> rfl
    | @set d ts t _ k l r child =>
      rw [typeTree.eq_def]
      change (typeTree n ts >>= _) = _
      rw [read child (by omega)]
      rfl
    | @bits d el _ ts k l r e len =>
      have elem := termRead {} (Nat.le_trans len (exprFuel (tok "[" l::ts))) e
      rw [typeTree.eq_def]
      change (expr _ _ 1 ts >>= _) = _
      unfold expr
      rw [elem]
      rfl
    | @bitsAs d el xs dep base _ ts k l j r e len child =>
      have elem := termRead {} (Nat.le_trans len (exprFuel (tok "[" l::ts))) e
      rw [typeTree.eq_def]
      change (expr _ _ 1 ts >>= _) = _
      unfold expr
      rw [elem]
      change (typeTree n xs >>= _) = _
      rw [read child (by omega)]
      rfl
    | @bitField d ts base fieldsIn q fs i _ k l child members =>
      rw [typeTree.eq_def]
      change (typeTree n ts >>= _) = _
      rw [read child (by omega)]
      change (typeList _ _ (fieldsIn.length+1) fieldsIn >>= _) = _
      rw [bitMembersRead read members (by omega) (Nat.lt_succ_self _)]
      rfl
    | named name no app =>
      rw [namedTypeRead name,notExpected no]
      exact typeApplicationRead app
    | @qualified t f ts v _ j name valid app =>
      have dot : expect "." (tok "." j::f::ts) = some (tok "." j,f::ts) := rfl
      rw [namedTypeRead name,dot]
      simp [valid,guard]
      exact typeApplicationRead app
    | @variadic d ts v tail i child =>
      rw [typeTree.eq_def]
      change (typeTree n ts >>= _) = _
      rw [read child (by omega)]
      rfl
    | abi flag k l conv sig =>
      have head := conventionRead conv (signatureUsing read sig plainDefault (by omega))
      cases flag <;> rw [typeTree.eq_def] <;>
        change (signatureWith _ _ _ _ >>= _) = _ <;> rw [head] <;> rfl
    | callback flag k sig =>
      have head := signatureUsing read sig plainDefault (by omega)
      cases flag <;> rw [typeTree.eq_def] <;>
        change (signatureWith _ _ _ _ >>= _) = _ <;> rw [head] <;> rfl
    | @enumeration d vs i _ ts k l fit len =>
      have hd : args (expr (ts.length+1) {}) "}" (ts.length+1) ts =
          some (vs,tok "}" i,tail) := elementsRead (termRead _ len) fit (Nat.lt_succ_self _)
      rw [typeTree.eq_def]
      change (args (expr (ts.length+1) {}) "}" (ts.length+1) ts >>= _) = _
      rw [hd]
      rfl

    | @record d ts ps labels flags xs q fs i _ x k a params layout fields =>
      have group := recordFieldsRead read fields (by omega) (Nat.lt_succ_self _)
      simp only [List.length_cons] at group
      have brace : expect "{" (tok "{" a::x::xs) = some (tok "{" a,x::xs) := rfl
      rw [typeTree.eq_def]
      cases params with
      | bare no =>
        simp [show txt (tok "struct" k) = "struct" from rfl,notExpected no,layoutRead layout,brace,ThorFrontParse.fields,group,recordTree]
        all_goals cases flags <;> rfl
      | @generic us named d fs _ l i mode fieldsOk =>
        have hd := resultFields read mode fieldsOk (by omega)
        have op : expect "(" (tok "(" l::us) = some (tok "(" l,us) := rfl
        simp [show txt (tok "struct" k) = "struct" from rfl,op,hd,layoutRead layout,brace,ThorFrontParse.fields,group,recordTree]
        all_goals cases flags <;> rfl

    | @variants d ts ps q vs i _ body k a params variants =>
      have brace : expect "{" (tok "{" a::body) = some (tok "{" a,body) := rfl
      have noHash : starts "#" (tok "{" a::body) = false := rfl
      have members := variantListRead read variants (by omega) (Nat.lt_succ_self _)
      rw [typeTree.eq_def]
      cases params with
      | bare no =>
        simp [show txt (tok "union" k) = "union" from rfl,notExpected no,noHash,brace,members,unionTree]
        all_goals rfl
      | @generic us named d fs _ l i mode fieldsOk =>
        have hd := resultFields read mode fieldsOk (by omega)
        have op : expect "(" (tok "(" l::us) = some (tok "(" l,us) := rfl
        simp [show txt (tok "union" k) = "union" from rfl,op,hd,noHash,brace,members,unionTree]
        all_goals rfl

theorem signatureTotal {d kw ts v rest} (h : Signature kw d ts v rest)
    {val} (rv : DefaultReader val) {n} (ok : d ≤ n) :
    signatureWith (typeTree n) val kw ts = some (Item.mk v,rest) :=
  signatureUsing (fun {_ _ _ _} t k => typeRead t k) h rv ok

abbrev Element := Tokens → Item → Tokens → Prop

-- After Names consumes the first colon, the variable grammar is independent
-- of scope and of whether the enclosing block allows an implicit return.
-- Constants (a second colon) have separate syntax.
def scopedItem (scopes : List Nat) (v : Item) : Item :=
  let .node r cs fs info := v.tree
  ⟨.node r cs fs {info with edits := scopes.map (fun i => (i,i+1,"")) ++ info.edits}⟩

inductive Variable (p : Extensions) (x : Token) (more : Tokens) : List Nat → Element where
  | inferred (j) (op : String) : (op = "=" ∨ op = ">") →
    ExprValues p ts vs rest → ts ≠ [] → vs.getLast? = some last →
    Variable p x more scopes (tok op j::ts)
      (scopedItem scopes (variableItem x more none (some (tok op j)) vs last)) rest
  | typed (j) (op : String) {ts : Tokens} : (op = "=" ∨ op = ">") →
    starts ":" ts = false → starts "=" ts = false → starts ">" ts = false →
    Ty d ts t (tok op j::rhs) → d ≤ ts.length →
    ExprValues p rhs vs rest → rhs ≠ [] → vs.getLast? = some last →
    Variable p x more [] ts (variableItem x more (some t) (some (tok op j)) vs last) rest
  | bare {ts : Tokens} : starts ":" ts = false → starts "=" ts = false → starts ">" ts = false →
    Ty d ts t rest → d ≤ ts.length → boundary rest = true →
    Variable p x more [] ts (variableItem x more (some t) none [] t) rest

theorem variableSimple {p reader x y zs more scopes rhs d rest} (accept : Recognizes p reader) (flag : Bool)
    (h : Ordinary x)
    (names : nameGroup (x::y::zs) = some (x::more,scopes,rhs)) (v : Variable p x more scopes rhs d rest) :
    simpleWith reader flag (x::y::zs) = some (d,rest) := by
  have a := h.wordOK
  simp at a
  rcases a with ⟨_,_,_,_,_,_,_,_,q,u,b,c⟩
  have skip : starts ":" rhs = false := by
    cases v with
    | inferred j op kind => rcases kind with rfl|rfl <;> rfl
    | typed _ _ _ cond | bare cond => exact cond
  have miss := notExpected skip
  have allowed : (scopes.isEmpty || starts "=" rhs || starts ">" rhs) = true := by
    cases v with
    | inferred j op kind => rcases kind with rfl|rfl <;> simp [starts,tok,word]
    | typed | bare => rfl
  simp only [simpleWith,beq_eq_false_iff_ne.mpr q,beq_eq_false_iff_ne.mpr u,
    beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr c,Bool.or_self,Bool.false_eq_true,
    ite_false,names,allowed,miss]
  cases v with
    | @inferred ts vs rest last scopes j op kind args ne endAt =>
      rcases kind with rfl|rfl
      all_goals
        change (resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts >>= _) = _
        rw [readExprValues accept args ne]
        simp only [declItem,List.head?_cons,bind,Option.bind_some,endAt]
        rfl
    | @typed _ _ rhs _ _ _ j op ts kind c1 c2 c3 ty fit args ne endAt =>
      rcases kind with rfl|rfl
      all_goals
        simp only [c1,c2,c3,Bool.or_self,Bool.false_eq_true,ite_false,typeRead ty fit]
        change (resultList (exprUsing reader (expressionFuel rhs) {}) rhs.length rhs >>= _) = _
        rw [readExprValues accept args ne]
        simp only [declItem,List.head?_cons,bind,Option.bind_some,endAt]
        rfl
    | bare c1 c2 c3 ty fit stop =>
      simp only [c1,c2,c3,Bool.or_self,Bool.false_eq_true,ite_false,typeRead ty fit,
        bind,Option.bind_some,pure,stop,ite_true]
      rfl

-- Procedure bodies, nested sentences and control-flow headers share the
-- same binding form. Their readers choose the permitted expression grammar.
inductive LocalBinding (p : Extensions) : Element where
  | mk {rhs : Tokens} : Ordinary x → Names (x::y::xs) (x::more) scopes →
      Variable p x more scopes rhs d rest → LocalBinding p ((x::y::xs) ++ rhs) d rest

theorem simpleBinding {p reader ts d rest} (flag) (accept : Recognizes p reader)
    (h : LocalBinding p ts d rest) : simpleWith reader flag ts = some (d,rest) := by
  cases h with
  | @mk x y xs more scopes d rest rhs o names decl =>
    have parsed := group names rhs
    rw [List.cons_append,List.cons_append] at parsed
    rw [List.cons_append,List.cons_append]
    exact variableSimple accept flag o parsed decl

theorem bindRead {p ts d rest} (n flag)
    (accept : Recognizes p (literalReader (fun f => blockWith (statement n f))))
    (h : LocalBinding p ts d rest) : statement (n+1) flag ts = some (d,rest) := by
  have read := simpleBinding flag accept h
  cases h with
  | mk o _ _ =>
    rw [List.cons_append,plainStmt o]
    exact read

inductive Sentence : Nat → Bool → Tokens → Item → Tokens → Prop where
  | localVar : LocalBinding {} ts d rest → Sentence 1 flag ts d rest
  | assign (j) : NonDecl x y → Values (x::y::ts) vs (tok "=" j::right) →
      Values right us rest → right ≠ [] → us.getLast? = some last →
      Sentence 1 flag (x::y::ts) (Item.mk (build "Assignment" (x.pos,last.span.2)
        (vs ++ us) [] [("lhs",vs.map Tree.span),("rhs",us.map Tree.span)] "=")) rest
  | result (i) : Values ts vs rest → boundary ts = false → vs.getLast? = some last →
      Sentence 1 flag (tok "return" i::ts) (Item.mk (ret i last.span.2 vs)) rest
  | invoke : NonDecl x y → Values (x::y::ts) [v] rest → ThorFrontParse.boundary rest = true →
      (let .node r cs _ _ := v; invokeStmt r cs = true) →
      Sentence 1 false (x::y::ts)
        (Item.mk (build "ExpressionStatement" v.span [v] [("expr",v.span)])) rest
  | switchTail (i) : Values (tok "switch" i::ts) [v] rest → Ending rest b tail →
      Sentence 1 true (tok "switch" i::ts) (Item.mk (ret v.span.1 v.span.2 [v])) rest
  | implicit : NonDecl x y → Values (x::y::ts) [v] rest → Ending rest b tail →
      Sentence 1 true (x::y::ts) (Item.mk (ret v.span.1 v.span.2 [v])) rest
  | skip (i) : Sentence 1 flag (tok "continue" i::rest)
      (Item.mk (build "Other" (i,i+8) (op := "continue"))) rest
  | leave (i) : Sentence 1 flag (tok "break" i::rest)
      (Item.mk (build "Other" (i,i+5) (op := "break"))) rest
  | bare (i) : ThorFrontParse.boundary rest = true →
      Sentence 1 flag (tok "return" i::rest) (Item.mk (ret i (i+6) [])) rest
  | deferred (i) : Sentence d false ts a rest →
      Sentence (d+1) flag (tok "defer" i::ts)
        (Item.mk (build "Defer" (i,a.tree.span.2) [a.tree] [("stmt",a.tree.span)])) rest
  | ifDo (i j) : Term d {} 1 hd v [] → d ≤ hd.length+1 →
      beforeBodyAt 0 (hd ++ tok "do" j::ts) = hd →
      hd.takeWhile (fun t => txt t != ";") = hd →
      Sentence k false ts a rest → starts "else" rest = false →
      Sentence (k+1) flag (tok "if" i::(hd ++ tok "do" j::ts))
        (conditional (tok "if" i) none v (Item.mk (build "Block" a.tree.span [a.tree])) none) rest

theorem sentenceRead {d flag ts it rest} (h : Sentence d flag ts it rest)
    {n} (enough : d ≤ n) : statement n flag ts = some (it,rest) := by
  induction h generalizing n with
  | localVar h => cases n with
    | zero => omega
    | succ n => exact bindRead n _ (noLiteral _) h
  | assign j h lhs rhs ne last => cases n with
    | zero => omega
    | succ n => exact assignmentRead n _ j h lhs rhs ne last
  | result i a bd last => cases n with
    | zero => omega
    | succ n => exact returnRead i n _ (noLiteral _) a bd last
  | @invoke x y ts v rest h a bd call => cases n with
    | zero => omega
    | succ n => cases v; exact invocationStmt n false (noLiteral _) h a (.inr ⟨rfl,bd⟩) (.inr call)
  | switchTail i a endMark => cases n with
    | zero => omega
    | succ n => exact switchStmt i n a endMark
  | implicit h a endMark => cases n with
    | zero => omega
    | succ n => exact expressionStmt n true (noLiteral _) h a (.inl ⟨_,_,endMark⟩) (.inl rfl)
  | @skip flag _ _ | @leave flag _ _ => cases n with
    | zero => omega
    | succ n => cases flag <;> rfl
  | @bare tail flag i bd => cases n with
    | zero => omega
    | succ n => cases flag <;>
      change (if ThorFrontParse.boundary tail then some (Item.mk (ret i (i+6) []),tail) else _) = _ <;>
      rw [bd] <;> rfl
  | @deferred d ts a rest flag i _ ih => cases n with
    | zero => omega
    | succ n =>
      rw [statement.eq_2]
      cases flag <;> change (statement n false ts >>= _) = _
      all_goals rw [ih (by omega)]
      all_goals rfl
  | @ifDo d hd v ts k a rest flag i j expr depth header clean _ noElse ih =>
    cases n with
    | zero => omega
    | succ n =>
      have cond : expression hd = some (v,[]) :=
        termRead _ (Nat.le_trans depth (exprFuel hd)) expr
      have start : beforeBody (hd ++ tok "do" j::ts) = hd := by
        simp only [beforeBody,header,List.drop_left]
        rfl
      have init : initPart hd = some (none,hd) := by simp [initPart,clean]
      have no : expect "else" rest = none := by
        cases rest <;> simp [starts,expect] at noElse ⊢
        exact noElse
      rw [statement.eq_2]
      cases flag <;> change control (fun b => blockWith (statement n b)) (statement n false) (tok "if" i) (hd ++ tok "do" j::ts) = _
      all_goals
        have doToken : expect "do" (tok "do" j::ts) = some (tok "do" j,ts) := rfl
        have kw : txt (tok "if" i) = "if" := rfl
        simp [ThorFrontParse.control,start,kw,doToken,ih (n := n) (by omega),init,cond,no]
        rfl

inductive Rows : Nat → Bool → Tokens → List Item → Nat → Tokens → Prop where
  | empty (b) : Rows 0 flag (tok "}" b::tail) [] b tail
  | last : x.text ≠ word "}" → Sentence d flag (x::ts) it (tok "}" b::tail) →
      Rows d flag (x::ts) [it] b tail
  | next {ts rest : Tokens} (i) : x.text ≠ word "}" →
      Sentence d flag (x::ts) it (tok ";" i::rest) → rest.length ≤ ts.length →
      Rows k flag rest more b tail → Rows (max d k) flag (x::ts) (it::more) b tail

theorem rowsRead {d flag ts items b tail} (h : Rows d flag ts items b tail)
    {n fuel} (depth : d ≤ n) (enough : ts.length < fuel) :
    statements (statement n flag) fuel ts = some (items,tok "}" b,tail) := by
  induction h generalizing fuel with
  | empty b =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | @last d flag x ts it b tail start a =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at enough
      rw [statements.eq_2,show expect "}" (x::ts) = none by simp [expect,start]]
      simp only [sentenceRead a depth]
      cases f with
      | zero => omega
      | succ f => rfl
  | @next d flag x it k more b tail ts rest i start a len _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at enough
      have moreRead := ih (fuel := f) (by omega) (by omega)
      rw [statements.eq_2,show expect "}" (x::ts) = none by simp [expect,start]]
      simp only [sentenceRead a (n := n) (by omega)]
      change (statements _ f rest >>= _) = _
      rw [moreRead]
      rfl

def blockItem (a b : Nat) (items : List Item) :=
  Item.mk (build "Block" (a,b+1) (items.map Item.tree))

theorem compoundRead {d flag ts items b tail} (h : Rows d flag ts items b tail)
    (a) {n} (depth : d ≤ n) :
    block n flag (tok "{" a::ts) = some (blockItem a b items,tail) := by
  unfold block blockWith
  change (statements _ (ts.length+1) ts >>= _) = _
  rw [rowsRead h depth (Nat.lt_succ_self _)]
  rfl

inductive Members (elem : Element) : Tokens → List Item → Nat → Tokens → Prop where
  | endBlock (b) : Members elem (tok "}" b::tail) [] b tail
  | next {x : Token} {ts rest : Tokens} (j) : x.text ≠ word "}" →
      elem (x::ts) d (tok ";" j::rest) → rest.length ≤ ts.length →
      Members elem rest ds b tail → Members elem (x::ts) (d::ds) b tail
  | last {x : Token} : x.text ≠ word "}" → elem (x::ts) d (tok "}" b::tail) →
      Members elem (x::ts) [d] b tail

theorem membersRead {elem read ts ds b tail} (h : Members elem ts ds b tail)
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    {fuel} (fit : ts.length < fuel) :
    statements read fuel ts = some (ds,tok "}" b,tail) := by
  induction h generalizing fuel with
  | endBlock => cases fuel with
    | zero => omega
    | succ n => rfl
  | @next d ds b tail x ts rest j start item len _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at fit
      rw [statements.eq_2,show expect "}" (x::ts) = none by simp [expect,start]]
      simp only [one item]
      change (statements _ f rest >>= _) = _
      rw [ih (by omega)]
      rfl
  | @last ts d b tail x start item =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at fit
      rw [statements.eq_2,show expect "}" (x::ts) = none by simp [expect,start]]
      simp only [one item]
      cases f with
      | zero => omega
      | succ f => rfl

theorem memberBlock {elem read ts ds b tail} (h : Members elem ts ds b tail)
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest)) (a) :
    blockWith read (tok "{" a::ts) = some (blockItem a b ds,tail) := by
  unfold blockWith
  change (statements _ (ts.length+1) ts >>= _) = _
  rw [membersRead h one (Nat.lt_succ_self _)]
  rfl

structure TestExpr (ts : Tokens) (x : Tree) : Prop where
  simple : ts.takeWhile (fun t => txt t != ";") = ts
  syntaxTree : ∃ d, Term d {} 1 ts x [] ∧ d ≤ ts.length+1

theorem testRead {ts x} (h : TestExpr ts x) :
    initPart ts = some (none,ts) ∧ expression ts = some (x,[]) := by
  obtain ⟨hd,d,t,fit⟩ := h
  exact ⟨by simp [initPart,hd],termRead _ (Nat.le_trans fit (exprFuel ts)) t⟩

def whileLoop (i : Nat) (v : Tree) (body : Item) :=
  Item.mk (build "For" (i,body.tree.span.2) [v,body.tree] [("body",body.tree.span),("cond",v.span)])

theorem loopRead {ts x} (h : TestExpr ts x) (condition : iteration ts = none) (i body) :
    loopTree (tok "for" i) ts body = some (whileLoop i x body) := by
  have nonempty : ts ≠ [] := by
    intro eq
    subst ts
    obtain ⟨d,t,_⟩ := h.syntaxTree
    cases d with
    | zero => contradiction
    | succ d => obtain ⟨_,_,_,_,a,_⟩ := t; exact (nonemptyHead a).elim
  have ht := testRead h
  simp [loopTree,ht.1,condition,h.simple,nonempty,ht.2]
  rfl

-- A range loop binds one or two names. Keep the address operator in the
-- name span, while the enclosing field also includes any type and parens.
inductive LoopName : Tokens → Tree → Tokens → Prop where
  | value : (isName a || txt a == "_") = true → a.text ≠ word "(" → a.text ≠ word "&" →
      LoopName (a::rest) (nameTree a) rest
  | address (i) : (isName a || txt a == "_") = true →
      LoopName (tok "&" i::a::rest) (unary (tok "&" i) (nameTree a)) rest

def loopField (s : ThorIndexRoute.Span) (x ty : Tree) : IterationVar :=
  ⟨build "FieldValue" s [x,ty] [("field",x.span),("value",ty.span)],x.span,some ty.span⟩

inductive LoopVar (second : Bool) : Tokens → IterationVar → Tokens → Prop where
  | plain : LoopName ts x tail → starts ":" tail = false → LoopVar second ts ⟨x,x.span,none⟩ tail
  | typed {rhs : Tokens} (k) : second = false → LoopName ts x (tok ":" k::rhs) →
      Ty d rhs ty tail → d ≤ rhs.length+1 →
      LoopVar second ts (loopField (x.span.1,ty.span.2) x ty) tail
  | grouped {rhs : Tokens} (a k b) : LoopName ts x (tok ":" k::rhs) →
      Ty d rhs ty (tok ")" b::tail) → d ≤ rhs.length+1 →
      LoopVar second (tok "(" a::ts) (loopField (a,b+1) x ty) tail

theorem loopVarRead {second ts x tail} (h : LoopVar second ts x tail) : iterVar second ts = some (x,tail) := by
  have par (a ts) : expect "(" (tok "(" a::ts) = some (tok "(" a, ts) := rfl
  have ref (a ts) : expect "&" (tok "&" a::ts) = some (tok "&" a, ts) := rfl
  have nop (a ts) : expect "(" (tok "&" a::ts) = none := rfl
  have close (a ts) : expect ")" (tok ")" a::ts) = some (tok ")" a, ts) := rfl
  have colon (a ts) : starts ":" (tok ":" a::ts) = true := rfl
  have skip (a : Token) (ts : Tokens) (n : String) (no : a.text ≠ word n) :
      expect n (a::ts) = none := by simp [expect,no]
  cases h with
  | plain name no =>
    cases name with
    | value ok l r => simp [iterVar,skip _ _ _ l,skip _ _ _ r,ok,no,guard]
    | address i ok => simp [iterVar,ref,nop,ok,no,guard]
  | typed k first name ty fit =>
    subst second
    have read := typeRead ty fit
    cases name with
    | value ok l r => simp [iterVar,skip _ _ _ l,skip _ _ _ r,ok,colon,guard,read,loopField]
    | address i ok => simp [iterVar,ref,nop,ok,colon,guard,read,loopField]
  | grouped a k b name ty fit =>
    have read := typeRead ty fit
    cases name with
    | value ok _ r => simp [iterVar,par,skip _ _ _ r,ok,colon,guard,read,close,loopField] <;> rfl
    | address i ok => simp [iterVar,par,ref,ok,colon,guard,read,close,loopField] <;> rfl

inductive Iterates : Tokens → List IterationVar → Tree → Prop where
  | one {rhs : Tokens} (i) : LoopVar false ts v (tok "in" i::rhs) →
      Term d {ranges := true} 1 rhs x [] → d ≤ rhs.length+1 → Iterates ts [v] x
  | two {rhs : Tokens} (j i) : LoopVar false ts v (tok "," j::next) →
      LoopVar true next y (tok "in" i::rhs) → Term d {ranges := true} 1 rhs x [] →
      d ≤ rhs.length+1 → Iterates ts [v,y] x

theorem iterationRead {ts vs x} (h : Iterates ts vs x) : iteration ts = some (vs,x) := by
  have inTok (i ts) : expect "in" (tok "in" i::ts) = some (tok "in" i,ts) := rfl
  have single (i ts) : expect "," (tok "in" i::ts) = none := rfl
  have pair (i ts) : expect "," (tok "," i::ts) = some (tok "," i,ts) := rfl
  cases h with
  | one i head term fit =>
    have read := termRead {} (Nat.le_trans fit (exprFuel _)) term
    simp [iteration,loopVarRead head,single,inTok,expr,read]
  | two j i head second term fit =>
    have read := termRead {} (Nat.le_trans fit (exprFuel _)) term
    simp [iteration,loopVarRead head,pair,loopVarRead second,inTok,expr,read]

def collectionLoop (k : Nat) (vs : List IterationVar) (x : Tree) (body : Item) :=
  let bindings := vs.map IterationVar.binding
  let types := fun (i : Nat) role => ((vs[i]?).bind IterationVar.ty).toList.map (role,·)
  Item.mk (build "Range" (k,body.tree.span.2) (bindings ++ [x,body.tree])
    ([("body",body.tree.span),("expr",x.span)] ++ types 1 "index_type" ++ types 0 "value_type")
    [("bindings",bindings.map Tree.span),("names",vs.map IterationVar.name)])

theorem collectionRead {ts vs x} (h : Iterates ts vs x)
    (simple : ts.takeWhile (fun t => txt t != ";") = ts) (k body) :
    loopTree (tok "for" k) ts body = some (collectionLoop k vs x body) := by
  simp [loopTree,initPart,simple,iterationRead h,collectionLoop]
  rfl

-- Statement arms consume zero or more commands. The colon ends an
-- empty case. Otherwise the last command or its terminator ends it.
inductive ArmBody (elem : Element) : Tokens → List Item → Option Nat → Tokens → Prop where
  | empty : (starts "case" ts || starts "}" ts) = true → ArmBody elem ts [] none ts
  | next {ts rest : Tokens} (j) : (starts "case" ts || starts "}" ts) = false →
      elem ts d (tok ";" j::rest) → rest.length < ts.length →
      ArmBody elem rest ds stop tail →
      ArmBody elem ts (d::ds) (some (stop.getD (j+1))) tail
  | last (j) : (starts "case" ts || starts "}" ts) = false → ts ≠ [] →
      elem ts d (tok "}" j::tail) → ArmBody elem ts [d] (some d.tree.span.2) (tok "}" j::tail)

theorem armBodyRead {elem read ts ds stop tail} (h : ArmBody elem ts ds stop tail)
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    {fuel} (fit : ts.length < fuel) :
    caseBody read fuel ts = some (ds,stop,tail) := by
  induction h generalizing fuel with
  | empty hit => cases fuel with
    | zero => omega
    | succ => rw [caseBody.eq_2,hit]; rfl
  | @next d ds stop tail ts rest j no item len _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have more := ih (fuel := f) (by omega)
      rw [caseBody.eq_2,no]
      rw [one item]
      change (caseBody read f rest >>= _) = _
      rw [more]
      rfl
  | @last ts d tail j no ne item =>
    have pos := List.length_pos_iff.mpr ne
    cases fuel with
    | zero => omega
    | succ f =>
      rw [caseBody.eq_2,no]
      rw [one item]
      cases f with
      | zero => omega
      | succ => rfl

def armItem (i : Nat) (xs : List Tree) (col : Nat) (ds : List Item) (stop : Option Nat) :=
  let cs := ds.map Item.tree
  Item.mk (build "Case" (i,stop.getD (col+1)) (xs ++ cs) [("colon",(col,col+1))]
    [("body",cs.map Tree.span),("types",xs.map Tree.span)])

inductive Branches (elem : Element) : Tokens → List Item → Nat → Tokens → Prop where
  | done (b) : Branches elem (tok "}" b::tail) [] b tail
  | arm {ts rest : Tokens} (i) :
      CaseTests (Term d) {ranges := true} true ts xs j rhs → d ≤ ts.length+1 →
      ArmBody elem rhs ds stop rest → rest.length ≤ ts.length → Branches elem rest cs b tail →
      Branches elem (tok "case" i::ts) (armItem i xs j ds stop::cs) b tail

theorem branchesRead {elem read ts cs b tail} (h : Branches elem ts cs b tail)
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    {fuel} (fit : ts.length < fuel) :
    casesOf read fuel ts = some (cs,tok "}" b,tail) := by
  induction h generalizing fuel with
  | done => cases fuel with
    | zero => omega
    | succ => rfl
  | @arm d xs j rhs ds stop cs b tail ts rest i labels depth body len _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_cons] at fit
      have more := ih (fuel := f) (by omega)
      have tests := labelsRead (termRead {} (Nat.le_trans depth (exprFuel ts)))
        labels (Nat.le_refl _)
      have items := armBodyRead body one (Nat.lt_succ_self _)
      rw [casesOf.eq_2]
      change (readLabels _ _ ts.length ts >>= _) = _
      rw [expr,tests]
      change (caseBody read (rhs.length+1) rhs >>= _) = _
      rw [items]
      change (casesOf read f rest >>= _) = _
      rw [more]
      rfl

inductive SwitchSubject : Tokens → List Tree → Prop where
  | none : SwitchSubject [] []
  | value : TestExpr ts x → ts ≠ [] → starts "in" ts.tail = false → SwitchSubject ts [x]

def statementSwitch (k a : Nat) (xs : List Tree) (cs : List Item) (b : Nat) :=
  let body := build "Block" (a,b+1) (cs.map Item.tree)
  Item.mk (build "Switch" (k,b+1) (xs ++ [body])
    ([("body",body.span)] ++ xs.map (fun x => ("expr",x.span))))

theorem statementSwitchRead {elem read hd xs ts cs b tail}
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    (k a : Nat) (header : beforeBody (hd ++ tok "{" a::ts) = hd)
    (subject : SwitchSubject hd xs) (cases : Branches elem ts cs b tail) (block) :
    ThorFrontParse.control block read (tok "switch" k) (hd ++ tok "{" a::ts) =
      some (statementSwitch k a xs cs b,tail) := by
  have arms := branchesRead cases one (Nat.lt_succ_self _)
  have brace : expect "{" (tok "{" a::ts) = some (tok "{" a,ts) := rfl
  have name : txt (tok "switch" k) = "switch" := rfl
  cases subject with
  | none =>
    simp only [List.nil_append] at header
    have init : initPart [] = some (none,[]) := rfl
    simp [ThorFrontParse.control,name,header,init,brace,arms,statementSwitch]
    rfl
  | value test ne ordinary =>
    have cond := testRead test
    simp [ThorFrontParse.control,name,header,cond.1,cond.2,ne,ordinary,brace,arms,statementSwitch]
    rfl

-- Loop headers are delimited by semicolons. Unlike an ordinary statement
-- the final expression in a clause has no trailing block delimiter.
def assignClause (x op : Token) (vs us : List Tree) (last : Tree) :=
  Item.mk (build "Assignment" (x.pos,last.span.2) (vs ++ us)
    [] [("lhs",vs.map Tree.span),("rhs",us.map Tree.span)] (txt op))

inductive HeaderStmt : Tokens → Item → Prop where
  | bind : LocalBinding {} ts d [] → HeaderStmt ts d
  | change (op) :
      ["=","+=","-=","*=","/=","%=","&=","|=","~=","%%=","&~=","<<=",">>=","||=","&&=","**="].contains
        (txt op) = true → NonDecl x y → Values (x::y::ts) vs (op::right) →
      Values right us [] → right ≠ [] → us.getLast? = some last →
      HeaderStmt (x::y::ts) (assignClause x op vs us last)

theorem headerStmtRead {ts it} (h : HeaderStmt ts it) :
    simple false ts = some (it,[]) ∧ ts ≠ [] := by
  cases h with
  | bind h => exact ⟨simpleBinding false (noLiteral _) h,by cases h; simp⟩
  | change op assign h l r ne last =>
    exact ⟨simpleAssignment _ false op assign h l r ne last,by simp⟩

def ClauseEnd (ts : Tokens) := ts.takeWhile (fun t => txt t != ";") = ts

theorem clauseSplit {ts : Tokens} (endAt : ClauseEnd ts) (i tail) :
    (ts ++ tok ";" i::tail).takeWhile (fun t => txt t != ";") = ts := by
  unfold ClauseEnd at endAt
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.takeWhile_cons] at endAt
    split at endAt
    · next ok =>
        rw [List.cons_append,List.takeWhile_cons,ite_eq_left ok,ih (List.cons.inj endAt).2]
    · contradiction

inductive Prologue : Tokens → Option Item → Tokens → Prop where
  | empty (i) : Prologue (tok ";" i::tail) none tail
  | stmt (i) : HeaderStmt ts a → ClauseEnd ts →
      Prologue (ts ++ tok ";" i::tail) (some a) tail

theorem prologueRead {ts a tail} (h : Prologue ts a tail) : initPart ts = some (a,tail) := by
  cases h with
  | empty i => rfl
  | stmt i step sep =>
    have read := headerStmtRead step
    simp [initPart,clauseSplit sep,read.1,read.2]

inductive GuardExpr : Tokens → List Tree → Prop where
  | empty : GuardExpr [] []
  | test : TestExpr ts t → ts ≠ [] → GuardExpr ts [t]

inductive PostStmt : Tokens → List Item → Prop where
  | empty : PostStmt [] []
  | step : HeaderStmt ts a → PostStmt ts [a]

def countedLoop (i : Nat) (init : Option Item) (vs : List Tree) (post : List Item) (body : Item) :=
  let first := init.toList.map Item.tree
  let roles := [("body",body.tree.span)] ++ vs.map (fun v => ("cond",v.span)) ++
      first.map (fun y => ("init",y.span)) ++ post.map (fun y => ("post",y.tree.span))
  Item.mk (build "For" (i,body.tree.span.2) (first ++ vs ++ post.map Item.tree ++ [body.tree]) roles)

inductive ForClauses : Tokens → Option Item → List Tree → List Item → Prop where
  | endless : ForClauses [] none [] []
  | clauses (j) : Prologue ts init (test ++ tok ";" j::after) →
      iteration (test ++ tok ";" j::after) = none → GuardExpr test vs → PostStmt after post →
      ForClauses ts init vs post

theorem countedRead {ts init vs post} (h : ForClauses ts init vs post) (k body) :
    loopTree (tok "for" k) ts body = some (countedLoop k init vs post body) := by
  cases h with
  | endless => rfl
  | @clauses ts init test after vs post j start notRange cond step =>
    have splitAt : ClauseEnd test := by
      cases cond with
      | empty => rfl
      | test e _ => exact e.simple
    simp only [loopTree,prologueRead start,bind,Option.bind_some,notRange,clauseSplit splitAt j after]
    cases cond with
    | empty =>
      cases step with
      | empty => rfl
      | step move =>
        have read := headerStmtRead move
        simp [read.1,read.2,countedLoop]
        rfl
    | test e ne =>
      have read := (testRead e).2
      cases step with
      | empty =>
        simp [read,ne,countedLoop]
        rfl
      | step move =>
        have last := headerStmtRead move
        simp [read,ne,last.1,last.2,countedLoop]
        rfl

def typeChoice (k a : Nat) (binder value : Tree) (cs : List Item) (b : Nat) :=
  let body := build "Block" (a,b+1) (cs.map Item.tree)
  let assign := build "Assignment" (binder.span.1,value.span.2) [binder,value] []
    [("lhs",[binder.span]),("rhs",[value.span])] "in"
  Item.mk (build "TypeSwitch" (k,b+1) [assign,body]
    [("body",body.span),("expr",value.span)] [("names",[binder.span])])

theorem typeChoiceRead {elem read hd binder v ts cs b tail}
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    (k a : Nat) (header : beforeBody (hd ++ tok "{" a::ts) = hd)
    (subject : TestExpr hd (binary "in" binder v)) (member : starts "in" hd.tail = true)
    (cases : Branches elem ts cs b tail) (block) :
    ThorFrontParse.control block read (tok "switch" k) (hd ++ tok "{" a::ts) =
      some (typeChoice k a binder v cs b,tail) := by
  have arms := branchesRead cases one (Nat.lt_succ_self _)
  have brace : expect "{" (tok "{" a::ts) = some (tok "{" a,ts) := rfl
  have name : txt (tok "switch" k) = "switch" := rfl
  have ne : hd ≠ [] := by intro emp; subst hd; contradiction
  have cond := testRead subject
  simp [ThorFrontParse.control,name,header,cond.1,cond.2,ne,member,brace,arms]
  rfl

def compileChoice (k a : Nat) (xs : List Tree) (cs : List Item) (b : Nat) :=
  let details := cs.flatMap fun item =>
    let .node row _ _ _ := item.tree
    located "case" row.span :: ((row.wire.groups.lookup "types").getD []).map (located "match") ++
      ((row.wire.groups.lookup "body").getD []).map (located "statement")
  Item.mk (annotated (tagged (statementSwitch k a xs cs b).tree
    "CompileSwitch" (xs.head?.map Tree.span)) details)

theorem compileChoiceRead {elem read hd xs ts cs b tail}
    (one : ∀ ⦃ts d rest⦄, elem ts d rest → read ts = some (d,rest))
    (k a : Nat) (header : beforeBody (hd ++ tok "{" a::ts) = hd)
    (subject : SwitchSubject hd xs) (cases : Branches elem ts cs b tail) (block) :
    ThorFrontParse.control block read (tok "#" k) (hd ++ tok "{" a::ts) =
      some (compileChoice k a xs cs b,tail) := by
  have arms := branchesRead cases one (Nat.lt_succ_self _)
  have brace : expect "{" (tok "{" a::ts) = some (tok "{" a,ts) := rfl
  have name : txt (tok "#" k) = "#" := rfl
  cases subject with
  | none =>
    simp only [List.nil_append] at header
    have init : initPart [] = some (none,[]) := rfl
    simp [ThorFrontParse.control,name,header,init,brace,arms,compileChoice,statementSwitch]
    rfl
  | value test ne _ =>
    have cond := testRead test
    simp [ThorFrontParse.control,name,header,cond.1,cond.2,ne,brace,arms,compileChoice,statementSwitch]
    rfl

def ifWord (compileTime : Bool) (i : Nat) := if compileTime then tok "when" i else tok "if" i

inductive Labels : Tokens → List String → Tokens → Prop where
  | endFile : Labels [] [] []
  | stop : txt t ≠ "#" → Labels (t::ts) [] (t::ts)
  | tag : txt t = "#" →
      ["bounds_check","no_bounds_check","optional_ok","optional_allocator_error"].contains (txt ident) = true →
      Labels ts labels tail → Labels (t::ident::ts) (txt ident::labels) tail

theorem labelsExact {ts labels tail} :
    procedureTags.collect ts = some (labels,tail) ↔ Labels ts labels tail := by
  constructor
  · intro h
    generalize len : ts.length = n
    induction n using Nat.strongRecOn generalizing ts labels tail with
    | ind n ih =>
      cases ts with
      | nil =>
        simp [procedureTags.collect] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .endFile
      | cons t xs =>
        rw [procedureTags.collect.eq_def] at h
        by_cases eq : txt t = "#"
        · cases xs with
          | nil => simp [eq] at h
          | cons tag ts =>
            simp only [eq,beq_self_eq_true,ite_true,bind,Option.bind_eq_some_iff] at h
            obtain ⟨_,valid,⟨ls,more⟩,read,finish⟩ := h
            simp only [pure,Option.some.injEq,Prod.mk.injEq] at finish
            obtain ⟨rfl,rfl⟩ := finish
            exact .tag eq (by simp [guard,failure] at valid ⊢; grind)
              (ih ts.length (by simp at len; omega) read rfl)
        · simp [eq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .stop eq
  · intro h
    induction h with
    | endFile => rfl
    | stop no => rw [procedureTags.collect.eq_def]; simp [no]
    | tag sharp known _ ih => rw [procedureTags.collect.eq_def]; simp only [sharp,beq_self_eq_true,known,guard,ite_true,ih,bind,pure,Option.bind_some]

def resultModes (sig : Tree) (labels : List String) :=
  let .node row cs fs info := sig
  let mode := if labels.contains "bounds_check" then 1
    else if labels.contains "no_bounds_check" then -1 else row.mode
  let flags := if labels.contains "optional_allocator_error" then
      [("optional_ok","true"),("optional_allocator_error","true")]
    else if labels.contains "optional_ok" then [("optional_ok","true")] else []
  Tree.node {row with mode} cs fs {info with attributes := info.attributes ++ flags}

inductive Tagged (sig : Tree) : Tokens → Tree → Tokens → Prop where
  | absent : starts "#" ts = false → Tagged sig ts sig ts
  | present : starts "#" ts = true → Labels ts ls tail →
      (ls.contains "bounds_check" && ls.contains "no_bounds_check") = false →
      Tagged sig ts (resultModes sig ls) tail

theorem tagsExact {sig ts v tail} :
    procedureTags sig ts = some (v,tail) ↔ Tagged sig ts v tail := by
  have flags : ∀ ls : List String,
      (if ls.contains "optional_allocator_error" then ["optional_ok","optional_allocator_error"]
       else if ls.contains "optional_ok" then ["optional_ok"] else []).map
       (fun label => (label,"true")) =
      (if ls.contains "optional_allocator_error" then [("optional_ok","true"),("optional_allocator_error","true")]
       else if ls.contains "optional_ok" then [("optional_ok","true")] else []) := by
    intro ls
    split <;> try split
    all_goals rfl
  cases sig with
  | node r cs fs info =>
    constructor
    · intro h
      cases yes : starts "#" ts with
      | false =>
        simp [procedureTags,yes] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .absent yes
      | true =>
        simp only [procedureTags,yes,ite_true,bind,Option.bind_eq_some_iff] at h
        obtain ⟨⟨ls,more⟩,tags,_,check,h⟩ := h
        cases good : (ls.contains "bounds_check" && ls.contains "no_bounds_check") with
        | false =>
          simp only [pure,Option.some.injEq,
            Prod.mk.injEq,flags] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .present yes (labelsExact.mp tags) good
        | true => simp only [good,Bool.not_true,guard,Bool.false_eq_true,ite_false,failure] at check
                  contradiction
    · intro h
      cases h with
      | absent no => simp [procedureTags,no]
      | present yes tags good =>
        simp only [procedureTags,yes,ite_true,bind,labelsExact.mpr tags,Option.bind_some,guard,
          good,Bool.not_false,pure,flags,resultModes]

-- A '#' at the start of a predicate belongs to the expression.
-- Only tokens left by the final expression can be procedure tags.
inductive Conditions : Tokens → List Tree → Tokens → Prop where
  | absent : starts "where" ts = false → Conditions ts [] ts
  | present {prefixTokens : Tokens} (i) :
      beforeTop ["{"] 0 (prefixTokens ++ tail) = prefixTokens ++ extra →
      prefixTokens ≠ [] → Values (prefixTokens ++ extra) tests extra →
      (extra.isEmpty || starts "#" extra) = true →
      Conditions (tok "where" i::(prefixTokens ++ tail)) tests tail

def readConditions (ts : Tokens) : Option (List Tree × Tokens) := do
  if let some (_,tail) := expect "where" ts then
    let input := beforeTop ["{"] 0 tail
    let (xs,suffix) ← exprList input.length input
    guard (suffix.isEmpty || starts "#" suffix)
    pure (xs,tail.drop (input.length-suffix.length))
  else some ([],ts)

theorem conditionsRead {ts tests tail} (h : Conditions ts tests tail) :
    readConditions ts = some (tests,tail) := by
  cases h with
  | absent no => simp [readConditions,notExpected no]
  | @present _ extra tests body i slice nonempty exprs endAt =>
    have terms : exprList (body++extra).length (body++extra) = some (tests,extra) :=
      readValues exprs _ (by simp [nonempty])
    have start : expect "where" (tok "where" i::(body++tail)) = some (tok "where" i,body++tail) := rfl
    simp only [readConditions,start,slice,terms,bind,Option.bind_some,endAt,guard,ite_true,pure]
    simp

inductive Calling (kw : Token) : Tokens → Tree → Tokens → Prop where
  | standard {xs : Tokens} (l) :
      Signature kw d (tok "(" l::xs) sig rest → d ≤ xs.length+1 →
      Calling kw (tok "(" l::xs) sig rest
  | quoted {xs : Tokens} {abi : Token} (l) :
      Convention abi → abi.text ≠ word "{" →
      Signature kw d (tok "(" l::xs) sig rest → d ≤ xs.length+2 →
      Calling kw (abi::tok "(" l::xs) (conventionTree abi sig) rest

theorem callingRead {kw ts sig rest} (h : Calling kw ts sig rest)
    {val} (rv : DefaultReader val) :
    signatureWith (typeTree ts.length) val kw ts = some (Item.mk sig,rest) := by
  cases h with
  | standard l sig fit => exact signatureTotal sig rv fit
  | quoted l conv _ sig fit => exact conventionRead conv (signatureTotal sig rv fit)

def procedureTree (k : Nat) (sig : Tree) (terms : List Tree) (body : Item) :=
  build "Procedure" (k,body.tree.span.2) (sig::body.tree::terms)
    [("body",body.tree.span),("type",sig.span)] [("where",terms.map Tree.span)]

def procedureEnd (body : BlockReader) (kw : Token) (sig : Tree) (terms : List Tree)
    (rest : Tokens) : Option (Item × Tokens) := do
  if let some (r,tail) := expect "---" rest then
    guard terms.isEmpty
    return (⟨build "Procedure" (kw.pos,finish r) [sig] [("type",sig.span)] [("where",[])]⟩,tail)
  unless starts "{" rest || !terms.isEmpty do return (⟨sig⟩,rest)
  let (v,tail) ← body (txt kw == "fn" && hasResult sig) rest
  return (⟨procedureTree kw.pos sig terms v⟩,tail)

theorem procedurePrefix {flag k ts sig rest tests more decorated after}
    (head : Calling (callable flag k) ts sig rest) (reqs : Conditions rest tests more)
    (tags : Tagged sig more decorated after) {body sub} (val : DefaultReader sub) :
    readValue body sub (callable flag k::ts) =
      procedureEnd body (callable flag k) decorated tests after := by
  have fields := callingRead head val
  have noGroup : starts "{" ts = false := by
    cases head with
    | standard => rfl
    | quoted _ _ no _ _ => exact beq_eq_false_iff_ne.mpr no
  cases flag <;> simp only [readValue,noGroup,callable] <;>
    change (signatureWith (typeTree ts.length) sub _ ts >>= _) = _ <;> erw [fields]
  all_goals
    cases reqs with
    | absent no =>
      simp only [bind,Option.bind_some,notExpected no,tagsExact.mpr tags]
      rfl
    | @present _ extra tests body i slice nonempty exprs endAt =>
      have terms : exprList (body++extra).length (body++extra) = some (tests,extra) :=
        readValues exprs _ (by simp [nonempty])
      have start : expect "where" (tok "where" i::(body++more)) = some (tok "where" i,body++more) := rfl
      rw [List.length_append] at terms
      simp only [bind,Option.bind_some,start,slice,terms,endAt,guard,ite_true,pure,List.length_append,
        Nat.add_sub_cancel,List.drop_left,tagsExact.mpr tags]
      rfl

inductive Procedure (inner : Bool → Element) : LiteralSyntax where
  | define {body : Tokens} (flag k a b) :
      Calling (callable flag k) ts head middle → Conditions middle tests more →
      Tagged head more sig (tok "{" a::body) →
      Members (inner (flag && hasResult sig)) body ds b tail →
      Procedure inner (callable flag k::ts)
        (procedureTree k sig tests (blockItem a b ds)) tail
  | prototype (flag k j) :
      Calling (callable flag k) ts head middle → starts "where" middle = false →
      Tagged head middle sig (tok "---" j::tail) →
      Procedure inner (callable flag k::ts)
        (build "Procedure" (k,j+3) [sig] [("type",sig.span)] [("where",[])]) tail
  | bare (flag k) :
      Calling (callable flag k) ts head middle → starts "where" middle = false →
      Tagged head middle sig tail → starts "---" tail = false → starts "{" tail = false →
      Procedure inner (callable flag k::ts) sig tail

theorem procedureValueRead {inner : Bool → Element} {n}
    (child : ∀ ⦃f ts x rest⦄, inner f ts x rest → statement n f ts = some (x,rest))
    {ts x tail} (h : Procedure inner ts x tail) :
    valueWith (fun f => blockWith (statement n f)) ts.length ts = some (Item.mk x,tail) := by
  let br := fun f => blockWith (statement n f)
  have defaults : ∀ ⦃kw ts head middle⦄, Calling kw ts head middle →
      DefaultReader (valueWith br ts.length) := by
    intro kw ts head middle c
    cases c <;> exact defaultRead _ _
  cases h with
  | define flag k a b head conditions tags members =>
    rw [List.length_cons,valueWith.eq_2,procedurePrefix head conditions tags (defaults head)]
    have rows := memberBlock members (fun {_ _ _} h => child h) a
    cases flag <;> change (blockWith (statement n _) _ >>= _) = _ <;> erw [rows] <;> rfl
  | prototype flag k j head no tags =>
    rw [List.length_cons,valueWith.eq_2,procedurePrefix head (.absent no) tags (defaults head)]
    cases flag <;> rfl
  | bare flag k head no tags dash brace =>
    rw [List.length_cons,valueWith.eq_2,procedurePrefix head (.absent no) tags (defaults head)]
    simp [procedureEnd,notExpected dash,brace]

def routineTree (k : Nat) (sig : Tree) (body : Item) :=
  build "Procedure" (k,body.tree.span.2) [sig,body.tree] [("body",body.tree.span),("type",sig.span)]
    [("where",[])]

-- Only expression contexts with a statement reader admit anonymous
-- routines. The procedure's own result mode controls its body, regardless
-- of whether the enclosing statement is an implicit result.
inductive InlineRoutine (inner : Bool → Element) : LiteralSyntax where
  | composed : Procedure inner ts tree rest → InlineRoutine inner ts tree rest
  | literal {args : Tokens} (flag k l a b) :
      Signature (callable flag k) d (tok "(" l::args) sig (tok "{" a::ts) →
      d ≤ args.length+1 → Members (inner (flag && hasResult sig)) ts ds b tail →
      InlineRoutine inner (callable flag k::tok "(" l::args)
        (routineTree k sig (blockItem a b ds)) tail

-- A full type is read only if the short reader did not consume up to
-- the delimiter. The tree itself comes from Ty, not the fallback parser.
inductive ExplicitType (fuel : Nat) : LiteralSyntax where
  | full {ts : Tokens} (r) : Ty d ts v (tok ")" r::tail) → d ≤ ts.length →
      ((expressionType fuel ts).any fun p => starts ")" p.2) = false →
      ExplicitType fuel ts v (tok ")" r::tail)

def embedded (inner : Bool → Element) : Extensions := ⟨InlineRoutine inner,ExplicitType⟩

theorem explicitTypeRead (inner : Bool → Element) (br : BlockReader) :
    ClosedReader (embedded inner) (literalReader br).explicitType := by
  intro fuel ts v tail h
  cases h with
  | full r ty fit missed =>
    have ok := typeRead ty fit
    cases e : expressionType fuel ts with
    | none => simp [delimitedType,e,literalReader,ok]
    | some pair =>
      simp only [e,Option.any_some] at missed
      simp [delimitedType,e,missed,literalReader,ok]

theorem inlineRead {inner : Bool → Element} {n}
    (child : ∀ ⦃f ts x rest⦄, inner f ts x rest → statement n f ts = some (x,rest)) :
    Recognizes (embedded inner) (literalReader (fun f => blockWith (statement n f))) := by
  refine ⟨?_,explicitTypeRead inner _⟩
  intro xs x rest h
  cases h with
  | composed proc =>
    simp only [literalReader]
    rw [procedureValueRead child proc]
    rfl
  | @literal d sig ts ds tail args flag k l a b fields fit rows =>
    let br := fun f => blockWith (statement n f)
    have head := signatureTotal fields (defaultRead br args.length) fit
    have code : br (flag && hasResult sig) (tok "{" a::ts) = some (blockItem a b ds,rest) :=
      memberBlock rows (fun {_ _ _} h => child h) a
    unfold literalReader
    cases flag <;> change ((signatureWith (typeTree (args.length+1))
      (valueWith br (args.length+1)) _ _ >>= _) >>= _) = _ <;> rw [head]
    all_goals
      change ((br _ (tok "{" a::ts) >>= _) >>= _) = _
      erw [code]
      rfl

inductive Command (inner : Bool → Element) (n : Nat) (flag : Bool) : Element where
  | localBinding : LocalBinding (embedded inner) ts d rest → Command inner n flag ts d rest
  | returned (i) : ExprValues (embedded inner) ts vs rest →
      boundary ts = false → vs.getLast? = some last →
      Command inner n flag (tok "return" i::ts) (Item.mk (ret i last.span.2 vs)) rest
  | discard : NonDecl x y → ExprValues (embedded inner) (x::y::ts) [v] rest →
      boundary rest = true → (let .node r cs _ _ := v; invokeStmt r cs = true) →
      flag = false → Command inner n flag (x::y::ts)
        (Item.mk (build "ExpressionStatement" v.span [v] [("expr",v.span)])) rest
  | implied : NonDecl x y → ExprValues (embedded inner) (x::y::ts) [v] rest →
      Ending rest b tail → flag = true →
      Command inner n flag (x::y::ts) (Item.mk (ret v.span.1 v.span.2 [v])) rest
  | simple : Sentence d flag ts it rest → d ≤ n+1 → Command inner n flag ts it rest
  | nested {body : List Item} (i) : Members (inner false) ts body j rest →
      Command inner n flag (tok "{" i::ts) (blockItem i j body) rest
  | deferIt (i) : inner false ts s tail → Command inner n flag (tok "defer" i::ts)
      (Item.mk (build "Defer" (i,s.tree.span.2) [s.tree] [("stmt",s.tree.span)])) tail
  | cond (mode k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      TestExpr hd v → Members (inner false) ts ds b tail → starts "else" tail = false →
      Command inner n flag (ifWord mode k::(hd ++ tok "{" a::ts))
        (conditional (ifWord mode k) none v (blockItem a b ds) none) tail
  | both (mode k a i l) : beforeBody (hd ++ tok "{" a::ts) = hd →
      TestExpr hd v → Members (inner false) ts ds b (tok "else" i::tok "{" l::more) →
      Members (inner false) more other r tail →
      Command inner n flag (ifWord mode k::(hd ++ tok "{" a::ts))
        (conditional (ifWord mode k) none v (blockItem a b ds) (some (blockItem l r other))) tail
  | loop (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      TestExpr hd v → iteration hd = none → Members (inner false) ts ds b tail →
      Command inner n flag (tok "for" k::(hd ++ tok "{" a::ts))
        (whileLoop k v (blockItem a b ds)) tail
  | each (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      hd.takeWhile (fun t => txt t != ";") = hd → Iterates hd vs v →
      Members (inner false) ts ds b tail → Command inner n flag (tok "for" k::(hd ++ tok "{" a::ts))
        (collectionLoop k vs v (blockItem a b ds)) tail
  | select (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      SwitchSubject hd xs → Branches (inner false) ts cs b tail →
      flag = false → Command inner n flag (tok "switch" k::(hd ++ tok "{" a::ts))
        (statementSwitch k a xs cs b) tail
  | count (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      ForClauses hd init vs post → Members (inner false) ts ds b tail →
      Command inner n flag (tok "for" k::(hd ++ tok "{" a::ts))
        (countedLoop k init vs post (blockItem a b ds)) tail
  | countDo (k a) : beforeBody (hd ++ tok "do" a::ts) = hd →
      ForClauses hd init vs post → inner false ts it tail →
      Command inner n flag (tok "for" k::(hd ++ tok "do" a::ts))
        (countedLoop k init vs post (Item.mk (build "Block" it.tree.span [it.tree]))) tail
  | eachDo (k a) : beforeBody (hd ++ tok "do" a::ts) = hd →
      ClauseEnd hd → Iterates hd vs v → inner false ts it tail →
      Command inner n flag (tok "for" k::(hd ++ tok "do" a::ts))
        (collectionLoop k vs v (Item.mk (build "Block" it.tree.span [it.tree]))) tail
  | guardInit (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      Prologue hd (some init) predTokens → TestExpr predTokens v → Members (inner false) ts ds b tail →
      starts "else" tail = false →
      Command inner n flag (tok "if" k::(hd ++ tok "{" a::ts))
        (conditional (tok "if" k) (some init) v (blockItem a b ds) none) tail
  | chained (k a i) : beforeBody (hd ++ tok "{" a::ts) = hd →
      TestExpr hd v → Members (inner false) ts ds b (tok "else" i::more) →
      (starts "if" more || starts "when" more) = true → inner false more alt tail →
      Command inner n flag (tok "if" k::(hd ++ tok "{" a::ts))
        (conditional (tok "if" k) none v (blockItem a b ds) (some alt)) tail
  | typeSelect (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      TestExpr hd (binary "in" binder v) → starts "in" hd.tail = true →
      Branches (inner false) ts cs b tail → flag = false →
      Command inner n flag (tok "switch" k::(hd ++ tok "{" a::ts))
        (typeChoice k a binder v cs b) tail
  | compileSelect (k i a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      SwitchSubject hd xs → Branches (inner false) ts cs b tail →
      Command inner n flag (tok "#" k::tok "switch" i::(hd ++ tok "{" a::ts))
        (compileChoice k a xs cs b) tail
  | bounds (k i) (on : Bool) : inner false ts it tail →
      Command inner n flag (tok "#" k::tok (if on then "bounds_check" else "no_bounds_check") i::ts)
        (Item.mk (checkedMode it.tree (if on then "bounds_check" else "no_bounds_check"))) tail

def Commands : Nat → Bool → Element
  | 0 => fun _ _ _ _ => False
  | n+1 => Command (Commands n) n

theorem commandRead {n flag ts it rest} (h : Commands n flag ts it rest) :
    statement n flag ts = some (it,rest) := by
  induction n generalizing flag ts it rest with
  | zero => contradiction
  | succ n ih =>
    have child : ∀ ⦃ts it rest⦄, Commands n false ts it rest → statement n false ts = some (it,rest) :=
      fun {_ _ _} h => ih h
    have noDo : ∀ a ts, expect "do" (tok "{" a::ts) = none := by intro; intro; rfl
    have ifName : ∀ mode i, txt (ifWord mode i) ≠ "switch" ∧ txt (ifWord mode i) ≠ "#" ∧
        txt (ifWord mode i) ≠ "for" := by intro mode i; cases mode <;> exact ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩
    have literals := inlineRead (inner := Commands n) (n := n) (fun {_ _ _ _} h => ih h)
    rw [Commands] at h
    cases h with
    | localBinding decl => exact bindRead n flag literals decl
    | returned i a bd last => exact returnRead i n _ literals a bd last
    | @discard x y ts v rest test a bd call mode =>
      subst flag
      cases v
      exact invocationStmt n false literals test a (.inr ⟨rfl,bd⟩) (.inr call)
    | implied test a endMark mode =>
      subst flag
      exact expressionStmt n true literals test a (.inl ⟨_,_,endMark⟩) (.inl rfl)
    | simple h fit => exact sentenceRead h fit
    | nested i group => cases flag <;> exact memberBlock group child i
    | @deferIt ts s tail i sub =>
      cases flag <;> rw [statement.eq_2] <;> change (statement n false ts >>= _) = _ <;>
        rw [child sub] <;> rfl
    | @cond hd ts v ds b tail mode k a header test yes no =>
      have cond := testRead test
      have body := memberBlock yes child a
      have choose : statement (n+1) flag (ifWord mode k::(hd ++ tok "{" a::ts)) =
          ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
            (ifWord mode k) (hd ++ tok "{" a::ts) := by cases mode <;> cases flag <;> rfl
      obtain ⟨x,y,z⟩ := ifName mode k
      rw [choose]
      simp [ThorFrontParse.control,x,y,z,header,noDo,body,cond.1,cond.2,notExpected no,guard]
    | @both hd ts v ds b more other r tail mode k a i l header test yes no =>
      have cond := testRead test
      have body := memberBlock yes child a
      have alt := memberBlock no child l
      have choose : statement (n+1) flag (ifWord mode k::(hd ++ tok "{" a::ts)) =
          ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
            (ifWord mode k) (hd ++ tok "{" a::ts) := by cases mode <;> cases flag <;> rfl
      obtain ⟨x,y,z⟩ := ifName mode k
      have el : expect "else" (tok "else" i::tok "{" l::more) = some (tok "else" i,tok "{" l::more) := rfl
      have condIf : starts "if" (tok "{" l::more) = false := rfl
      have condWhen : starts "when" (tok "{" l::more) = false := rfl
      rw [choose]
      simp [ThorFrontParse.control,x,y,z,header,noDo,body,cond.1,cond.2,guard,el,condIf,condWhen,alt]
    | @loop hd ts v ds b tail k a header test notRange yes =>
      have body := memberBlock yes child a
      have kw : txt (tok "for" k) = "for" := rfl
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "for" k) (hd ++ tok "{" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,noDo,body,loopRead test notRange]
    | @each hd ts vs v ds b tail k a header simple iter yes =>
      have body := memberBlock yes child a
      have kw : txt (tok "for" k) = "for" := rfl
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "for" k) (hd ++ tok "{" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,noDo,body,collectionRead iter simple]
    | select k a header subject arms ordinary =>
      subst flag
      exact statementSwitchRead child k a header subject arms
        (fun f => blockWith (statement n f))
    | @count hd ts init vs post ds b tail k a header clauses yes =>
      have body := memberBlock yes child a
      have kw : txt (tok "for" k) = "for" := rfl
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "for" k) (hd ++ tok "{" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,noDo,body,countedRead clauses]
    | @countDo hd ts init vs post it tail k a header clauses yes =>
      have kw : txt (tok "for" k) = "for" := rfl
      have marker : expect "do" (tok "do" a::ts) = some (tok "do" a,ts) := rfl
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "for" k) (hd ++ tok "do" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,marker,child yes,countedRead clauses]
    | @eachDo hd ts vs v it tail k a header simple iter yes =>
      have kw : txt (tok "for" k) = "for" := rfl
      have marker : expect "do" (tok "do" a::ts) = some (tok "do" a,ts) := rfl
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "for" k) (hd ++ tok "do" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,marker,child yes,collectionRead iter simple]
    | @guardInit hd ts init cond v ds b tail k a header prologue test yes no =>
      have kw : txt (tok "if" k) = "if" := rfl
      have body := memberBlock yes child a
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "if" k) (hd ++ tok "{" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,noDo,body,prologueRead prologue,
          (testRead test).2,notExpected no,guard]
    | @chained hd ts v ds b more alt tail k a i header test yes choose no =>
      have kw : txt (tok "if" k) = "if" := rfl
      have body := memberBlock yes child a
      have el : expect "else" (tok "else" i::more) = some (tok "else" i,more) := rfl
      have cond := testRead test
      cases flag <;>
        change ThorFrontParse.control (fun f => blockWith (statement n f)) (statement n false)
          (tok "if" k) (hd ++ tok "{" a::ts) = _ <;>
        simp [ThorFrontParse.control,kw,header,noDo,body,cond.1,cond.2,guard,el,child no] <;>
        intro hi hw <;> simp [hi,hw] at choose
    | typeSelect k a header subject member arms ordinary =>
      subst flag
      exact typeChoiceRead child k a header subject member arms (fun f => blockWith (statement n f))
    | compileSelect k i a header subject arms =>
      cases flag <;> exact compileChoiceRead child k a header subject arms
        (fun f => blockWith (statement n f))
    | @bounds ts it tail k i on sub =>
      cases flag <;> cases on <;> rw [statement.eq_2] <;>
        change (statement n false ts >>= _) = _ <;> rw [child sub] <;> rfl

inductive CodeBlock (n : Nat) (flag : Bool) (ts : Tokens) (ds : List Item) (b : Nat)
    (tail : Tokens) : Prop where
  | flat : Rows d flag ts ds b tail → d ≤ n → CodeBlock n flag ts ds b tail
  | nested : Members (Commands n flag) ts ds b tail → CodeBlock n flag ts ds b tail

theorem codeBlockRead {n flag ts ds b tail} (h : CodeBlock n flag ts ds b tail) (a) :
    block n flag (tok "{" a::ts) = some (blockItem a b ds,tail) := by
  cases h with
  | flat rows enough => exact compoundRead rows a enough
  | nested rows => exact memberBlock rows (fun {_ _ _} c => commandRead c) a

inductive Routine : Tokens → Tree → Prop where
  | define {fields body : Tokens} (flag k l a b) :
      (∀ tail, Signature (callable flag k) d (tok "(" l::(fields ++ tok "{" a::(body ++ tail)))
        sig (tok "{" a::(body ++ tail))) → d ≤ fields.length+1 →
      (∀ tail depth, body.length ≤ depth →
        CodeBlock (depth+1) (flag && hasResult sig) (body ++ tail) items b tail) →
      Routine (callable flag k::tok "(" l::(fields ++ tok "{" a::body))
        (routineTree k sig (blockItem a b items))

theorem routineRead {xs v} (h : Routine xs v) {n depth} (tail : Tokens)
    (enough : xs.length ≤ n) (fit : xs.length ≤ depth) :
    valueWith (block (depth+1)) n (xs ++ tail) = some (Item.mk v,tail) := by
  cases h with
  | @define d sig items fs body flag k l a b head bounded rows =>
    simp only [List.length_cons,List.length_append] at enough fit
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        let args := tok "(" l::(fs ++ tok "{" a::(body ++ tail))
        have len : d ≤ args.length := by
          simp only [args,List.length_cons,List.length_append]
          omega
        have sigRead := signatureTotal (head tail) (defaultRead (block (depth+1)) n) len
        have code := codeBlockRead (rows tail depth (by omega)) a
        simp only [List.cons_append,List.append_assoc,valueWith.eq_2]
        cases flag <;>
          change (signatureWith _ _ _ args >>= _) = _ <;>
          rw [sigRead]
        all_goals
          change (block (depth+1) _ (tok "{" a::(body ++ tail)) >>= _) = _
          erw [code]
          rfl

inductive Initializer : Tokens → Tree → Prop where
  | definition {xs : Tokens} : txt x ≠ "#" → txt x ≠ "proc" → txt x ≠ "[" →
      ["struct","union","matrix","bit_field","distinct","map","enum","bit_set","[","^"].contains (txt x) = true →
      (∀ i tail, Ty d (x::(xs ++ tok ";" i::tail)) v (tok ";" i::tail)) → d ≤ xs.length+1 →
      Initializer (x::xs) v
  | typeAlias {xs : Tokens} (i j) :
      (∀ k tail, Ty d (xs ++ tok ";" k::tail) v (tok ";" k::tail)) → d ≤ xs.length+1 →
      Initializer (tok "#" i::tok "type" j::xs) (build "HelperType" (i,v.span.2) [v] [("expr",v.span)])
  | scalar : Simple t → Scalar t v → Initializer [t] v
  | routine : Routine xs v → Initializer xs v
  | expression {ts : Tokens} : (∀ i tail, ValueTerm (ts ++ tok ";" i::tail) v (tok ";" i::tail)) →
      ts ≠ [] → Initializer ts v
  | signature (k l r) : Initializer [tok "proc" k,tok "(" l,tok ")" r] (nullary k r)
  | prototype (k l r endPos) : Initializer [tok "proc" k,tok "(" l,tok ")" r,tok "---" endPos]
      (build "Procedure" (k,endPos+3) [nullary k r] [("type",(nullary k r).span)] [("where",[])])
  | procedure (k l r a b) : Initializer [tok "proc" k,tok "(" l,tok ")" r,tok "{" a,tok "}" b]
      (ThorFrontGrammar.procedure k r a b [])
  | typed (k l p ps r arrow a) : TypeName t → Returns flag xs b out →
      Initializer (callable flag k::tok "(" l::(formals p ps ++ tok ")" r::tok "->" arrow::t::tok "{" a::xs))
        (typedProcedure k r p ps t a b out)
  | mark (i d) : ["force_inline","force_no_inline","bounds_check","no_bounds_check"].contains (txt d) = true →
      Initializer xs v → Initializer (tok "#" i::d::xs) (checkedMode v (txt d))

theorem initializerTotal {xs v} (h : Initializer xs v) (s : Nat) (tail : Tokens) {n : Nat}
    (enough : xs.length ≤ n) (depth : Nat) (fit : xs.length ≤ depth) :
    valueWith (block (depth+1)) n (xs ++ tok ";" s::tail) = some (Item.mk v,tok ";" s::tail) := by
  induction h generalizing n with
  | @definition x d v xs sharp pr sq kw ty len =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have rd := typeRead (ty s tail) (n := (x::(xs ++ tok ";" s::tail)).length)
        (by simp; omega)
      simp only [List.cons_append,valueWith.eq_2,readValue,beq_eq_false_iff_ne.mpr sharp,
        beq_eq_false_iff_ne.mpr pr,beq_eq_false_iff_ne.mpr sq,kw,Bool.false_and,
        Bool.true_or,Bool.false_eq_true,ite_false,ite_true,rd]
      have endMark : starts "{" (tok ";" s::tail) = false := rfl
      simp [endMark]
  | @typeAlias d v xs i j ty len =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have rd := typeRead (ty s tail) (n := (xs ++ tok ";" s::tail).length+1)
        (by simp; omega)
      simp only [List.cons_append,valueWith.eq_2]
      change (typeTree ((xs ++ tok ";" s::tail).length+1) (xs ++ tok ";" s::tail) >>= _) = _
      rw [rd]
      rfl
  | @scalar x v simple scalar =>
    cases n with
    | zero => simp at enough
    | succ n =>
      obtain ⟨f,pr,_,_⟩ := simple.live
      obtain ⟨ha,hp,hl⟩ := simple.head
      have read : valueExpr (valueWith (block (depth+1)) n) (x::tok ";" s::tail) =
          some (v,tok ";" s::tail) := stopExpr simple scalar (.semi s) tail _
      simp only [List.singleton_append,valueWith.eq_2,readValue,beq_eq_false_iff_ne.mpr ha,
        beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hl,simple.ty, Bool.false_and,
        starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,beq_eq_false_iff_ne.mpr pr,
        Bool.or_self,Bool.false_eq_true,ite_false,read]
      rfl
  | routine r => exact routineRead r _ enough fit
  | expression term ne =>
    cases n with
    | zero => simp_all
    | succ n => exact defaultRead _ n (term s tail)
  | signature k l r =>
    cases n with
    | zero => simp at enough
    | succ n => rfl
  | prototype k l r endPos =>
    cases n with
    | zero => simp at enough
    | succ n => rfl
  | procedure k l r a b =>
    cases n with
    | zero => simp at enough
    | succ n => rfl
  | typed k l p ps r arrow a typ body =>
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.cons_append,List.append_assoc]
      exact procedureRead typ body n depth k l p ps r arrow a _
  | @mark xs v i d hm inner ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.cons_append,valueWith.eq_2,readValue]
      have sharp : (txt (tok "#" i) == "#") = true := rfl
      simp only [sharp,hm,ite_true]
      have next := ih (n := n) (by simp at enough; omega) (by simp at fit; omega)
      change (valueWith (block (depth+1)) n (xs ++ tok ";" s::tail) >>= fun (it,after) =>
        some (Item.mk (checkedMode it.tree (txt d)),after)) = _
      rw [next]
      rfl

theorem initializerRead {rhs v} (h : Initializer rhs v) (s : Nat) (tail : Tokens) :
    let ts := rhs ++ tok ";" s::tail
    value ts.length ts = some (Item.mk v,tok ";" s::tail) :=
  initializerTotal h s tail (by simp) _ (by simp)

def library (k : Nat) (name path : Token) : Item :=
  ⟨build "ForeignImport" (k,finish path) [nameTree name,build "Literal" (extent path) (op := "string")]
    [] [("attributes",[]),("paths",[extent path])]⟩

theorem libraryRead (k i : Nat) (name path : Token) (n tail)
    (valid : isName name = true) (q : PathToken path) :
    topLevel (n+1) (tok "foreign" k::tok "import" i::name::path::tail) =
      some (library k name path,tail) := by
  have no : starts "{" (path::tail) = false := by
    have neq : path.text ≠ word "{" := by
      intro eq
      have first := q.quote
      rw [eq] at first
      contradiction
    exact beq_eq_false_iff_ne.mpr neq
  rw [topLevel.eq_1]
  simp only [show expect "import" (tok "import" i::name::path::tail) =
    some (tok "import" i,name::path::tail) from rfl,valid,Bool.true_or,ite_true,no,
    Bool.false_eq_true,ite_false,q.quote]
  rfl

def foreignTree (k : Nat) (name : Token) (a b : Nat) (d : Item) : Item :=
  ⟨build "ForeignBlock" (k,b+1) [nameTree name,build "Block" (a,b+1) [d.tree]] [] [("attributes",[])]⟩

theorem foreignRead (n k : Nat) (name : Token) (a b s : Nat) (x : Token) (xs d tail)
    (valid : isName name = true) (no : name.text ≠ word "import") (start : x.text ≠ word "}")
    (read : topLevel n (x::(xs ++ tok ";" s::tok "}" b::tail)) =
      some (d,tok ";" s::tok "}" b::tail)) :
    topLevel (n+1) (tok "foreign" k::name::tok "{" a::x::(xs ++ tok ";" s::tok "}" b::tail)) =
      some (foreignTree k name a b d,tail) := by
  let rest := xs ++ tok ";" s::tok "}" b::tail
  have body : blockWith (topLevel n) (tok "{" a::x::rest) =
      some (Item.mk (build "Block" (a,b+1) [d.tree]),tail) := by
    change (do
      let (items,r,after) ← statements (topLevel n) ((x::rest).length+1) (x::rest)
      return (Item.mk (build "Block" (a,finish r) (items.map Item.tree)),after)) = _
    rw [statements.eq_2,show expect "}" (x::rest) = none by simp [expect,start]]
    simp only [rest,read]
    rfl
  rw [topLevel.eq_1]
  have lib : expect "import" (name::tok "{" a::x::rest) = none := by simp [expect,no]
  unfold rest at lib body
  simp only [lib,
    valid,Bool.true_or,body]
  rfl

def boolWord (flag : Bool) (i : Nat) := tok (if flag then "true" else "false") i

def branch (k : Nat) (flag : Bool) (i : Nat) (d : Item) :=
  conditional (tok "when" k) none (nameTree (boolWord flag i))
    ⟨build "Block" d.tree.span [d.tree]⟩ none

theorem whenRead (n k : Nat) (flag : Bool) (i j s : Nat) (xs d tail)
    (read : topLevel n xs = some (d,tok ";" s::tail)) :
    topLevel (n+1) (tok "when" k::boolWord flag i::tok "do" j::xs) =
      some (branch k flag i d,tok ";" s::tail) := by
  change ThorFrontParse.control (fun _ => blockWith (topLevel n)) (topLevel n)
    (tok "when" k) (boolWord flag i::tok "do" j::xs) = _
  have hdr : beforeBody (boolWord flag i::tok "do" j::xs) = [boolWord flag i] := by cases flag <;> rfl
  unfold ThorFrontParse.control
  simp only [hdr,show List.drop [boolWord flag i].length (boolWord flag i::tok "do" j::xs) =
    tok "do" j::xs from rfl,show expect "do" (tok "do" j::xs) = some (tok "do" j,xs) from rfl,read]
  cases flag <;> rfl

def canMark (d : Item) :=
  let .node row _ _ _ := d.tree
  ["Declaration","Import","ForeignBlock","ForeignImport"].contains row.kind

def attach (k : Nat) (name : Token) (d : Item) : Item :=
  let .node row cs fs info := d.tree
  let attr := build "Attribute" (k,finish name) [nameTree name] [] [("elems",[extent name])]
  let groups := ("attributes",[attr.span])::row.wire.groups.filter (·.1 != "attributes")
  ⟨.node {row with span := (k,row.span.2), wire := {row.wire with groups}} (attr::cs) fs info⟩

theorem attributeRead (n k : Nat) (name x : Token) (xs d tail)
    (valid : isName name = true) (bare : name.text ≠ word "(")
    (initial : x.text ≠ word ";" ∧ x.text ≠ word "@") (ok : canMark d = true)
    (read : topLevel n (x::xs) = some (d,tail)) :
    topLevel (n+1) (tok "@" k::name::x::xs) = some (attach k name d,tail) := by
  have attrs : attributes ((tok "@" k::name::x::xs).length+1) (tok "@" k::name::x::xs) =
      some ([build "Attribute" (k,finish name) [nameTree name] [] [("elems",[extent name])]],x::xs) := by
    rw [attributes.eq_2]
    simp only [show expect "@" (tok "@" k::name::x::xs) = some (tok "@" k,name::x::xs) from rfl,
      show expect "(" (name::x::xs) = none by simp [expect,bare],valid]
    have more : attributes (tok "@" k::name::x::xs).length (x::xs) = some ([],x::xs) := by
      rw [List.length_cons,attributes.eq_2,show expect "@" (x::xs) = none by simp [expect,initial.2]]
      rfl
    have sem : starts ";" (x::xs) = false := by simp [starts,initial.1]
    change (attributes (tok "@" k::name::x::xs).length (if starts ";" (x::xs) then xs else x::xs)
      >>= fun (ys,rest) => some (build "Attribute" (k,finish name) [nameTree name] []
        [("elems",[extent name])]::ys,rest)) = _
    simp only [sem,Bool.false_eq_true,ite_false,more]
    rfl
  change attributed (topLevel n) (tok "@" k::name::x::xs) = _
  unfold attributed
  cases d with
  | mk tree =>
    cases tree with
    | node row cs fs info =>
      change ["Declaration","Import","ForeignBlock","ForeignImport"].contains row.kind = true at ok
      simp only [attrs,bind,Option.bind_some,read,ok]
      rfl

-- Index the head separately. A wrapper always consumes tokens before
-- recurring and cannot accidentally absorb a second declaration.
inductive Entry : Token → Tokens → Item → Prop where
  | decl (j) : regular x → isName x = true → Names (x::y::xs) (x::more) [] → Initializer rhs v →
      Entry x ((y::xs) ++ tok ":" j::rhs) (constant x more v j)
  | lib {name : Token} (k i) : isName name = true → PathToken path →
      Entry (tok "foreign" k) [tok "import" i,name,path] (library k name path)
  | external {name x : Token} (k a s b) : isName name = true → name.text ≠ word "import" → x.text ≠ word "}" →
      Entry x xs d → Entry (tok "foreign" k)
        (name::tok "{" a::x::(xs ++ [tok ";" s,tok "}" b])) (foreignTree k name a b d)
  | marked {name x : Token} (k) : isName name = true → name.text ≠ word "(" →
      x.text ≠ word ";" ∧ x.text ≠ word "@" → canMark d = true →
      Entry x xs d → Entry (tok "@" k) (name::x::xs) (attach k name d)
  | guarded (k flag i j) : Entry x xs d →
      Entry (tok "when" k) (boolWord flag i::tok "do" j::x::xs) (branch k flag i d)

theorem entryRead {x xs d} (h : Entry x xs d) (s tail) {n} (enough : xs.length ≤ n) :
    topLevel (n+1) (x::(xs ++ tok ";" s::tail)) = some (d,tok ";" s::tail) := by
  induction h generalizing s tail n with
  | decl j reg named group init =>
    rw [List.append_assoc,List.cons_append]
    have dec := declared n j reg named group (initializerRead init s tail) (by simp [show starts "," (tok ";" s::tail) = false from rfl])
    rw [List.cons_append,constantItem] at dec
    exact dec
  | lib k i name path => exact libraryRead k i _ _ n _ name path
  | external k a sep b name no start _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.cons_append,List.append_assoc,List.nil_append]
      exact foreignRead _ k _ a b sep _ _ _ _ name no start (ih sep _ (n:=n) (by simp at enough; omega))
  | marked k name bare initial ok _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      exact attributeRead _ k _ _ _ _ _ name bare initial ok (ih s tail (n:=n) (by simp at enough; omega))
  | guarded k flag i j _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      exact whenRead _ k flag i j s _ _ tail (ih s tail (n:=n) (by simp at enough; omega))

def attributeNode (i j : Nat) (xs : List Tree) :=
  build "Attribute" (i,j) xs [] [("elems",xs.map Tree.span)]

inductive Decorations : Tokens → List Tree → Tokens → Prop where
  | done : starts "@" ts = false → Decorations ts [] ts
  | label (i) : isName x = true → x.text ≠ word "(" → starts ";" ts = false →
      Decorations ts vs rest → Decorations (tok "@" i::x::ts)
        (attributeNode i (finish x) [nameTree x]::vs) rest
  | group {ts next : Tokens} (i j) : Actuals .paren (Term d) {} ts xs k next → d ≤ ts.length+1 →
      next.length ≤ ts.length → starts ";" next = false → Decorations next vs rest →
      Decorations (tok "@" i::tok "(" j::ts) (attributeNode i (k+1) xs::vs) rest
  | separate {ts next : Tokens} (i j sep) : Actuals .paren (Term d) {} ts xs k (tok ";" sep::next) →
      d ≤ ts.length+1 → next.length ≤ ts.length → Decorations next vs rest →
      Decorations (tok "@" i::tok "(" j::ts) (attributeNode i (k+1) xs::vs) rest

theorem decorationsRead {ts vs rest} (h : Decorations ts vs rest)
    {fuel} (fit : ts.length < fuel) : attributes fuel ts = some (vs,rest) := by
  induction h generalizing fuel with
  | done h => cases fuel with
    | zero => omega
    | succ n => rw [attributes.eq_2,notExpected h]; rfl
  | @label x ts vs rest i yes left semi _ ih => cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fit
      have after := ih (fuel := n) (by omega)
      rw [attributes.eq_2]
      have no : expect "(" (x::ts) = none := by simp [expect,left]
      have atSign : expect "@" (tok "@" i::x::ts) = some (tok "@" i,x::ts) := rfl
      simp [atSign,no,yes,semi,after,guard]
      rfl
  | @group d xs k vs rest ts next i j a bound small semi _ ih => cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fit
      have after := ih (fuel := n) (by omega)
      have read := actualsRead (termRead {} bound) a (Nat.lt_succ_self _)
      simp only [ArgEnd.mark] at read
      rw [attributes.eq_2]
      change (attributeArgs ts >>= _) = _
      dsimp only [attributeArgs]
      have group : args (expr (ts.length+1) {}) ")" (ts.length+1) ts = some (xs,tok ")" k,next) := by
        unfold args expr
        rw [read]
        rfl
      rw [group]
      simp [semi,after]
      rfl
  | @separate d xs k vs rest ts next i j sep a bound small _ ih => cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at fit
      have after := ih (fuel := n) (by omega)
      have read := actualsRead (termRead {} bound) a (Nat.lt_succ_self _)
      simp only [ArgEnd.mark] at read
      rw [attributes.eq_2]
      change (attributeArgs ts >>= _) = _
      dsimp only [attributeArgs]
      have group : args (expr (ts.length+1) {}) ")" (ts.length+1) ts = some (xs,tok ")" k,tok ";" sep::next) := by
        unfold args expr
        rw [read]
        rfl
      rw [group]
      change (attributes n next >>= _) = _
      rw [after]
      rfl

def markedItem (a : Tree) (attrs : List Tree) (it : Item) :=
  let .node r cs tags es := it.tree
  let groups := ("attributes",(a::attrs).map Tree.span)::r.wire.groups.filter (·.1 != "attributes")
  let head := {r with span := (a.span.1,r.span.2), wire := {r.wire with groups}}
  Item.mk (.node head (a::(attrs ++ cs)) tags es)

def bareTail (rest : Tokens) :=
  starts "where" rest = false ∧ starts "#" rest = false ∧
  starts "---" rest = false ∧ starts "{" rest = false

theorem bareSignature {flag k l args d sig rest}
    (h : Signature (callable flag k) d (tok "(" l::args) sig rest)
    (fit : d ≤ args.length+1) (stop : bareTail rest) :
    value (args.length+2) (callable flag k::tok "(" l::args) = some (Item.mk sig,rest) := by
  have read := signatureTotal h (defaultRead (block (args.length+2+1)) args.length) fit
  obtain ⟨wh,tag,dash,brace⟩ := stop
  have plain : procedureTags sig rest = some (sig,rest) := by simp [procedureTags,tag]
  simp only [value,valueWith.eq_2]
  cases flag <;>
    change (signatureWith _ _ _ (tok "(" l::args) >>= _) = _ <;>
    erw [read]
  all_goals
    simp [notExpected wh,plain,notExpected dash,brace]

theorem signatureDeclaration {x y xs more flag k l args d sig rest} (n j)
    (reg : regular x) (named : isName x = true) (grouped : Names (x::y::xs) (x::more) [])
    (h : Signature (callable flag k) d (tok "(" l::args) sig rest)
    (fit : d ≤ args.length+1) (stop : bareTail rest)
    (single : ((x::more).length > 1 && starts "," rest) = false) :
    topLevel (n+1) ((x::y::xs) ++ tok ":" j::callable flag k::tok "(" l::args) =
      some (constant x more sig j,rest) := by
  have dec := declared (rhs := callable flag k::tok "(" l::args) n j reg named grouped (bareSignature h fit stop) single
  rw [constantItem] at dec
  exact dec

theorem composedDeclaration {x y xs more rhs v rest} (n j)
    (reg : regular x) (named : isName x = true) (grouped : Names (x::y::xs) (x::more) [])
    (proc : Procedure (Commands (rhs.length+1)) rhs v rest)
    (single : ((x::more).length > 1 && starts "," rest) = false) :
    topLevel (n+1) ((x::y::xs) ++ tok ":" j::rhs) = some (constant x more v j,rest) := by
  have dec := declared (rhs := rhs) n j reg named grouped
    (procedureValueRead (fun {_ _ _ _} h => commandRead h) proc) single
  rw [constantItem] at dec
  exact dec

theorem variableRead {x y xs more rhs d rest} (n)
    (first : regular x) (ordinary : Ordinary x) (grouped : Names (x::y::xs) (x::more) [])
    (v : Variable (embedded (Commands (((x::y::xs) ++ rhs).length+1))) x more [] rhs d rest) :
    topLevel (n+1) ((x::y::xs) ++ rhs) = some (d,rest) := by
  have skip : starts ":" rhs = false := by
    cases v with
    | inferred j op kind => rcases kind with rfl|rfl <;> rfl
    | typed _ _ _ cond | bare cond => exact cond
  have parsed := group grouped rhs
  rw [List.cons_append,List.cons_append] at parsed
  have read := variableSimple (inlineRead (fun {_ _ _ _} h => commandRead h)) false ordinary parsed v
  rw [List.cons_append,List.cons_append,topLevel.eq_1]
  obtain ⟨h1,h2,h3,h4,h5⟩ := first
  simp only [beq_eq_false_iff_ne.mpr h1,beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3,beq_eq_false_iff_ne.mpr h4,beq_eq_false_iff_ne.mpr h5,
    Bool.false_and,Bool.false_eq_true,ite_false,parsed,Option.pure_def]
  simp only [bind,Option.bind_some,skip,Bool.not_false,ite_true]
  exact read

inductive Phrase (inner : Element) (n : Nat) : Element where
  | fileBinding {rhs : Tokens} : regular x → Ordinary x → Names (x::y::xs) (x::more) [] →
      Variable (embedded (Commands (((x::y::xs) ++ rhs).length+1))) x more [] rhs d rest →
      Phrase inner n ((x::y::xs) ++ rhs) d rest
  | composed {rhs : Tokens} (j) : regular x → isName x = true → Names (x::y::xs) (x::more) [] →
      Procedure (Commands (rhs.length+1)) rhs v rest →
      ((x::more).length > 1 && starts "," rest) = false →
      Phrase inner n ((x::y::xs) ++ tok ":" j::rhs) (constant x more v j) rest
  | decl (s) : Entry x xs d → xs.length ≤ n →
      Phrase inner n (x::(xs ++ tok ";" s::tail)) d (tok ";" s::tail)
  | signature {args : Tokens} (j) : regular x → isName x = true → Names (x::y::xs) (x::more) [] →
      Signature (callable flag k) d (tok "(" l::args) sig rest →
      d ≤ args.length+1 → bareTail rest → ((x::more).length > 1 && starts "," rest) = false →
      Phrase inner n ((x::y::xs) ++ tok ":" j::callable flag k::tok "(" l::args)
        (constant x more sig j) rest
  | use (s) : Imports xs d → Phrase inner n (xs ++ tok ";" s::tail) d (tok ";" s::tail)
  | pick (s) : Picks xs d → Phrase inner n (xs ++ tok ";" s::tail) d (tok ";" s::tail)
  | decorated (i) : Decorations (tok "@" i::ts) (a::attrs) rest → inner rest d tail →
      canMark d = true → Phrase inner n (tok "@" i::ts) (markedItem a attrs d) tail
  | external (k a) : isName lib = true → lib.text ≠ word "import" →
      Members inner ts ds b tail → Phrase inner n (tok "foreign" k::lib::tok "{" a::ts)
        (Item.mk (build "ForeignBlock" (k,b+1) [nameTree lib,(blockItem a b ds).tree] [] [("attributes",[])])) tail
  | conditional (k a) : beforeBody (hd ++ tok "{" a::ts) = hd →
      hd.takeWhile (fun t => txt t != ";") = hd → Term depth {} 1 hd v [] → depth ≤ hd.length+1 →
      Members inner ts ds b tail → starts "else" tail = false →
      Phrase inner n (tok "when" k::(hd ++ tok "{" a::ts))
        (ThorFrontParse.conditional (tok "when" k) none v (blockItem a b ds) none) tail

def Region : Nat → Element
  | 0 => fun _ _ _ => False
  | n+1 => Phrase (Region n) n

theorem regionRead {n ts d tail} (h : Region n ts d tail) :
    topLevel n ts = some (d,tail) := by
  induction n generalizing ts d tail with
  | zero => contradiction
  | succ n ih =>
    rw [Region] at h
    cases h with
    | fileBinding reg ordinary names decl => exact variableRead n reg ordinary names decl
    | composed j reg name group proc one => exact composedDeclaration n j reg name group proc one
    | decl s item depth => exact entryRead item s _ depth
    | signature j reg name group h fit stop one =>
      exact signatureDeclaration n j reg name group h fit stop one
    | use s imp => exact imported imp n s _
    | pick s imp => exact picked imp n s _
    | @decorated ts a asx rest d tail i attrs entry valid =>
      change attributed _ _ = _
      unfold attributed
      rw [decorationsRead attrs (Nat.lt_succ_self _)]
      cases d with
      | mk tree =>
        cases tree with
        | node row cs tags es =>
          change ["Declaration","Import","ForeignBlock","ForeignImport"].contains row.kind = true at valid
          simp only [bind,Option.bind_some,ih entry,valid]
          rfl
    | @external lib ts ds b tail k a name avoid members =>
      have no : expect "import" (lib::tok "{" a::ts) = none := by simp [expect,avoid]
      have yes := memberBlock members (fun {_ _ _} e => ih e) a
      rw [topLevel.eq_1]
      have wordAt : txt (tok "foreign" k) = "foreign" := rfl
      simp [wordAt,no,name,yes,guard]
      rfl
    | @conditional hd ts depth v ds b tail k a splitAt clean expr fit members noElse =>
      have yes := memberBlock members (fun {_ _ _} e => ih e) a
      have cond : expression hd = some (v,[]) := termRead _ (Nat.le_trans fit (exprFuel hd)) expr
      have init : initPart hd = some (none,hd) := by simp [initPart,clean]
      have kw : txt (tok "when" k) = "when" := rfl
      have notDo : expect "do" (tok "{" a::ts) = none := rfl
      change ThorFrontParse.control (fun _ => blockWith (topLevel n)) (topLevel n) (tok "when" k) _ = _
      simp [ThorFrontParse.control,kw,splitAt,notDo,yes,init,cond,notExpected noElse,guard]

inductive Body : Tokens → List Item → Prop where
  | empty : Body [] []
  | region {ts tail : Tokens} (s) : Region (ts.length+1) ts d (tok ";" s::tail) →
      tail.length < ts.length → Body tail ds → Body ts (d::ds)
  | entry (s) : Entry x xs d → Body tail ds →
      Body (x::(xs ++ tok ";" s::tail)) (d::ds)
  | use {xs d tail ds} (s) : Imports xs d → Body tail ds →
      Body (xs ++ tok ";" s::tail) (d::ds)
  | pick {xs d tail ds} (s) : Picks xs d → Body tail ds →
      Body (xs ++ tok ";" s::tail) (d::ds)
  | decl {x y xs more rhs v tail ds} (j s) : regular x → isName x = true →
      Names (x::y::xs) (x::more) [] → Initializer rhs v → Body tail ds →
      Body ((x::y::xs) ++ tok ":" j::(rhs ++ tok ";" s::tail)) (constant x more v j::ds)

theorem sequence {ts ds} (derivation : Body ts ds) : Sequence ts ds := by
  induction derivation with
  | empty => exact .empty
  | region _ h len _ ih => exact .cons (regionRead h) rfl len ih
  | entry s h _ ih =>
    exact .cons (entryRead h s _ (by simp; omega)) rfl (by simp; omega) ih
  | use s h _ ih =>
    exact .cons (imported h _ s _) rfl (by simp; omega) ih
  | pick s h _ ih =>
    exact .cons (picked h _ s _) rfl (by simp; omega) ih
  | decl j s first name grouped h _ ih =>
    refine .cons ?_ (sep := tok ";" s) rfl (by simp; omega) ih
    rw [declared _ _ first name grouped (initializerRead h s _) (by simp [show ∀ xs, starts "," (tok ";" s::xs) = false from fun _ => rfl]),constantItem]
    rfl

theorem source {raw : Bytes} {start scanned kw pkg semi ts ds}
    (bytes : raw.all (fun c => c < 256) = true)
    (offset : fileStart raw = start) (within : start ≤ raw.length)
    (spelling : Lexical (raw.drop start) start [] [] .code scanned)
    (packet : continuations raw (join scanned) = kw::pkg::semi::ts)
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (body : Body ts ds) :
    derive raw = some (exportTree raw (fileTree raw start kw pkg ds)) :=
  sourceTotal bytes offset within (lexicalTotal spelling) packet header (sequence body)


-- The offset is counted in bytes, including CR before LF. Eligibility
-- for a particular build is a separate package-level decision.
inductive Preamble : Bytes → Nat → Prop where
  | done : (word "#+").isPrefixOf raw = false → Preamble raw 0
  | tag (line : Bytes) : 10 ∉ line → Preamble rest n →
      Preamble (35::43::(line ++ 10::rest)) (line.length+3+n)

theorem tagWidth (line rest : Bytes) (h : 10 ∉ line) :
    ((line ++ 10::rest).takeWhile (· != 10)).length = line.length := by
  induction line with
  | nil => rfl
  | cons x xs ih =>
    simp at h
    simp [Ne.symm h.1,ih h.2]

theorem preambleOffset {raw start} (h : Preamble raw start) {fuel} (len : raw.length < fuel) :
    headerBytes fuel raw = start ∧ start ≤ raw.length := by
  induction h generalizing fuel with
  | done no =>
    cases fuel with
    | zero => omega
    | succ => simp [headerBytes,no]
  | @tag rest n line no _ ih =>
    simp only [List.length_cons,List.length_append] at len ⊢
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨read,le⟩ := ih (fuel:=fuel) (by omega)
      have width : ((35::43::(line ++ 10::rest)).takeWhile (· != 10)).length+1 = line.length+3 := by
        change ((line ++ 10::rest).takeWhile (· != 10)).length+3 = _
        rw [tagWidth line rest no]
      have drop : (35::43::(line ++ 10::rest)).drop (line.length+3) = rest := by
        simp [List.drop_append]
      constructor
      · rw [headerBytes]
        simp only [show (word "#+").isPrefixOf (35::43::(line ++ 10::rest)) = true from rfl,
          ite_true,width,drop,read]
      · omega

-- Operators consist of adjacent punctuation. A valid third byte always
-- takes priority over stopping at a two-byte prefix.
def Pair (a b : Token) : Prop :=
  finish a = b.pos ∧ a.text.length = 1 ∧ b.text.length = 1 ∧
  a.text ≠ [59] ∧ b.text ≠ [59] ∧ txt (merge a b) ∈ doubles

def Third (a b c : Token) : Prop :=
  finish b = c.pos ∧ c.text ≠ [59] ∧ txt (merge (merge a b) c) ∈ triples

theorem pairSpec (a b) : pairOK a b = true ↔ Pair a b := by
  simp [pairOK,Pair,and_assoc]

theorem thirdSpec (a b c) : tripleOK a b c = true ↔ Third a b c := by
  simp [tripleOK,Third,and_assoc]

inductive Grouped : Tokens → Tokens → Prop where
  | nil : Grouped [] []
  | last (a) : Grouped [a] [a]
  | single : ¬ Pair a b → Grouped (b::ts) out → Grouped (a::b::ts) (a::out)
  | finalPair : Pair a b → Grouped [a,b] [merge a b]
  | pair : Pair a b → ¬ Third a b c → Grouped (c::ts) out →
      Grouped (a::b::c::ts) (merge a b::out)
  | triple : Pair a b → Third a b c → Grouped ts out →
      Grouped (a::b::c::ts) (merge (merge a b) c::out)

theorem groupRead {ts out} (h : Grouped ts out) : join ts = out := by
  induction h with
  | nil | last => rfl
  | single | finalPair | pair | triple => rw [join.eq_def]; simp only [pairSpec,thirdSpec, *]; simp_all

-- A physical newline before a colon may be dropped. An actual ';'
-- or a token in the preceding file header cannot be that newline.
def Continuation (raw : Bytes) (base : Nat) (t : Token) (ts : Tokens) : Prop :=
  t.text = [59] ∧ (ts.head?.any fun u => u.text == [58]) = true ∧
    base ≤ t.pos ∧ raw[t.pos-base]? = some 10

inductive Lines (raw : Bytes) (base : Nat) : Tokens → Tokens → Prop where
  | nil : Lines raw base [] []
  | keep : ¬ Continuation raw base t ts → Lines raw base ts out → Lines raw base (t::ts) (t::out)
  | drop : Continuation raw base t ts → Lines raw base ts out → Lines raw base (t::ts) out

theorem lineRead {raw base ts out} (h : Lines raw base ts out) :
    continuationsAt raw base ts = out := by
  induction h with
  | nil => rfl
  | @keep t ts out no _ ih =>
    rw [continuationsAt]
    have colon : word ":" = [58] := rfl
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,starts,colon,and_assoc,ih]
    exact ite_eq_right no
  | @drop t ts out yes _ ih =>
    rw [continuationsAt]
    have colon : word ":" = [58] := rfl
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,starts,colon,and_assoc,ih]
    exact ite_eq_left yes

theorem groupedAll (ts : Tokens) : Grouped ts (join ts) := by
  induction ts using join.induct with
  | case1 => exact .nil
  | case2 a => exact .last a
  | case3 a b h =>
    rw [join.eq_def]; simp only [h,ite_true]
    exact .finalPair ((pairSpec a b).mp h)
  | case4 a b h c cs hc ih =>
    rw [join.eq_def]; simp only [h,ite_true,hc]
    exact .triple ((pairSpec a b).mp h) ((thirdSpec a b c).mp hc) ih
  | case5 a b h c cs hc ih =>
    rw [join.eq_def]; simp only [h,hc,ite_true]
    exact .pair ((pairSpec a b).mp h) (mt (thirdSpec a b c).mpr hc) ih
  | case6 a b ts h ih =>
    rw [join.eq_def]; simp only [h]
    exact .single (mt (pairSpec a b).mpr h) ih

theorem linesAll (raw base ts) : Lines raw base ts (continuationsAt raw base ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rw [continuationsAt]
    have colon : word ":" = [58] := rfl
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,starts,colon,and_assoc]
    split
    · exact .drop (by assumption) ih
    · exact .keep (by assumption) ih

-- Preamble on the tag suffix, anchored in the unmodified physical file.
def FilePreamble (raw : Bytes) (start : Nat) :=
  initialOffset raw ≤ start ∧ Preamble (headerBody raw) (start-initialOffset raw)

theorem fileOffset {raw start} (pre : FilePreamble raw start) :
    fileStart raw = start ∧ start ≤ raw.length := by
  obtain ⟨eq,le⟩ := preambleOffset pre.2 (Nat.lt_succ_self _)
  have lt := pre.1
  have fit := initialWithin raw
  simp only [fileStart,Nat.add_one]
  rw [eq]
  unfold headerBody at le
  rw [List.length_drop] at le
  omega

theorem sourceGrammar {raw : Bytes} {start scanned ops kw pkg semi ts ds}
    (bytes : raw.all (fun c => c < 256) = true)
    (preamble : FilePreamble raw start)
    (spelling : Lexical (raw.drop start) start [] [] .code scanned)
    (grouping : Grouped scanned ops)
    (lines : Lines raw 0 ops (kw::pkg::semi::ts))
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (body : Body ts ds) :
    derive raw = some (exportTree raw (fileTree raw start kw pkg ds)) := by
  obtain ⟨offset,within⟩ := fileOffset preamble
  exact source bytes offset within spelling (by rw [groupRead grouping]; exact lineRead lines) header body

open ThorPackage (Config FileTags Tag readTags tagRule prependTag)

-- A header proof retains occurrences, so selecting equal lines at
-- different positions cannot collapse either one.
inductive Headers (cfg : Config) (testing : Bool) : Nat → Bytes → FileTags → Prop where
  | done : (word "#+").isPrefixOf raw = false →
      Headers cfg testing pos raw {offset := pos}
  | tag {pos rest rule later} (line : Bytes) : 10 ∉ line →
      tagRule cfg testing (35::43::line) = some rule →
      Headers cfg testing (pos+(line.length+3)) rest later →
      Headers cfg testing pos (35::43::(line ++ 10::rest)) (prependTag pos (35::43::line) rule later)

theorem headerRead {cfg testing pos raw tags} (h : Headers cfg testing pos raw tags)
    {fuel} (len : raw.length < fuel) : readTags cfg testing fuel pos raw = some tags := by
  induction h generalizing fuel with
  | done no =>
    cases fuel with
    | zero => omega
    | succ => simp [readTags,no]
  | @tag pos rest rule later line no ruleEq _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_cons,List.length_append] at len
      have take : (35::43::(line ++ 10::rest)).takeWhile (· != 10) = 35::43::line := by
        change 35::43::(line ++ 10::rest).takeWhile (· != 10) = _
        have takeLine : ∀ l : Bytes, 10 ∉ l → (l ++ 10::rest).takeWhile (· != 10) = l := by
          intro l
          induction l with
          | nil => intro; rfl
          | cons x xs step =>
            intro absent
            simp at absent
            simp [Ne.symm absent.1,step absent.2]
        rw [takeLine line no]
      have drop : (35::43::(line ++ 10::rest)).drop (line.length+3) = rest := by simp [List.drop_append]
      have ok : line.length+3 ≤ (35::43::(line ++ 10::rest)).length := by simp
      specialize ih (fuel:=fuel) (by omega)
      rw [readTags]
      simp only [show (word "#+").isPrefixOf (35::43::(line ++ 10::rest)) = true from rfl,
        Bool.not_true,Bool.false_eq_true,ite_false,take,show (35::43::line).length+1 = line.length+3 from rfl,
        ok,drop,ruleEq,ih]
      rfl

theorem headerSpan {cfg testing pos raw tags} (h : Headers cfg testing pos raw tags) :
    pos ≤ tags.offset ∧ Preamble raw (tags.offset-pos) := by
  induction h with
  | done no =>
    simp only [Nat.sub_self]
    exact ⟨Nat.le_refl _,.done no⟩
  | @tag pos rest rule later line no _ _ ih =>
    change pos ≤ later.offset ∧ Preamble _ (later.offset-pos)
    rw [show later.offset-pos = line.length+3+(later.offset-(pos+(line.length+3))) by omega]
    exact ⟨by omega,.tag line no ih.2⟩

def FileHeaders (cfg : Config) (testing : Bool) (raw : Bytes) (tags : FileTags) :=
  Headers cfg testing (initialOffset raw) (headerBody raw) tags

def readFileTags (cfg : Config) (testing : Bool) (raw : Bytes) :=
  readTags cfg testing ((headerBody raw).length+1) (initialOffset raw) (headerBody raw)

theorem fileRead {cfg testing raw tags} (h : FileHeaders cfg testing raw tags) :
    readFileTags cfg testing raw = some tags :=
  headerRead h (Nat.lt_succ_self _)

theorem fileSpan {cfg testing raw tags} (h : FileHeaders cfg testing raw tags) :
    FilePreamble raw tags.offset := headerSpan h

def selectedFile (cfg : Config) (testing forceOdin : Bool) (filename : String) (raw : Bytes) :
    Option (FileTags × Option Packet) := do
  let tags ← readFileTags cfg testing raw
  unless tags.active do return (tags,none)
  return (tags,some (← forFile filename forceOdin raw))

theorem inactiveSource {cfg testing raw tags} (h : FileHeaders cfg testing raw tags)
    (off : tags.active = false) (filename forceOdin) :
    selectedFile cfg testing forceOdin filename raw = some (tags,none) := by
  simp [selectedFile,fileRead h,off]

theorem activeSource {cfg testing raw tags scanned ops kw pkg semi ts ds}
    (h : FileHeaders cfg testing raw tags) (active : tags.active = true)
    (bytes : raw.all (fun c => c < 256) = true)
    (spelling : Lexical (raw.drop tags.offset) tags.offset [] [] .code scanned)
    (grouping : Grouped scanned ops)
    (lines : Lines raw 0 ops (kw::pkg::semi::ts))
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (body : Body ts ds) (filename forceOdin) :
    let p := exportTree raw (fileTree raw tags.offset kw pkg ds)
    selectedFile cfg testing forceOdin filename raw =
      if thorMode filename forceOdin then some (tags,some p)
      else if common p then some (tags,some {p with separators := []}) else none := by
  have pre := fileSpan h
  have parsed := sourceGrammar bytes pre spelling grouping lines header body
  cases mode : thorMode filename forceOdin <;>
    simp [selectedFile,fileRead h,active,forFile,mode,parsed,guard] <;>
    split <;> rfl

-- Recover an entire interpolation in a single lexical rule, retaining
-- the exact unread suffix and the byte origin of the resulting token.
theorem richPrefix {raw p w ts state out}
    (h : ThorFrontLex.lex raw p w ts (.rich state) = some out) :
    ∃ inside rest parts, raw = inside ++ rest ∧ Rich rest inside p state parts ∧
      ThorFrontLex.lex rest (p+inside.length) []
        (⟨w.reverse ++ inside,p-w.length⟩::ts) .code = some out := by
  induction raw generalizing state w p with
  | nil => contradiction
  | cons c cs ih =>
    rw [ThorFrontLex.lex.eq_16] at h
    cases step : nextByte state p c cs with
    | none => simp [step] at h
    | some next =>
      rw [step] at h
      by_cases done : next.stack = []
      · refine ⟨[c],cs,_,rfl,.close step done,?_⟩
        simpa [done] using h
      · simp only [List.isEmpty_iff,done,ite_false] at h
        obtain ⟨xs,rest,parts,rfl,path,finish⟩ := ih h
        refine ⟨c::xs,rest,parts,rfl,.more step done path,?_⟩
        simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm] using finish

-- Comments are entered with an empty pending word. Rich strings are
-- handled by richPrefix, not left as a separate top-level state.
def LexState (w : Bytes) : Mode → Prop
  | .rich _ => False
  | .block _ | .comment | .continuation => w = []
  | _ => True

def Shorter (raw : Bytes) (out : Tokens) :=
  ∀ ⦃bs : Bytes⦄, bs.length < raw.length → ∀ ⦃p w ts mode⦄, LexState w mode →
    ThorFrontLex.lex bs p w ts mode = some out → Lexical bs p w ts mode out

theorem recoverCode {c cs p w ts out}
    (ih : Shorter (c::cs) out)
    (h : ThorFrontLex.lex (c::cs) p w ts .code = some out) :
    Lexical (c::cs) p w ts .code out := by
  by_cases start : ordinary c cs
  · rw [code p w ts start] at h
    have tail : cs.length < (c::cs).length := by simp
    split at h
    · next word => exact .wordByte start word (ih tail trivial h)
    · next notWord =>
      split at h
      · next beginStr =>
        obtain ⟨inside,rest,parts,rfl,path,after⟩ := richPrefix h
        exact .interpolation beginStr path (ih (by simp; omega) trivial after)
      · next notRich =>
        have nr := Bool.eq_false_iff.mpr notRich
        split at h
        · next quote =>
          match cs with
          | [] => exact .single quote nr (by simp [noTriple]) (ih tail trivial h)
          | [_] => exact .single quote nr (by simp [noTriple]) (ih tail trivial h)
          | a::b::rest =>
            change (if c != 39 && a == c && b == c then _ else _) = _ at h
            split at h
            · next triple =>
              simp at triple
              obtain ⟨⟨ne,rfl⟩,rfl⟩ := triple
              have q : (b == 34 || b == 96) = true := by
                simp [delimiter] at quote
                simp; omega
              exact .triple q nr (ih (by simp; omega) trivial h)
            · next ordinaryQuote =>
              refine .single quote nr ?_ (ih tail trivial h)
              intro x y bs eq
              cases eq
              exact Bool.eq_false_iff.mpr ordinaryQuote
        · split at h
          · next space => exact .whitespace space (ih tail trivial h)
          · split at h
            · next nl =>
              obtain rfl := eq_of_beq nl
              exact .newline (ih tail trivial h)
            · split at h
              · next mark => exact .symbol start (Bool.eq_false_iff.mpr notWord) mark (ih tail trivial h)
              · split at h
                · next slash =>
                  obtain rfl := eq_of_beq slash
                  exact .joinStart (ih tail rfl h)
                · contradiction
  · have startsComment : (∃ bs, c = 47 ∧ cs = 47::bs) ∨ (∃ bs, c = 47 ∧ cs = 42::bs) ∨
        (∃ bs, c = 35 ∧ cs = 33::bs) := by
      apply Classical.byContradiction
      intro no
      exact start ⟨fun bs a b => no (.inl ⟨bs,a,b⟩),fun bs a b => no (.inr (.inl ⟨bs,a,b⟩)),
        fun bs a b => no (.inr (.inr ⟨bs,a,b⟩))⟩
    rcases startsComment with ⟨bs,rfl,rfl⟩ | ⟨bs,rfl,rfl⟩ | ⟨bs,rfl,rfl⟩
    · rw [ThorFrontLex.lex.eq_11] at h; exact .commentStart (ih (by simp; omega) rfl h)
    · rw [ThorFrontLex.lex.eq_12] at h; exact .blockStart (ih (by simp; omega) rfl h)
    · rw [ThorFrontLex.lex.eq_13] at h; exact .hashComment (ih (by simp; omega) rfl h)

private theorem quoteEq {c cs p w ts q triple} : ThorFrontLex.lex (c::cs) p w ts (.quoted q triple) =
      if c == 0 || (!triple && q != 96 && c == 10) then none
      else if c == 92 && q != 96 then
        match cs with
        | [] => none
        | e::rest => ThorFrontLex.lex rest (p+2) (e::c::w) ts (.quoted q triple)
      else if c == q && !triple then
        let t := (c::w).reverse
        if ThorFrontLex.literal q false t then ThorFrontLex.lex cs (p+1) [] (⟨t,p-w.length⟩::ts) .code else none
      else match cs with
        | a::b::rest =>
          if triple && c == q && a == q && b == q then
            let t := (b::a::c::w).reverse
            if ThorFrontLex.literal q true t then ThorFrontLex.lex rest (p+3) [] (⟨t,p-w.length⟩::ts) .code else none
          else ThorFrontLex.lex (a::b::rest) (p+1) (c::w) ts (.quoted q triple)
        | rest => ThorFrontLex.lex rest (p+1) (c::w) ts (.quoted q triple) := by
    cases cs with
    | nil => rw [ThorFrontLex.lex.eq_9]
    | cons _ tail => rw [ThorFrontLex.lex.eq_10]; cases tail <;> rfl

theorem recoverQuoted {c cs p w ts q triple out}
    (ih : Shorter (c::cs) out)
    (h : ThorFrontLex.lex (c::cs) p w ts (.quoted q triple) = some out) :
    Lexical (c::cs) p w ts (.quoted q triple) out := by
  have smaller : cs.length < (c::cs).length := by simp
  rw [quoteEq] at h
  split at h
  · contradiction
  · next valid =>
    split at h
    · next escape =>
      simp at escape
      obtain ⟨rfl,ne⟩ := escape
      cases cs with
      | nil => contradiction
      | cons => exact .escape ne (ih (by simp; omega) trivial h)
    · next simple =>
      have ok : plain c q triple = true := by
        simp only [plain,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨Bool.eq_false_iff.mpr valid,Bool.eq_false_iff.mpr simple⟩
      split at h
      · next last =>
        simp at last
        obtain ⟨rfl,rfl⟩ := last
        dsimp only at h
        split at h
        · next good => exact .close ok good (ih smaller trivial h)
        · contradiction
      · next keep =>
        have more := Bool.eq_false_iff.mpr keep
        match cs with
        | [] => exact .quotedByte ok more (by simp) (ih smaller trivial h)
        | [_] => exact .quotedByte ok more (by simp) (ih smaller trivial h)
        | a::b::rest =>
          dsimp only at h
          split at h
          · next close =>
            simp at close
            obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := close
            split at h
            · next good => exact .closeTriple ok good (ih (by simp; omega) trivial h)
            · contradiction
          · next notTriple =>
            refine .quotedByte ok more ?_ (ih smaller trivial h)
            intro x y tail eq
            cases eq
            exact Bool.eq_false_iff.mpr notTriple

theorem lexicalComplete {raw p w ts mode out} (state : LexState w mode)
    (h : ThorFrontLex.lex raw p w ts mode = some out) :
    Lexical raw p w ts mode out := by
  induction len : raw.length using Nat.strongRecOn generalizing raw p w ts mode with
  | ind size smaller =>
    have ih : Shorter raw out := fun {_} lt {_ _ _ _} ok hit => smaller _ (lt_of_lt_of_eq lt len) ok hit rfl
    cases raw with
    | nil =>
      cases mode with
      | code =>
        rw [ThorFrontLex.lex.eq_1] at h
        cases h
        exact .endCode
      | comment =>
        change w = [] at state
        subst w
        rw [ThorFrontLex.lex.eq_2] at h
        cases h
        exact .endComment
      | _ => contradiction
    | cons c cs =>
      cases mode with
      | rich => contradiction
      | continuation =>
        change w = [] at state
        subst w
        rw [ThorFrontLex.lex.eq_17] at h
        split at h
        · next nl =>
          obtain rfl := eq_of_beq nl
          exact .joinLine (ih (by simp) trivial h)
        · split at h
          · next blank => exact .joinPad blank (ih (by simp) rfl h)
          · contradiction
      | code => exact recoverCode ih h
      | quoted => exact recoverQuoted ih h
      | comment =>
        change w = [] at state
        subst w
        by_cases nl : c = 10
        · subst c; rw [ThorFrontLex.lex.eq_4] at h
          exact .newlineComment (ih (by simp) trivial h)
        · rw [ThorFrontLex.lex.eq_5 _ _ _ _ _ nl] at h
          by_cases z : c = 0
          · simp [z] at h
          · simp only [beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,ite_false] at h
            exact .commentByte nl z (ih (by simp) rfl h)
      | block d =>
        change w = [] at state
        subst w
        by_cases start : ∃ rest, c = 47 ∧ cs = 42::rest
        · obtain ⟨bs,rfl,rfl⟩ := start
          rw [ThorFrontLex.lex.eq_6] at h
          exact .nest (ih (by simp; omega) rfl h)
        by_cases finish : ∃ rest, c = 42 ∧ cs = 47::rest
        · obtain ⟨bs,rfl,rfl⟩ := finish
          rw [ThorFrontLex.lex.eq_7] at h
          cases d with
          | zero => exact .closeBlock (ih (by simp; omega) trivial h)
          | succ => exact .unnest (ih (by simp; omega) rfl h)
        have a : ∀ rest, c = 47 → cs = 42::rest → False := fun r u v => start ⟨r,u,v⟩
        have b : ∀ rest, c = 42 → cs = 47::rest → False := fun r u v => finish ⟨r,u,v⟩
        rw [ThorFrontLex.lex.eq_8 _ _ _ _ _ _ a b] at h
        by_cases z : c = 0
        · simp [z] at h
        · simp only [beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,ite_false] at h
          exact .blockByte z a b (ih (by simp) rfl h)

theorem scanExact {raw p out} :
    ThorFrontLex.scan raw p = some out ↔ Lexical raw p [] [] .code out :=
  ⟨fun h => lexicalComplete trivial h,lexicalTotal⟩

private theorem breakLine (cs : Bytes) (ok : (cs.takeWhile (· != 10)).length < cs.length) :
    ∃ line rest, 10 ∉ line ∧ cs = line ++ 10::rest ∧ cs.takeWhile (· != 10) = line := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases stop : c = 10
    · subst c; exact ⟨[],cs,by simp,rfl,rfl⟩
    · simp [stop] at ok
      obtain ⟨line,rest,absent,eq,take⟩ := ih ok
      exact ⟨c::line,rest,by simp [Ne.symm stop,absent],by rw [eq]; rfl,by simp [stop,take]⟩

theorem headerComplete {cfg testing fuel pos raw tags}
    (h : readTags cfg testing fuel pos raw = some tags) :
    Headers cfg testing pos raw tags := by
  induction fuel generalizing pos raw tags with
  | zero => contradiction
  | succ fuel ih =>
    cases start : (word "#+").isPrefixOf raw with
    | false =>
      simp [readTags,start] at h
      subst tags
      exact .done start
    | true =>
      have pair : ∃ xs, raw = 35::43::xs := by
        change ([35,43] : Bytes).isPrefixOf raw = true at start
        obtain ⟨xs,eq⟩ := List.isPrefixOf_iff_prefix.mp start
        exact ⟨xs,eq.symm⟩
      obtain ⟨xs,rfl⟩ := pair
      let bs := xs.takeWhile (· != 10)
      change (guard ((35::43::bs).length+1 ≤ (35::43::xs).length) >>= fun _ =>
        tagRule cfg testing (35::43::bs) >>= fun rule =>
          readTags cfg testing fuel (pos+(bs.length+3)) (xs.drop (bs.length+1)) >>= fun rest =>
            some (prependTag pos (35::43::bs) rule rest)) = some tags at h
      by_cases fit : bs.length < xs.length
      · obtain ⟨line,rest,no,eq,take⟩ := breakLine xs fit
        have width : bs = line := take
        rw [width,eq] at h
        have drop : (line ++ 10::rest).drop (line.length+1) = rest := by simp
        simp only [drop,guard,List.length_cons,List.length_append,show
          line.length+2+1 ≤ line.length+(rest.length+1)+2 by omega,ite_true,pure,bind,
          Option.bind_some] at h
        cases rule : tagRule cfg testing (35::43::line) with
        | none => simp [rule] at h
        | some r =>
          cases more : readTags cfg testing fuel (pos+(line.length+3)) rest with
          | none => simp [rule,more] at h
          | some next =>
            simp [rule,more] at h
            subst tags
            rw [eq]
            exact .tag line no rule (ih more)
      · have bad : ¬ bs.length + 1 ≤ xs.length := fit
        simp [guard,bad] at h
        contradiction

theorem headersExact {cfg testing pos raw tags} :
    readTags cfg testing (raw.length+1) pos raw = some tags ↔ Headers cfg testing pos raw tags :=
  ⟨headerComplete,fun h => headerRead h (Nat.lt_succ_self _)⟩

theorem fileHeadersExact {cfg testing raw tags} :
    readFileTags cfg testing raw = some tags ↔ FileHeaders cfg testing raw tags := headersExact

-- The interface between the byte grammar and the declaration grammar.
-- It has an exact characterization for every input, including exclusion.
inductive Prepared (cfg : Config) (testing : Bool) (raw : Bytes) :
    FileTags → Option Tokens → Prop where
  | skip : FileHeaders cfg testing raw tags → tags.active = false →
      Prepared cfg testing raw tags none
  | keep : FileHeaders cfg testing raw tags → tags.active = true →
      Lexical (raw.drop tags.offset) tags.offset [] [] .code scanned →
      Grouped scanned ops → Lines raw 0 ops tokens →
      Prepared cfg testing raw tags (some tokens)

def prepare (cfg : Config) (testing : Bool) (raw : Bytes) : Option (FileTags × Option Tokens) := do
  let tags ← readFileTags cfg testing raw
  unless tags.active do return (tags,none)
  let tokens ← ThorFrontLex.scan (raw.drop tags.offset) tags.offset
  return (tags,some (continuationsAt raw 0 (join tokens)))

theorem prepareExact {cfg testing raw tags tokens} :
    prepare cfg testing raw = some (tags,tokens) ↔ Prepared cfg testing raw tags tokens := by
  constructor
  · intro h
    cases head : readFileTags cfg testing raw with
    | none => simp [prepare,head] at h
    | some chosen =>
      have deriv := fileHeadersExact.mp head
      cases act : chosen.active with
      | false =>
        simp [prepare,head,act] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .skip deriv act
      | true =>
        cases lexed : ThorFrontLex.scan (raw.drop chosen.offset) chosen.offset with
        | none => simp [prepare,head,act,lexed] at h
        | some ts =>
          simp [prepare,head,act,lexed] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .keep deriv act (scanExact.mp lexed) (groupedAll _) (linesAll _ _ _)
  · intro deriv
    cases deriv with
    | skip head off => simp [prepare,fileHeadersExact.mpr head,off]
    | keep head on lexed groups lines =>
      simp [prepare,fileHeadersExact.mpr head,on,scanExact.mpr lexed,groupRead groups,lineRead lines]

theorem prepareRejected {cfg testing raw} :
    prepare cfg testing raw = none ↔ ∀ tags tokens, ¬Prepared cfg testing raw tags tokens := by
  simp only [← prepareExact]
  cases prepare cfg testing raw with
  | none => simp
  | some pair => exact ⟨by simp,fun h => (h pair.1 pair.2 rfl).elim⟩

theorem preparedUnique {cfg testing raw tags tokens other more}
    (a : Prepared cfg testing raw tags tokens) (b : Prepared cfg testing raw other more) :
    tags = other ∧ tokens = more :=
  Prod.mk.inj (Option.some.inj ((prepareExact.mpr a).symm.trans (prepareExact.mpr b)))

theorem preparedSource {cfg testing raw tags kw pkg semi ts ds}
    (input : Prepared cfg testing raw tags (some (kw::pkg::semi::ts)))
    (bytes : raw.all (fun c => c < 256) = true)
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (body : Body ts ds) (filename forceOdin) :
    let p := exportTree raw (fileTree raw tags.offset kw pkg ds)
    selectedFile cfg testing forceOdin filename raw =
      if thorMode filename forceOdin then some (tags,some p)
      else if common p then some (tags,some {p with separators := []}) else none := by
  cases input with
  | keep head on lexed groups lines =>
    exact activeSource head on bytes lexed groups lines header body filename forceOdin

-- File structure is independent of how an individual entry was derived.
-- The only implicit terminator is the consumed pair of tokens '->' '!'.
inductive Terminates (ts : Tokens) : Tokens → Tokens → Prop where
  | semi : t.text = word ";" → Terminates ts (t::tail) tail
  | diverging : starts ";" rest = false →
      (ts.take (ts.length-rest.length)).reverse = bang::arrow::left →
      txt bang = "!" → txt arrow = "->" → Terminates ts rest rest

inductive Entries (item : Element) : Tokens → List Item → Prop where
  | done : Entries item [] []
  | add : ts ≠ [] → item ts d rest → Terminates ts rest tail → Entries item tail ds →
      Entries item ts (d::ds)

def LocalRead (ts : Tokens) (d : Item) (rest : Tokens) :=
  topLevel (ts.length+1) ts = some (d,rest)

theorem entriesMap {a b : Element} (f : ∀ ⦃ts d rest⦄, a ts d rest → b ts d rest)
    {ts ds} (h : Entries a ts ds) : Entries b ts ds := by
  induction h with
  | done => exact .done
  | add ne entry split _ ih => exact .add ne (f entry) split ih

theorem entriesFit {a : Element}
    (advance : ∀ ⦃ts d rest⦄, a ts d rest → rest.length < ts.length)
    {ts ds} (h : Entries a ts ds) : ds.length ≤ ts.length := by
  induction h with
  | done => exact Nat.le_refl _
  | add _ e cut _ ih =>
    have progress := advance e
    cases cut <;> simp only [List.length_cons] at * <;> omega

theorem entriesRead {ts ds fuel} (h : Entries LocalRead ts ds) (fit : ds.length ≤ fuel) :
    decls fuel ts = some ds := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @add ts d rest tail ds ne entry term _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      have more := ih (fuel := n) (by simpa using fit)
      obtain _ | ⟨t,ts⟩ := ts
      · contradiction
      unfold LocalRead at entry
      rw [decls.eq_def]
      simp only [entry,bind,Option.bind_some]
      cases term with
      | semi stop => simp [expect,stop,more]
      | diverging no consumed bang arrow =>
        simp [-List.length_cons,notExpected no,consumed,bang,arrow,guard,more]

theorem entriesComplete {ts ds fuel} (h : decls fuel ts = some ds) :
    Entries LocalRead ts ds ∧ ds.length ≤ fuel := by
  induction fuel generalizing ts ds with
  | zero =>
    cases ts with
    | nil => cases h; exact ⟨.done,Nat.le_refl _⟩
    | cons => contradiction
  | succ n ih =>
    cases ts with
    | nil => cases h; exact ⟨.done,Nat.zero_le _⟩
    | cons t ts =>
      rw [decls.eq_def] at h
      simp only [bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨d,rest⟩,head,h⟩ := h
      have finish : ∀ tail, Terminates (t::ts) rest tail →
          (decls n tail >>= fun xs => some (d::xs)) = some ds →
          Entries LocalRead (t::ts) ds ∧ ds.length ≤ n+1 := by
        intro tail term done
        simp only [bind,Option.bind_eq_some_iff,Option.some.injEq] at done
        obtain ⟨xs,read,rfl⟩ := done
        have next := ih read
        exact ⟨.add (by simp) head term next.1,Nat.succ_le_succ next.2⟩
      simp only [pure] at h
      split at h
      · next sep after stop =>
        cases rest with
        | nil => contradiction
        | cons u rest =>
          simp [expect] at stop
          obtain ⟨endAt,rfl,rfl⟩ := stop
          exact finish _ (.semi endAt) h
      · next missing =>
        have no : starts ";" rest = false := by
          cases rest with
          | nil => rfl
          | cons u rest =>
            simp [expect] at missing
            simp [starts]
            exact missing
        split at h
        · next bang arrow left eq =>
          by_cases good : txt bang = "!" ∧ txt arrow = "->"
          · simp only [good.1,good.2,beq_self_eq_true,Bool.and_self,guard,ite_true,pure,
              Option.bind_some] at h
            exact finish _ (.diverging no eq good.1 good.2) h
          · simp [guard,good] at h
            contradiction
        · contradiction

theorem entriesExact {ts ds fuel} :
    decls fuel ts = some ds ↔ Entries LocalRead ts ds ∧ ds.length ≤ fuel :=
  ⟨entriesComplete,fun h => entriesRead h.1 h.2⟩

-- Strip away the implementation details of file selection, dialect
-- routing and packet construction. The local entry language is explicit.
inductive FileSyntax (item : Element) (raw : Bytes) (offset : Nat) : Tokens → Packet → Prop where
  | packageFile : raw.all (fun c => c < 256) = true →
      txt kw = "package" → isName pkg = true → txt semi = ";" →
      Entries item ts ds → ds.length ≤ ts.length →
      FileSyntax item raw offset (kw::pkg::semi::ts)
        (exportTree raw (fileTree raw offset kw pkg ds))

inductive Dialect (name : String) (forced : Bool) (packet : Packet) : Packet → Prop where
  | thor : thorMode name forced = true → Dialect name forced packet packet
  | odin : thorMode name forced = false → common packet = true →
      Dialect name forced packet {packet with separators := []}

inductive FileEvidence (item : Element) (cfg : Config) (testing forced : Bool)
    (name : String) (raw : Bytes) : FileTags → Option Packet → Prop where
  | inactive : Prepared cfg testing raw tags none → FileEvidence item cfg testing forced name raw tags none
  | active : Prepared cfg testing raw tags (some tokens) →
      FileSyntax item raw tags.offset tokens packet → Dialect name forced packet projected →
      FileEvidence item cfg testing forced name raw tags (some projected)

theorem syntaxRead {item cfg testing raw tags tokens packet}
    (sound : ∀ ⦃ts d rest⦄, item ts d rest → LocalRead ts d rest)
    (prepared : Prepared cfg testing raw tags (some tokens))
    (file : FileSyntax item raw tags.offset tokens packet) :
    ThorFrontParse.derive raw = some packet := by
  cases prepared with
  | keep head on lexed groups lines =>
    have pre := fileSpan head
    obtain ⟨offset,within⟩ := fileOffset pre
    have same := lineRead lines
    cases file with
    | @packageFile key nameTok sep toks items bytes kw pkg semi entries len =>
      have lexed := scanExact.mpr lexed
      rw [← groupRead groups] at same
      change continuations raw _ = _ at same
      have reads := entriesRead (entriesMap sound entries) len
      simp [ThorFrontParse.derive,bytes,offset,within,lexed,same,kw,pkg,semi,guard,reads]

theorem fileEvidenceSound {item cfg testing forced name raw tags packet}
    (sound : ∀ ⦃ts d rest⦄, item ts d rest → LocalRead ts d rest)
    (h : FileEvidence item cfg testing forced name raw tags packet) :
    selectedFile cfg testing forced name raw = some (tags,packet) := by
  cases h with
  | inactive prepared =>
    cases prepared with
    | skip head off => exact inactiveSource head off _ _
  | active prepared file dialect =>
    have read := syntaxRead sound prepared file
    cases prepared with
    | keep head on lexed groups lines =>
      cases dialect with
      | thor mode => simp [selectedFile,fileHeadersExact.mpr head,on,forFile,read,mode]
      | odin mode allowed => simp [selectedFile,fileHeadersExact.mpr head,on,forFile,read,mode,allowed,guard]

theorem recoverSyntax {cfg testing raw tags packet}
    (head : FileHeaders cfg testing raw tags) (active : tags.active = true)
    (read : ThorFrontParse.derive raw = some packet) :
    ∃ tokens, Prepared cfg testing raw tags (some tokens) ∧
      FileSyntax LocalRead raw tags.offset tokens packet := by
  have pre := fileSpan head
  obtain ⟨offset,within⟩ := fileOffset pre
  unfold ThorFrontParse.derive at read
  rw [offset] at read
  simp only [bind,Option.bind_eq_some_iff] at read
  obtain ⟨_,bytes,_,_,ts,lexed,read⟩ := read
  have valid : raw.all (fun c => c < 256) = true := by
    simpa [guard] using bytes
  refine ⟨_,.keep head active (scanExact.mp lexed) (groupedAll _) (linesAll _ _ _),?_⟩
  change FileSyntax _ _ _ (continuations raw (join ts)) _
  split at read
  · next kw pkg semi rest eq =>
    simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at read
    obtain ⟨_,hdr,ds,assembled,rfl⟩ := read
    simp [guard] at hdr
    rw [eq]
    have proof := entriesComplete assembled
    exact .packageFile valid hdr.1 hdr.2.1 hdr.2.2 proof.1 proof.2
  · contradiction

-- Exact for the model with LocalRead. This is a decomposition, not a
-- proof that every valid source declaration is accepted by topLevel.
theorem selectionExact {cfg testing forced name raw tags packet} :
    selectedFile cfg testing forced name raw = some (tags,packet) ↔
    FileEvidence LocalRead cfg testing forced name raw tags packet := by
  refine ⟨?_,fileEvidenceSound (fun {_ _ _} h => h)⟩
  intro h
  unfold selectedFile at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨info,read,rest⟩ := h
  have head := fileHeadersExact.mp read
  cases act : info.active with
  | false =>
    simp [act] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact .inactive (.skip head act)
  | true =>
    simp [act,Option.bind_eq_some_iff] at rest
    obtain ⟨p,parsed,rfl,rfl⟩ := rest
    have routeProof := route.mp parsed
    split at routeProof
    · next thor =>
      obtain ⟨_,prepared,syntaxTree⟩ := recoverSyntax head act routeProof
      exact .active prepared syntaxTree (.thor thor)
    · next odin =>
      obtain ⟨q,deriveEq,allowed,rfl⟩ := routeProof
      obtain ⟨_,prepared,syntaxTree⟩ := recoverSyntax head act deriveEq
      exact .active prepared syntaxTree (.odin (Bool.eq_false_iff.mpr odin) allowed)

abbrev SourceEntry : Element := fun ts d rest => Region (ts.length+1) ts d rest

theorem selectionFromGrammar {cfg testing forced name raw tags packet}
    (h : FileEvidence SourceEntry cfg testing forced name raw tags packet) :
    selectedFile cfg testing forced name raw = some (tags,packet) :=
  fileEvidenceSound (fun {_ _ _} d => regionRead d) h

-- Conditional registration is all-or-nothing. Every binding used by the
-- replay has a known decision and the retained bindings stay in source
-- registration order. Disabled names cannot hide an enabled overload.
theorem configuredRows {src p obs} (h : configured src p = some obs) :
    let w := ThorFrontResolve.rows p
    let a := ThorFrontFrames.build w w.length
    let l := ThorFrontResolve.links p
    let ds := ThorFrontResolve.bindings w a l p.promoted
    (∀ b ∈ ds, enabled src w ds b ≠ none) ∧
    obs = ThorFrontResolve.observations p w a l
      (ds.filter (fun b => enabled src w ds b == some true)) := by
  let w := ThorFrontResolve.rows p
  let a := ThorFrontFrames.build w w.length
  let l := ThorFrontResolve.links p
  let ds := ThorFrontResolve.bindings w a l p.promoted
  change Option.bind (register (enabled src w ds) ds)
    (fun live => some (ThorFrontResolve.observations p w a l live)) = some obs at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨xs,hx,he⟩ := h
  obtain ⟨rfl,known⟩ := registered hx
  exact ⟨known,(Option.some.inj he).symm⟩

theorem odinImports {name raw p} (h : forFile name true raw = some p) :
    ∀ e ∈ p.extras, e.2.1 ≠ "wildcard" ∧ e.2.1 ≠ "selection" := by
  have parsed := route.mp h
  simp only [thorMode,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false] at parsed
  obtain ⟨q,_,commonSyntax,rfl⟩ := parsed
  simp only [common,Bool.and_eq_true] at commonSyntax
  have ok := commonSyntax.1.2
  intro e he
  have no := List.all_eq_true.mp ok e he
  simp at no
  exact no

theorem uniqueScan {raw start a b}
    (ha : Lexical raw start [] [] .code a) (hb : Lexical raw start [] [] .code b) : a = b :=
  Option.some.inj ((lexicalTotal ha).symm.trans (lexicalTotal hb))

open ThorIndexRoute (Span field)

-- The AST retains only documentation groups. Recover all comments from
-- gaps between real lexemes, never from within literal contents.
def space (c : Nat) := horizontal c || c == 10 || c == 59

-- A continuation separates tokens but has no token or comment span.
-- Do not let a stray backslash masquerade as whitespace in a gap.
def gapSpace (c : Nat) (cs : Bytes) :=
  space c || c == 92 && (cs.dropWhile horizontal).head? == some 10

def trivia (hi : Nat) : Nat → Bytes → Option (List Span)
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,c::cs => do
    if gapSpace c cs then return ← trivia hi fuel cs
    let rest ← commentTail (c::cs)
    let spans ← trivia hi fuel rest
    return (hi-(cs.length+1),hi-rest.length)::spans

def gaps (pos : Nat) (src : Bytes) : Tokens → Option (List Span)
  | [] => trivia (pos+src.length) src.length src
  | t::ts => do
    if t.text == [59] then return ← gaps pos src ts
    guard (pos ≤ t.pos)
    let skip := t.pos-pos
    let gap ← trivia t.pos skip (src.take skip)
    let more ← gaps (finish t) (src.drop (skip+t.text.length)) ts
    return gap ++ more

abbrev Mark := Nat × Nat × Nat

structure Details where
  comments : List Span
  dos : List Span
  immutables : List Span := []
  scopeMarks : List Mark := []
  auto : List Mark := []
  muts : List Mark := []
  ro : List Mark := []
  deriving DecidableEq

theorem gapStep (p : Nat) (src : Bytes) (t : Token) (ts : Tokens)
    (real : t.text ≠ [59]) (ordered : p ≤ t.pos) {out}
    (read : gaps p src (t::ts) = some out) :
    ∃ left right, trivia t.pos (t.pos-p) (src.take (t.pos-p)) = some left ∧
      gaps (finish t) (src.drop (t.pos-p+t.text.length)) ts = some right ∧ out = left ++ right := by
  simp [gaps,real,ordered,guard,Option.bind_eq_some_iff] at read
  obtain ⟨left,hl,right,hr,eq⟩ := read
  exact ⟨left,right,hl,hr,eq.symm⟩

-- Gaps have their own grammar. In particular, semicolons from newlines
-- have no physical width to skip. The trivia budget comes from byte count.
theorem blockDecreases {n cs rest} (h : blockTail n cs = some rest) :
    rest.length < cs.length := by
  fun_induction blockTail n cs <;> simp_all <;> omega

theorem commentDecreases {cs rest} (h : commentTail cs = some rest) :
    rest.length < cs.length := by
  fun_cases commentTail cs
  · simp [commentTail] at h
    subst rest
    simp only [List.length_drop,List.length_cons]; omega
  · simp [commentTail] at h
    subst rest
    exact Nat.lt_of_le_of_lt (List.dropWhile_suffix _).length_le (by simp; omega)
  · have := blockDecreases h
    simp only [List.length_cons]; omega
  · simp_all [commentTail]

inductive TriviaBytes (hi : Nat) : Bytes → List Span → Prop where
  | done : TriviaBytes hi [] []
  | blank : gapSpace c cs = true → TriviaBytes hi cs out → TriviaBytes hi (c::cs) out
  | note : gapSpace c cs = false → commentTail (c::cs) = some rest → TriviaBytes hi rest out →
      TriviaBytes hi (c::cs) ((hi-(cs.length+1),hi-rest.length)::out)

theorem triviaExact {hi fuel cs out} (fit : cs.length ≤ fuel) :
    trivia hi fuel cs = some out ↔ TriviaBytes hi cs out := by
  induction fuel generalizing cs out with
  | zero =>
    have eq : cs = [] := by simpa using fit
    subst cs
    simp only [trivia,Option.some.injEq]
    exact ⟨fun e => e ▸ .done, fun h => by cases h; rfl⟩
  | succ fuel ih =>
    cases cs with
    | nil =>
      simp only [trivia,Option.some.injEq]
      exact ⟨fun e => e ▸ .done, fun h => by cases h; rfl⟩
    | cons c cs =>
      simp only [List.length_cons] at fit
      cases ws : gapSpace c cs with
      | true =>
        simp only [trivia,ws,ite_true]
        constructor
        · intro h
          exact .blank ws ((ih (by omega)).mp (by simpa using h))
        · intro h
          cases h with
          | blank _ t => simpa using (ih (by omega)).mpr t
          | note no _ _ => simp [ws] at no
      | false =>
        simp only [trivia,ws,Bool.false_eq_true,ite_false,bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
        constructor
        · rintro ⟨rest,read,tail,more,rfl⟩
          have shrink := commentDecreases read
          exact .note ws read ((ih (by simp at shrink; omega)).mp more)
        · intro h
          cases h with
          | blank yes _ => simp [ws] at yes
          | note _ read t =>
            have shrink := commentDecreases read
            exact ⟨_,read,_,(ih (by simp at shrink; omega)).mpr t,rfl⟩

inductive TokenGaps : Nat → Bytes → Tokens → List Span → Prop where
  | last : TriviaBytes (pos+src.length) src out → TokenGaps pos src [] out
  | semi : t.text = [59] → TokenGaps pos src ts out → TokenGaps pos src (t::ts) out
  | next : t.text ≠ [59] → pos ≤ t.pos →
      TriviaBytes t.pos (src.take (t.pos-pos)) left →
      TokenGaps (finish t) (src.drop (t.pos-pos+t.text.length)) ts right →
      TokenGaps pos src (t::ts) (left++right)

theorem gapsExact {pos src ts out} : gaps pos src ts = some out ↔ TokenGaps pos src ts out := by
  induction ts generalizing pos src out with
  | nil =>
    rw [gaps,triviaExact (Nat.le_refl _)]
    exact ⟨.last,fun h => by cases h; assumption⟩
  | cons t ts ih =>
    constructor
    · intro h
      by_cases semi : t.text = [59]
      · exact .semi semi (ih.mp (by simpa [gaps,semi] using h))
      have ord : pos ≤ t.pos := by
        apply Classical.byContradiction
        intro no
        simp [gaps,semi,guard,no,failure] at h
      obtain ⟨l,r,hl,hr,rfl⟩ := gapStep pos src t ts semi ord h
      exact .next semi ord ((triviaExact (by simp; omega)).mp hl) (ih.mp hr)
    · intro h
      cases h with
      | semi yes more => simpa [gaps,yes] using ih.mpr more
      | next no ord left more =>
        have a := (triviaExact (fuel := t.pos-pos) (by simp; omega)).mpr left
        simp [gaps,no,ord,guard,a,ih.mpr more]



inductive MarkKind where
  | immutable | scoped | automatic | mutableParam | readOnlyParam | other

-- Attributes extend the AST row to the left. Storage still begins
-- at the first declared name, as does the parser's separator record.
def storageStart (r : ThorIndexFrontend.Row) :=
  (((r.wire.groups.lookup "names").bind List.head?).map Prod.fst).getD r.span.1

def markKind (text : Bytes) (replacement : String) : MarkKind :=
  if text == word ">" && replacement == "=" then .immutable
  else if text == word "~" && replacement == "" then .scoped
  else if text == word ":>" && replacement == ":=" then .automatic
  else if text == word "#mut" && replacement == "" then .mutableParam
  else if text == word "#ro" && replacement == "" then .readOnlyParam
  else .other

def recordMark (p : Packet) (ts : Tokens) (lo hi : Nat) (d : Details) :
    MarkKind → Option Details
  | .immutable => do
    let (a,_,_) ← p.separators.find? (fun s => s.2 == (lo,hi))
    let row ← p.input.raw.find? (fun n => n.kind == "Declaration" && storageStart n == a)
    return {d with immutables := (storageStart row,row.span.2)::d.immutables}
  | .scoped => do
    let row ← p.input.raw.reverse.find? fun n => n.kind == "Declaration" &&
      n.span.1 < lo && hi < n.span.2
    let names := (row.wire.groups.lookup "names").getD []
    let owner ← names.reverse.find? (fun name => name.2 ≤ lo)
    return {d with scopeMarks := (owner.1,lo,hi)::d.scopeMarks}
  | .automatic => do
    let row ← p.input.raw.reverse.find? fun n => n.kind == "Field" &&
      n.span.1 < lo && hi < n.span.2
    return {d with auto := (row.span.1,lo,hi)::d.auto}
  | .mutableParam => do
    let t ← ts.find? (fun t => hi ≤ t.pos)
    return {d with muts := (t.pos,lo,hi)::d.muts}
  | .readOnlyParam => do
    let t ← ts.find? (fun t => hi ≤ t.pos)
    return {d with ro := (t.pos,lo,hi)::d.ro}
  | .other => some d

def recordEdit (raw : Bytes) (p : Packet) (ts : Tokens) (d : Details) (e : ThorFrontParse.Edit) :=
  recordMark p ts e.1 e.2.1 d (markKind (field raw (e.1,e.2.1)) e.2.2)

def initialDetails (ts : Tokens) (docs : List Span) : Details :=
  {comments := docs, dos := (ts.filter (fun t => t.text == word "do")).map extent}

def finishDetails (d : Details) : Details :=
  {d with
    immutables := d.immutables.reverse, scopeMarks := d.scopeMarks.reverse,
    auto := d.auto.reverse, muts := d.muts.reverse, ro := d.ro.reverse}

-- A rich token hides its field and width expressions from the outer scan.
-- Each interpolation contributes its own immediate fields exactly once,
-- including interpolations inside a field. Re-scan only their byte windows.
def embeddedFields (raw : Bytes) (p : Packet) : Option (List Span) := do
  let strings := p.input.features.filter (fun f => f.tag == "Interpolation")
  let parts ← strings.mapM fun f => ThorFrontLex.pieces ⟨field raw f.span,f.span.1⟩
  return parts.flatten

abbrev Events := Tokens × List Span

def fieldEvents (raw : Bytes) : List Span → Option Events
  | [] => some ([],[])
  | s::ss => do
    let content := field raw s
    let ts ← ThorFrontLex.scan content s.1
    let ds ← gaps s.1 content ts
    let (more,rest) ← fieldEvents raw ss
    return (ts ++ more,ds ++ rest)

inductive FieldEvents (raw : Bytes) : List Span → Events → Prop where
  | done : FieldEvents raw [] ([],[])
  | more {s : Span} : Lexical (field raw s) s.1 [] [] .code ts →
      TokenGaps s.1 (field raw s) ts ds → FieldEvents raw ss (es,docs) →
      FieldEvents raw (s::ss) (ts ++ es,ds ++ docs)

theorem embeddedExact {raw ss e} :
    fieldEvents raw ss = some e ↔ FieldEvents raw ss e := by
  induction ss generalizing e with
  | nil =>
    simp only [fieldEvents,Option.some.injEq]
    exact ⟨fun h => h ▸ .done,fun h => by cases h; rfl⟩
  | cons s ss ih =>
    simp only [fieldEvents,bind,Option.bind_eq_some_iff,scanExact,gapsExact,ih,pure]
    constructor
    · rintro ⟨_,lexed,_,docs,⟨_,_⟩,tail,h⟩
      cases Option.some.inj h
      exact .more lexed docs tail
    · intro h
      cases h with
      | more a b c => exact ⟨_,a,_,b,_,c,rfl⟩

def mergeStreams (ts : Tokens) (docs : List Span) (inside : Events) : Events :=
  if inside.1.isEmpty && inside.2.isEmpty then (ts,docs) else
    ((ts ++ inside.1).mergeSort (fun l r => l.pos ≤ r.pos),
     (docs ++ inside.2).mergeSort (fun l r => l.1 ≤ r.1))

-- Preserve comments preceding build tags, independently of trivia after them.
def prefixDocs (raw : Bytes) :=
  gaps (bomWidth raw) ((raw.drop (bomWidth raw)).take (initialOffset raw - bomWidth raw)) []

def PrefixDocs (raw : Bytes) (docs : List Span) :=
  TokenGaps (bomWidth raw) ((raw.drop (bomWidth raw)).take (initialOffset raw - bomWidth raw)) [] docs

theorem prefixDocsExact {raw docs} : prefixDocs raw = some docs ↔ PrefixDocs raw docs := gapsExact

def details (raw : Bytes) (p : Packet) : Option Details := do
  let start := fileStart raw
  let ts ← ThorFrontLex.scan (raw.drop start) start
  let first ← prefixDocs raw
  let docs ← gaps start (raw.drop start) ts
  let spans ← embeddedFields raw p
  let inside ← fieldEvents raw spans
  let (ts,docs) := mergeStreams ts (first ++ docs) inside
  let d ← p.edits.foldlM (recordEdit raw p ts) (initialDetails ts docs)
  return finishDetails d

-- The chosen row or token must be the first eligible one in traversal
-- order, even when several ancestors have the required kind.
def Earliest {α} (xs : List α) (pred : α → Bool) (x : α) :=
  pred x = true ∧ ∃ before after, xs = before ++ x::after ∧ ∀ t ∈ before, (!pred t) = true

def Marked (p : Packet) (ts : Tokens) (lo hi : Nat) (d out : Details) : MarkKind → Prop
  | .immutable => ∃ sep, Earliest p.separators (fun s => s.2 == (lo,hi)) sep ∧
      ∃ row, Earliest p.input.raw (fun n => n.kind == "Declaration" && storageStart n == sep.1) row ∧
        {d with immutables := (storageStart row,row.span.2)::d.immutables} = out
  | .scoped => ∃ row, Earliest p.input.raw.reverse
        (fun n => n.kind == "Declaration" && n.span.1 < lo && hi < n.span.2) row ∧
      ∃ owner, Earliest ((row.wire.groups.lookup "names").getD []).reverse
        (fun name => name.2 ≤ lo) owner ∧
        {d with scopeMarks := (owner.1,lo,hi)::d.scopeMarks} = out
  | .automatic => ∃ row, Earliest p.input.raw.reverse
        (fun n => n.kind == "Field" && n.span.1 < lo && hi < n.span.2) row ∧
      {d with auto := (row.span.1,lo,hi)::d.auto} = out
  | .mutableParam => ∃ t, Earliest ts (fun t => hi ≤ t.pos) t ∧
      {d with muts := (t.pos,lo,hi)::d.muts} = out
  | .readOnlyParam => ∃ t, Earliest ts (fun t => hi ≤ t.pos) t ∧
      {d with ro := (t.pos,lo,hi)::d.ro} = out
  | .other => d = out

theorem markExact {p ts lo hi d k out} :
    recordMark p ts lo hi d k = some out ↔ Marked p ts lo hi d out k := by
  cases k <;> simp only [recordMark,Marked,bind,Option.bind_eq_some_iff,pure,
    Option.some.injEq,List.find?_eq_some_iff_append,Earliest]

inductive MarkSequence (raw : Bytes) (p : Packet) (ts : Tokens) :
    Details → List ThorFrontParse.Edit → Details → Prop where
  | done : MarkSequence raw p ts d [] d
  | step : Marked p ts lo hi d next (markKind (field raw (lo,hi)) replacement) →
      MarkSequence raw p ts next es out → MarkSequence raw p ts d ((lo,hi,replacement)::es) out

theorem marksExact {raw p ts d out} {edits : List ThorFrontParse.Edit} :
    edits.foldlM (recordEdit raw p ts) d = some out ↔ MarkSequence raw p ts d edits out := by
  induction edits generalizing d with
  | nil =>
    simp only [List.foldlM_nil,pure,Option.some.injEq]
    exact ⟨fun e => e ▸ .done,fun h => by cases h; rfl⟩
  | cons e es ih =>
    obtain ⟨lo,hi,replacement⟩ := e
    simp only [List.foldlM_cons,bind,Option.bind_eq_some_iff,recordEdit,markExact,ih]
    exact ⟨fun ⟨_,a,b⟩ => .step a b,fun h => by cases h with | step a b => exact ⟨_,a,b⟩⟩

-- Independent of the executable scan, gap traversal and mark fold.
inductive PositionEvidence (raw : Bytes) (p : Packet) : Details → Prop where
  | mk : fileStart raw = start →
      Lexical (raw.drop start) start [] [] .code ts →
      PrefixDocs raw first → TokenGaps start (raw.drop start) ts docs →
      embeddedFields raw p = some spans → FieldEvents raw spans inside →
      MarkSequence raw p (mergeStreams ts (first ++ docs) inside).1
        (initialDetails (mergeStreams ts (first ++ docs) inside).1 (mergeStreams ts (first ++ docs) inside).2) p.edits d →
      PositionEvidence raw p (finishDetails d)

theorem positionsExact {raw p d} :
    details raw p = some d ↔ PositionEvidence raw p d := by
  simp only [details,bind,Option.bind_eq_some_iff,scanExact,prefixDocsExact,gapsExact,
    embeddedExact,marksExact,pure,Option.some.injEq]
  constructor
  · rintro ⟨ts,a,first,z,docs,b,_,e,_,f,u,c,rfl⟩
    exact .mk rfl a z b e f c
  · intro h
    cases h with
    | mk start a z b e f c =>
      subst_vars
      exact ⟨_,a,_,z,_,b,_,e,_,f,_,c,rfl⟩

-- No caller can supply a separate tokenization or arbitrary syntax rows
-- when asking for these secondary positions.
def detailed (raw : Bytes) : Option (Packet × Details) := do
  let p ← derive raw
  let d ← details raw p
  return (p,d)

theorem detailedOrigin {raw p d} (h : detailed raw = some (p,d)) :
    derive raw = some p ∧ details raw p = some d := by
  simp [detailed,Option.bind_eq_some_iff] at h
  exact h

theorem detailedUnique {raw p d q e} (h : detailed raw = some (p,d))
    (other : detailed raw = some (q,e)) : p = q ∧ d = e :=
  Prod.mk.inj (Option.some.inj (h.symm.trans other))


-- A derivation from the grammar suffices for both the tree and its positions.
theorem detailedFromGrammar {cfg testing raw tags tokens p d}
    (prepared : Prepared cfg testing raw tags (some tokens))
    (file : FileSyntax SourceEntry raw tags.offset tokens p)
    (positions : PositionEvidence raw p d) :
    detailed raw = some (p,d) := by
  have read := syntaxRead (fun {_ _ _} t => regionRead t) prepared file
  simp [detailed,read,positionsExact.mpr positions]

theorem detailedExact {cfg testing raw tags p d}
    (head : FileHeaders cfg testing raw tags) (active : tags.active = true) :
    detailed raw = some (p,d) ↔
      (∃ tokens, Prepared cfg testing raw tags (some tokens) ∧
        FileSyntax LocalRead raw tags.offset tokens p) ∧ PositionEvidence raw p d := by
  constructor
  · intro h
    obtain ⟨read,pos⟩ := detailedOrigin h
    exact ⟨recoverSyntax head active read,positionsExact.mp pos⟩
  · rintro ⟨⟨_,prepared,file⟩,positions⟩
    have read := syntaxRead (fun {_ _ _} t => t) prepared file
    simp [detailed,read,positionsExact.mpr positions]

-- Attributes consume a nonempty prefix whenever at least one is present.
theorem decorationSize {ts attrs rest} (h : Decorations ts attrs rest) :
    rest.length + attrs.length ≤ ts.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] at * <;> omega

-- Recursion into a block must charge every child against the tokens
-- remaining at that child, even after arbitrarily many siblings.
theorem memberBudget {e f : Element} {ts ds b tail} (h : Members e ts ds b tail)
    (lift : ∀ ⦃xs d rest⦄, xs.length ≤ ts.length → e xs d rest → f xs d rest) :
    Members f ts ds b tail := by
  induction h with
  | endBlock b => exact .endBlock b
  | next j start item len _ ih =>
    exact .next j start (lift (Nat.le_refl _) item) len
      (ih (fun {_ _ _} sz a => lift (by simp only [List.length_cons]; omega) a))
  | last start item => exact .last start (lift (Nat.le_refl _) item)

theorem regionBudget {depth ts d rest} (h : Region depth ts d rest)
    {fuel} (enough : ts.length < fuel) : Region fuel ts d rest := by
  induction depth generalizing ts d rest fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Region] at h ⊢
      cases h with
      | fileBinding reg ordinary names decl => exact .fileBinding reg ordinary names decl
      | composed j reg name group proc one => exact .composed j reg name group proc one
      | decl s item _ => exact .decl s item (by simp at enough; omega)
      | signature j reg name group sig fit stop one => exact .signature j reg name group sig fit stop one
      | use s imp => exact .use s imp
      | pick s imp => exact .pick s imp
      | decorated i attrs entry valid =>
        have smaller := decorationSize attrs
        simp only [List.length_cons] at smaller enough
        exact .decorated i attrs (ih entry (by omega)) valid
      | external k a name no body =>
        exact .external k a name no (memberBudget body fun {_ _ _} sz t =>
          ih t (by simp only [List.length_cons] at enough; omega))
      | conditional k a split clean t fit body no =>
        exact .conditional k a split clean t fit (memberBudget body fun {_ _ _} sz x =>
          ih x (by simp only [List.length_cons,List.length_append] at enough; omega)) no

-- A partition supplies a nonempty source piece and a finite syntax
-- derivation. It chooses neither the depth nor the count available to decls.
def Piece (ts : Tokens) (d : Item) (rest : Tokens) :=
  (∃ x xs, ts = x::(xs++rest)) ∧ ∃ n, Region n ts d rest

theorem pieceBudget {ts ds} (pieces : Entries Piece ts ds) :
    Entries SourceEntry ts ds ∧ ds.length ≤ ts.length := by
  constructor
  · exact entriesMap (fun {_ _ _} h =>
      regionBudget h.2.choose_spec (Nat.lt_succ_self _)) pieces
  · apply entriesFit _ pieces
    rintro ts d rest ⟨⟨x,xs,rfl⟩,_⟩
    simp
    omega

-- The same syntax witness suffices for the projected file in either
-- dialect and its full, unprojected source locations.
theorem fileFromPieces {cfg testing raw tags kw pkg semi ts ds name forced projected info}
    (bytes : raw.all (fun c => c < 256) = true)
    (prep : Prepared cfg testing raw tags (some (kw::pkg::semi::ts)))
    (key : txt kw = "package") (valid : isName pkg = true) (sep : txt semi = ";")
    (pieces : Entries Piece ts ds)
    (mode : Dialect name forced (exportTree raw (fileTree raw tags.offset kw pkg ds)) projected)
    (positions : PositionEvidence raw (exportTree raw (fileTree raw tags.offset kw pkg ds)) info) :
    selectedFile cfg testing forced name raw = some (tags,some projected) ∧
      detailed raw = some (exportTree raw (fileTree raw tags.offset kw pkg ds),info) := by
  obtain ⟨items,budget⟩ := pieceBudget pieces
  have file := FileSyntax.packageFile (raw := raw) (offset := tags.offset)
    bytes key valid sep items budget
  exact ⟨selectionFromGrammar (.active prep file mode),detailedFromGrammar prep file positions⟩

-- This is the shared syntax accepted by the model, not a claim that
-- every Odin program lies in that subset. Test declarations locally,
-- before documentation, parent numbering, or metadata collection.
open ThorIndexFrontend (Row)

def sharedRow (r : Row) : Bool :=
  !["OrPanic","CaseComparison"].contains r.kind && !["++","**","**="].contains r.op

def sharedKey (k : String) : Bool := !["wildcard","selection"].contains k

def ordinaryRow (raw : Bytes) (literal : Bool) (r : Row) : Prop :=
  sharedRow r = true ∧
  ¬ (r.kind = "Return" ∧ r.wire.groups.lookup "values" = some [r.span]) ∧
  ¬ ((r.kind = "Procedure" ∨ (r.kind = "ProcedureType" ∧ literal = false)) ∧
    (raw.drop r.span.1).take 2 = word "fn")

mutual
def Shared (raw : Bytes) (literal : Bool) : Tree → Prop
  | .node r cs tags info =>
    ordinaryRow raw literal r ∧ tags = [] ∧ info.edits = [] ∧
    (info.attributes.all fun a => sharedKey a.1) = true ∧ SharedList raw (r.kind == "Procedure") cs
def SharedList (raw : Bytes) (literal : Bool) : List Tree → Prop
  | [] => True
  | x::xs => Shared raw literal x ∧ SharedList raw literal xs
end

def sharedOutput (m : Metadata) (rs : Wire) : Prop :=
  m.features = [] ∧ m.edits = [] ∧ (m.extras.all fun e => sharedKey e.2.1) = true ∧
    rs.all sharedRow = true

theorem localShared (raw : Bytes) (lit : Bool) (r : Row) :
    ordinaryRow raw lit r ↔ sharedRow r = true ∧ (annotations raw r lit).1 = [] ∧
      (annotations raw r lit).2 = [] := by
  unfold annotations ordinaryRow
  split
  · simp_all
  · split <;> simp_all

theorem sharedAppend (raw : Bytes) (lit f : Bool) (x : Tree) (xs : List Tree) (i p : Nat) :
    sharedOutput (childMarks raw lit f (x::xs)) (forest (x::xs) i p) ↔
    sharedOutput (marks raw lit f x) (emit x i (some p)) ∧
      sharedOutput (childMarks raw lit f xs) (forest xs (i+(emit x i (some p)).length) p) := by
  simp only [sharedOutput, childMarks, forest, List.append_eq_nil_iff, List.all_append, Bool.and_eq_true, and_assoc, and_left_comm, and_comm]

theorem sortedEmpty (xs : List ThorFrontOverlay.Feature) (flag : Bool) :
    (if flag then xs else xs.mergeSort (fun a b => a.span.2 ≤ b.span.2)) = [] ↔ xs = [] := by
  cases flag <;> simp [← List.length_eq_zero_iff]

theorem allowedKeys (r : Row) (f : Bool) (info : ThorFrontParse.Details) :
    (((if r.kind == "ForeignBlock" then ("calling_convention","c")::info.attributes
      else if f && r.kind == "ProcedureType" && (info.attributes.lookup "calling_convention").isNone
        then ("calling_convention","foreign")::info.attributes
      else info.attributes).map fun a => (r.span,a)).all fun e => sharedKey e.2.1) =
      info.attributes.all (fun a => sharedKey a.1) := by
  split
  · simp only [List.map_cons,List.all_cons,List.all_map]; rfl
  · split <;> simp only [List.map_cons,List.all_cons,List.all_map] <;> rfl

mutual
theorem sharedTreeExact (raw : Bytes) (lit f : Bool) (t : Tree) (i : Nat) (up : Option Nat) :
    sharedOutput (marks raw lit f t) (emit t i up) ↔ Shared raw lit t := by
  cases t with
  | node r cs tags info =>
    rw [Shared,localShared,← sharedForestExact raw (r.kind == "Procedure") (f || r.kind == "ForeignBlock") cs (i+1) i]
    have root : sharedRow {r with parent := up} = sharedRow r := rfl
    simp only [sharedOutput, marks, emit, List.append_eq_nil_iff, sortedEmpty, List.all_append,
      List.all_cons, allowedKeys, root]
    simp only [Bool.and_eq_true, and_assoc, and_left_comm, and_comm]

theorem sharedForestExact (raw : Bytes) (lit f : Bool) (cs : List Tree) (i p : Nat) :
    sharedOutput (childMarks raw lit f cs) (forest cs i p) ↔ SharedList raw lit cs := by
  cases cs with
  | nil => simp [childMarks,forest,sharedOutput,SharedList]
  | cons c cs =>
    rw [sharedAppend,SharedList,sharedTreeExact raw lit f c i (some p),
      sharedForestExact raw lit f cs _ p]
end

theorem commonExact (raw : Bytes) (t : Tree) :
    common (exportTree raw t) = true ↔ Shared raw false t := by
  rw [← sharedTreeExact raw false false t 0 none]
  simp only [common,exportTree,sharedOutput,sharedKey,List.isEmpty_iff,
    Bool.and_eq_true,and_assoc]
  rfl

theorem sharedConcat (raw : Bytes) (lit : Bool) (xs ys : List Tree) :
    SharedList raw lit (xs ++ ys) ↔ SharedList raw lit xs ∧ SharedList raw lit ys := by
  induction xs <;> simp [SharedList, *,and_assoc]

theorem sharedDocs (raw : Bytes) (lit : Bool) (lo hi : Nat) (trailing : Bool) :
    SharedList raw lit (docsAt raw lo hi trailing) := by
  simp only [docsAt]
  cases docGroup trailing hi (hi-lo+1) ((raw.drop lo).take (hi-lo)) (trailing || lo == 0 || lo == bomWidth raw) none
  · simp [SharedList]
  · simp [build,SharedList,Shared,ordinaryRow,sharedRow]

mutual
theorem sharedDocument (raw : Bytes) (lit : Bool) (lo hi : Nat) (t : Tree) :
    Shared raw lit (withDocs raw lo hi t) ↔ Shared raw lit t := by
  cases t with
  | node r cs tags info =>
    rw [withDocs,Shared,Shared,sharedConcat,sharedConcat,sharedDocuments]
    split <;> split <;> simp only [sharedDocs,SharedList,and_true,true_and]
theorem sharedDocuments (raw : Bytes) (lit : Bool) (lo hi : Nat) (cs : List Tree) :
    SharedList raw lit (documented raw lo hi cs) ↔ SharedList raw lit cs := by
  cases cs with
  | nil => rfl
  | cons t cs => rw [documented,SharedList,SharedList,sharedDocument,sharedDocuments]
end

theorem fileCommon {raw : Bytes} {offset : Nat} {kw pkg : Token} {ds : List Item} :
    common (exportTree raw (fileTree raw offset kw pkg ds)) = true ↔
    ∀ d ∈ ds, Shared raw false d.tree := by
  rw [commonExact]
  unfold fileTree build
  rw [Shared,sharedConcat,sharedDocuments]
  have fields : SharedList raw false (ds.map Item.tree) ↔ ∀ d ∈ ds, Shared raw false d.tree := by
    induction ds <;> simp [SharedList, *]
  simp [sharedDocs,fields,ordinaryRow,sharedRow]

-- A single scan supplies both the declaration stream and the original
-- token positions. The shared subset has no edits to attach.
theorem sharedFileFromSource {cfg testing raw tags scanned ops kw pkg semi ts ds name forced docs}
    (bytes : raw.all (fun c => c < 256) = true)
    (headers : FileHeaders cfg testing raw tags) (active : tags.active = true)
    (lexed : Lexical (raw.drop tags.offset) tags.offset [] [] .code scanned)
    (groups : Grouped scanned ops) (lines : Lines raw 0 ops (kw::pkg::semi::ts))
    (key : txt kw = "package") (valid : isName pkg = true) (sep : txt semi = ";")
    (pieces : Entries Piece ts ds)
    (shared : ∀ d ∈ ds, Shared raw false d.tree)
    (preDocs : PrefixDocs raw first) (gaps : TokenGaps tags.offset (raw.drop tags.offset) scanned docs) :
    let p := exportTree raw (fileTree raw tags.offset kw pkg ds)
    selectedFile cfg testing forced name raw =
      some (tags,some (if thorMode name forced then p else {p with separators := []})) ∧
    detailed raw = some (p,finishDetails (initialDetails scanned (first ++ docs))) := by
  let p := exportTree raw (fileTree raw tags.offset kw pkg ds)
  have eligible : common p = true := fileCommon.mpr shared
  have mode : Dialect name forced p (if thorMode name forced then p else {p with separators := []}) := by
    cases e : thorMode name forced
    · exact .odin e eligible
    · exact .thor e
  have noEdits : p.edits = [] := by
    simp only [common,Bool.and_eq_true,List.isEmpty_iff] at eligible
    exact eligible.1.1.2
  have pre := fileSpan headers
  have pos : PositionEvidence raw p (finishDetails (initialDetails scanned (first ++ docs))) := by
    have empty : p.input.features = [] := by
      simp only [common,Bool.and_eq_true,List.isEmpty_iff] at eligible
      exact eligible.1.1.1
    have fields : embeddedFields raw p = some [] := by simp [embeddedFields,empty]
    refine .mk (fileOffset pre).1 lexed preDocs gaps fields .done ?_
    rw [noEdits]
    exact .done
  exact fileFromPieces bytes (.keep headers active lexed groups lines) key valid sep pieces mode pos

end ThorFrontGrammar
