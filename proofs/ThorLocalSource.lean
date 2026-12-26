import ThorFrontGrammar

/- Local declaration syntax, independent of the declaration reader. All
   fragments describe just the tokens they own. The rules below introduce
   lookahead, recursive depth and the surrounding statement context. -/
namespace ThorLocalSource
open ThorFrontParser (rank)
open ThorInput ThorFrontGrammar ThorFrontParse

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

-- Physical offsets are counted in the original file, including the
-- preamble. A newline may create a virtual semicolon, never a binder.
structure Source (raw : Bytes) (start : Nat) (ts : Tokens) : Prop where
  bytes : raw.all (fun c => c < 256) = true
  header : FilePreamble raw start
  tokens : ∃ scanned ops, Lexical (raw.drop start) start [] [] .code scanned ∧
    Grouped scanned ops ∧ Lines raw 0 ops ts

theorem retained {raw base ts out} (h : Lines raw base ts out) : out.Sublist ts := by
  induction h with
  | nil => exact .slnil
  | keep _ _ ih => exact .cons_cons _ ih
  | drop _ _ ih => exact .cons _ ih

def Located (raw : Bytes) (t : Token) : Prop :=
  finish t ≤ raw.length ∧ (raw.drop t.pos).take t.text.length = t.text

theorem locations {raw start ts} (src : Source raw start ts) {t : Token}
    (mem : t ∈ ts) (real : t.text ≠ [59]) : Located raw t := by
  obtain ⟨scanned,ops,lex,g,l⟩ := src.tokens
  have m := (retained l).subset mem
  rw [← groupRead g] at m
  obtain ⟨_,bound⟩ := fileOffset src.header
  obtain ⟨pre,post,rfl,pos⟩ := afterHeader bound (lexicalTotal lex) m real
  simp [Located,finish,pos,List.append_assoc]

inductive Name where
  | plain (x : Token) (valid : (isName x || txt x == "_") = true)
  | marked (x : Token) (offset : Nat) (valid : isName x = true)

def Name.id : Name → Token
  | .plain x _ | .marked x .. => x

def Name.marks : Name → List Nat
  | .plain .. => []
  | .marked _ j _ => [j]

inductive Group where
  | last (x : Name) (colon : Nat)
  | more (x : Name) (comma : Nat) (rest : Group)

def Group.first : Group → Token
  | .last n _ | .more n .. => n.id

def Group.others : Group → Tokens
  | .last .. => []
  | .more _ _ g => g.first :: g.others

def Group.marks : Group → List Nat
  | .last n _ => n.marks
  | .more n _ g => n.marks ++ g.marks

def nameTokens (n : Name) (sep : Token) :=
  n.id :: (n.marks.map (tok "~") ++ [sep])

def Group.tokens : Group → Tokens
  | .last n i => nameTokens n (tok ":" i)
  | .more n i g => nameTokens n (tok "," i) ++ g.tokens

theorem names (g : Group) : Names g.tokens (g.first :: g.others) g.marks := by
  induction g with
  | last n i =>
    cases n with
    | plain _ h => exact .one _ i h
    | marked _ j h => exact .owner _ j i h
  | more n i _ ih =>
    cases n with
    | plain _ h => exact .many _ i h ih
    | marked _ j h => exact .owners _ j i h ih

theorem groupStart (g : Group) : ∃ y ys, g.tokens = g.first :: y :: ys := by
  cases g with
  | last n i | more n i _ => cases n <;> exact ⟨_,_,rfl⟩

theorem groupMembers (g : Group) {t} (h : t ∈ g.first :: g.others) :
    t ∈ g.tokens ∧ (isName t || txt t == "_") = true := by
  induction g with
  | last n i =>
    cases n <;> simp_all [Group.first,Group.others,Group.tokens,nameTokens,Name.id]
  | more n i g ih =>
    rcases List.mem_cons.mp h with rfl|later
    · cases n <;> simp_all [Group.first,Group.tokens,nameTokens,Name.id]
    · obtain ⟨m,v⟩ := ih later
      exact ⟨List.mem_append_right _ m,v⟩

theorem groupMarks (g : Group) {i} (h : i ∈ g.marks) : tok "~" i ∈ g.tokens := by
  induction g with
  | last n j => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  | more n j g ih =>
    rcases List.mem_append.mp h with own | later
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem own)))
    · exact List.mem_append_right _ (ih later)

theorem letter {x : Token} (ok : (isName x || txt x == "_") = true)
    {cs : Bytes} (bad : (ThorFrontLex.name cs || (ThorFrontLex.decode cs).getD "" == "_") = false) :
    x.text ≠ cs := by
  intro h
  simp only [isName,txt,h] at ok
  simp only [Bool.or_eq_false_iff] at bad
  simp [bad] at ok

-- The syntax of a child is compositional. A well-formed fragment can be
-- followed by any delimiter admitted by its context. Neither a parser
-- result nor the enclosing declaration's tree is an input.
inductive Halt (lo : Nat) : Tokens → Prop where
  | eof : Halt lo []
  | before : PostEnd t → rank {} (txt t) < lo → Halt lo (t::tail)

theorem haltPost {lo ts} (h : Halt lo ts) (p e v) : Post p e {} v ts v ts := by
  cases h with
  | eof => exact .done
  | before endAt _ => exact .stop endAt

theorem haltOps {lo ts} (h : Halt lo ts) (e v) : Operators e {} lo v ts v ts := by
  cases h with
  | eof => exact .done
  | before _ r => exact .stop r

def EndPos (ts : Tokens) (pos : Nat) : Prop :=
  ∃ y, ts.getLast? = some y ∧ y.text ≠ [59] ∧ finish y = pos

structure Aligned (ts : Tokens) (v : Tree) : Prop where
  left : ∃ x, ts.head? = some x ∧ x.text ≠ [59] ∧ x.pos = v.span.1
  right : EndPos ts v.span.2

theorem EndPos.prepend {ts pos} (e : EndPos ts pos) (pre : Tokens) :
    EndPos (pre ++ ts) pos := by
  obtain ⟨y,eq,h,p⟩ := e
  exact ⟨y,by rw [List.getLast?_append,eq]; rfl,h,p⟩

theorem scalarSpan {x v} (value : Scalar x v) : v.span = extent x ∧ x.text ≠ [59] := by
  cases value with
  | ref h => exact ⟨rfl,letter (by simp [h]) (by decide)⟩
  | lit _ _ _ n =>
    refine ⟨rfl,?_⟩
    intro h
    rw [h,show ThorFrontLex.number [59] = none by decide] at n
    contradiction
  | quoted _ _ _ _ q =>
    refine ⟨rfl,?_⟩
    intro h
    simp [h] at q

theorem scalarBounds {x v} (value : Scalar x v) : Aligned [x] v := by
  obtain ⟨s,h⟩ := scalarSpan value
  exact ⟨⟨x,rfl,h,by rw [s]; rfl⟩,x,rfl,h,by rw [s]; rfl⟩

theorem callBounds {f v} (s : Scalar f v) (args ts i) :
    Aligned (f::(ts ++ [tok ")" i])) (invoked v args i) := by
  have e : (invoked v args i).span = (f.pos,i+1) := by cases s <;> rfl
  exact ⟨⟨f,rfl,(scalarSpan s).2,by rw [e]⟩,
    EndPos.prepend (ts := [tok ")" i]) (by rw [e]; exact ⟨_,rfl,(fun bad => nomatch bad),rfl⟩) (f::ts)⟩

structure Expression (p : Extensions) (lo : Nat) (ts : Tokens) (v : Tree) : Prop where
  present : ts ≠ []
  bounds : Aligned ts v
  syntaxAt : ∀ {rest d}, Halt lo rest → cost ts ≤ d → TermWith p d {} lo (ts ++ rest) v rest

theorem atom {p lo x v} (simple : Simple x) (no : txt x ≠ "set") (value : Scalar x v) :
    Expression p lo [x] v := by
  refine ⟨by simp,scalarBounds value,?_⟩
  intro rest d stop enough
  have pos := weightPositive x
  simp only [costCons] at enough
  cases d with
  | zero => omega
  | succ d => exact ⟨_,_,_,_,.scalar simple no value,haltPost stop _ _ _,haltOps stop _ _⟩

theorem parens {p lo ts v} (i j) (inner : Expression p 1 ts v) :
    Expression p lo (tok "(" i :: (ts ++ [tok ")" j]))
      (build "Paren" (i,j+1) [v] [("expr",v.span)]) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,
    EndPos.prepend (ts := [tok ")" j]) ⟨_,rfl,(fun bad => nomatch bad),rfl⟩ (tok "(" i::ts)⟩,?_⟩
  intro rest d stop enough
  have pos := weightPositive (tok "(" i)
  simp only [costCons,costAppend] at enough
  cases d with
  | zero => omega
  | succ d =>
    simp only [List.cons_append,List.append_assoc]
    exact ⟨_,_,_,_,.primary (.group i j (inner.syntaxAt
      (.before (by constructor <;> simp only [txt,tok] <;> decide) (by simp only [txt,tok]; decide)) (by omega))),
      haltPost stop _ _ _,haltOps stop _ _⟩

theorem negative {p lo ts v} (i) (inner : Expression p 8 ts v)
    (tight : lo ≤ 8) : Expression p lo (tok "-" i :: ts) (unary (tok "-" i) v) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,inner.bounds.right.prepend [tok "-" i]⟩,?_⟩
  intro rest d stop enough
  have ending : Halt 8 rest := by
    cases stop with
    | eof => exact .eof
    | before h r => exact .before h (by omega)
  have pos := weightPositive (tok "-" i)
  simp only [costCons] at enough
  cases d with
  | zero => omega
  | succ d =>
    exact ⟨_,_,_,_,.primary (.negate i (inner.syntaxAt ending (by omega))),
      haltPost stop _ _ _,haltOps stop _ _⟩

-- Nonempty arguments and index expressions still terminate inside the
-- initializer. The comma after a closed call belongs to the outer list.
theorem noArgs {p lo f v} (i j) (simple : Simple f) (no : txt f ≠ "set") (value : Scalar f v) :
    Expression p lo [f,tok "(" i,tok ")" j] (invoked v [] j) := by
  refine ⟨by simp,callBounds value [] [tok "(" i] j,?_⟩
  intro rest d stop enough
  have pos := weightPositive f
  simp only [costCons] at enough
  cases d with
  | zero => omega
  | succ d =>
    exact ⟨_,_,_,_,.scalar simple no value,
      .call i (.empty j rest) (by simp) (haltPost stop _ _ _),haltOps stop _ _⟩

theorem argument {p lo f v t ts x} (i j) (simple : Simple f) (no : txt f ≠ "set")
    (value : Scalar f v) (start : t.text ≠ word ")") (spread : t.text ≠ word "..")
    (arg : Expression p 1 (t::ts) x) :
    Expression p lo (f :: tok "(" i :: t :: (ts ++ [tok ")" j])) (invoked v [x] j) := by
  refine ⟨by simp,callBounds value [x] (tok "(" i::t::ts) j,?_⟩
  intro rest d stop enough
  have pos := weightPositive f
  simp only [costCons,costAppend] at enough
  cases d with
  | zero => omega
  | succ d =>
    simp only [List.cons_append,List.append_assoc]
    have endAt : Halt 1 (tok ")" j::rest) :=
      .before (by constructor <;> simp only [txt,tok] <;> decide) (by simp only [txt,tok]; decide)
    exact ⟨_,_,_,_,.scalar simple no value,
      .call i (.last start spread (arg.syntaxAt endAt (by rw [costCons]; omega))) (by simp; omega)
        (haltPost stop _ _ _),haltOps stop _ _⟩

theorem subscript {p lo f v t ts x} (i j) (simple : Simple f) (no : txt f ≠ "set")
    (value : Scalar f v) (start : t.text ≠ word ":") (idx : Expression p 1 (t::ts) x) :
    Expression p lo (f :: tok "[" i :: t :: (ts ++ [tok "]" j])) (indexed v x j) := by
  refine ⟨by simp,⟨⟨f,rfl,(scalarSpan value).2,by change f.pos = v.span.1; rw [(scalarSpan value).1]; rfl⟩,
    EndPos.prepend (ts := [tok "]" j]) ⟨_,rfl,(fun bad => nomatch bad),rfl⟩ (f::tok "[" i::t::ts)⟩,?_⟩
  intro rest d stop enough
  have pos := weightPositive f
  simp only [costCons,costAppend] at enough
  cases d with
  | zero => omega
  | succ d =>
    simp only [List.cons_append,List.append_assoc]
    have endAt : Halt 1 (tok "]" j::rest) :=
      .before (by constructor <;> simp only [txt,tok] <;> decide) (by simp only [txt,tok]; decide)
    exact ⟨_,_,_,_,.scalar simple no value,
      .index i start (idx.syntaxAt endAt (by rw [costCons]; omega)) (by simp; omega)
        (haltPost stop _ _ _),haltOps stop _ _⟩

theorem operation {p lo t x op ts y} (simple : Simple t) (no : txt t ≠ "set")
    (value : Scalar t x) (endAt : PostEnd op) (priority : lo ≤ rank {} (txt op))
    (ternary : ["?","if","when"].contains (txt op) = false)
    (alt : txt op ≠ "or_else") (member : memberOp (txt op) = false)
    (tight : lo ≤ rightMin (txt op) (rank {} (txt op)))
    (rhs : Expression p (rightMin (txt op) (rank {} (txt op))) ts y) :
    Expression p lo (t::op::ts) (binary (txt op) x y) := by
  refine ⟨by simp,by
    unfold binary
    split <;> exact ⟨⟨t,rfl,(scalarSpan value).2,by change t.pos = x.span.1; rw [(scalarSpan value).1]; rfl⟩,
      rhs.bounds.right.prepend [t,op]⟩,?_⟩
  intro rest d stop enough
  have inner : Halt (rightMin (txt op) (rank {} (txt op))) rest := by
    cases stop with
    | eof => exact .eof
    | before h r => exact .before h (by omega)
  have pos := weightPositive t
  simp only [costCons] at enough
  cases d with
  | zero => omega
  | succ d =>
    exact ⟨_,_,_,_,.scalar simple no value,.stop endAt,
      .binaryOp priority ternary alt member (rhs.syntaxAt inner (by omega)) (by simp) (haltOps stop _ _)⟩

-- Type fragments include their own starting-token restrictions. A type
-- preceding either initializer operator uses exactly the same rule as
-- one ending at a statement or nested type delimiter.
structure TypeEnd (t : Token) : Prop where
  dot : t.text ≠ word "."
  paren : t.text ≠ word "("
  slash : t.text ≠ word "/"

structure TypeForm (ts : Tokens) (v : Tree) : Prop where
  present : ts ≠ []
  bounds : Aligned ts v
  start : ∀ rest, starts ":" (ts ++ rest) = false ∧ starts "=" (ts ++ rest) = false ∧
    starts ">" (ts ++ rest) = false
  syntaxAt : ∀ {t tail}, TypeEnd t → ∃ d, d ≤ ts.length ∧
    ThorFrontGrammar.Ty d (ts ++ t::tail) v (t::tail)

theorem typeAtom {t} (h : ThorFrontGrammar.TypeName t) : TypeForm [t] (nameTree t) := by
  refine ⟨by simp,scalarBounds (.ref h.valid),?_,?_⟩
  · intro rest
    have first := h.valid
    have colon : t.text ≠ word ":" := letter (by simp [first]) (by decide)
    simp [starts,colon,h.ordinary.1,h.ordinary.2.1]
  · intro u tail stop
    exact ⟨1,by simp,.name h stop.dot stop.paren⟩

theorem pointer {ts v} (i) (base : TypeForm ts v) :
    TypeForm (tok "^" i::ts) (build "PointerType" (i,v.span.2) [v] [("elem",v.span)]) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,
    base.bounds.right.prepend [tok "^" i]⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro t tail stop
  obtain ⟨d,len,body⟩ := base.syntaxAt (tail := tail) stop
  exact ⟨d+1,Nat.succ_le_succ len,.pointer i body⟩

theorem slice {ts v} (i j) (base : TypeForm ts v) :
    TypeForm (tok "[" i::tok "]" j::ts) (arrayNode i none v) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,
    base.bounds.right.prepend [tok "[" i,tok "]" j]⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro t tail stop
  obtain ⟨d,len,body⟩ := base.syntaxAt (tail := tail) stop
  exact ⟨d+1,by simp; omega,.slice i j body⟩

theorem mapping {ks k vs v} (i j l) (key : TypeForm ks k) (val : TypeForm vs v) :
    TypeForm (tok "map" i::tok "[" j::(ks ++ tok "]" l::vs))
      (build "MapType" (i,v.span.2) [k,v] [("key",k.span),("value",v.span)]) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,by
    simpa only [List.cons_append,List.append_assoc,List.nil_append,Tree.span,build] using
      val.bounds.right.prepend (tok "map" i::tok "[" j::(ks ++ [tok "]" l]))⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro t tail stop
  have endAt : TypeEnd (tok "]" l) := by constructor <;> simp only [tok] <;> decide
  obtain ⟨a,la,ka⟩ := key.syntaxAt (tail := vs ++ t::tail) endAt
  obtain ⟨b,lb,vb⟩ := val.syntaxAt (tail := tail) stop
  simp only [List.cons_append,List.append_assoc]
  exact ⟨max a b+1,by simp; omega,.map i j l ka vb⟩

-- An initializer list has at least one expression and no empty final
-- entry. Its last value determines the right boundary of the declaration.
inductive Initializers (p : Extensions) : Tokens → List Tree → Tree → Prop where
  | one : Expression p 1 ts v → Initializers p ts [v] v
  | more (j) : Expression p 1 ts v → Initializers p next vs last →
      Initializers p (ts ++ tok "," j::next) (v::vs) last

inductive Delimiter : Tokens → Prop where
  | mark : Stop t → Delimiter (t::tail)
  | header : Delimiter []

theorem delimiterHalt {ts} (e : Delimiter ts) : Halt 1 ts ∧ starts "," ts = false := by
  cases e with
  | header => exact ⟨.eof,rfl⟩
  | mark h =>
    cases h <;> exact ⟨.before (by constructor <;> simp only [txt,tok] <;> decide)
      (by simp only [txt,tok]; decide),rfl⟩

theorem initializers {p ts vs last rest} (h : Initializers p ts vs last) (e : Delimiter rest) :
    ExprValues p (ts ++ rest) vs rest ∧ ts ≠ [] ∧ vs.getLast? = some last ∧ vs ≠ [] := by
  induction h with
  | @one ts v a =>
    obtain ⟨stop,comma⟩ := delimiterHalt e
    exact ⟨.single (by rw [fuelCost,costAppend]; omega) (a.syntaxAt stop (Nat.le_refl _)) comma,
      a.present,rfl,by simp⟩
  | @more ts v next vs last j a _ ih =>
    obtain ⟨body,ne,final,nv⟩ := ih
    have comma : Halt 1 (tok "," j::(next ++ rest)) :=
      .before (by constructor <;> simp only [txt,tok] <;> decide) (by simp only [txt,tok]; decide)
    rw [List.append_assoc,List.cons_append]
    refine ⟨.more (front := ts) ?_ (a.syntaxAt comma (Nat.le_refl _)) (by simp [ne]) body,
      by simp,?_,by simp⟩
    · rw [fuelCost,costAppend]; omega
    · cases vs with
      | nil => contradiction
      | cons => exact final

-- A specification of the visible tree. Keep the names and their byte
-- spans, type role, values and edit positions separate from the reader's
-- declItem, variableItem and scopeEdits implementations.
def record (g : Group) (ty : Option Tree) (sep : Option Token) (vs : List Tree) (last : Tree) : Item :=
  let ids := g.first :: g.others
  let edits := g.marks.map (fun i => (i,i+1,"")) ++
    sep.toList.filterMap (fun op => if op.text == word ">" then some (op.pos,op.pos+1,"=") else none)
  let roles := ty.toList.map fun t => ("type",t.span)
  let spans := [("attributes",[]),("names",ids.map extent),("values",vs.map Tree.span)]
  ⟨.node ⟨"Declaration",(g.first.pos,last.span.2),none,"","",0,⟨roles,spans⟩⟩
    (ids.map nameTree ++ ty.toList ++ vs) []
    { mutableName := true, edits, separators := sep.toList.map fun op => (g.first.pos,op.pos,op.pos+1) }⟩

inductive Clause (p : Extensions) (g : Group) :
    Tokens → Option Tree → Option Token → List Tree → Tree → Prop where
  | inferred (j op) : op = "=" ∨ op = ">" → Initializers p xs vs last →
      Clause p g (tok op j::xs) none (some (tok op j)) vs last
  | explicit (j op) : op = "=" ∨ op = ">" → g.marks = [] → TypeForm ts t → Initializers p xs vs last →
      Clause p g (ts ++ tok op j::xs) (some t) (some (tok op j)) vs last
  | bare : g.marks = [] → TypeForm ts t → Clause p g ts (some t) none [] t

-- Bare declarations need a real statement boundary. A control-flow
-- header is supplied as an isolated token slice with no terminator.
theorem clause {p g rhs ty sep vs last rest} (h : Clause p g rhs ty sep vs last)
    (e : Delimiter rest) (full : rest = [] → sep ≠ none) :
    Variable p g.first g.others g.marks (rhs ++ rest) (record g ty sep vs last) rest := by
  cases h with
  | inferred j op kind args =>
    obtain ⟨vals,ne,endAt,_⟩ := initializers args e
    rcases kind with rfl|rfl
    · exact .inferred j "=" (.inl rfl) vals (by simp [ne]) endAt
    · exact .inferred j ">" (.inr rfl) vals (by simp [ne]) endAt
  | @explicit ts t xs vs last j op kind marks ty args =>
    obtain ⟨vals,ne,endAt,_⟩ := initializers args e
    have finishTy : TypeEnd (tok op j) := by
      rcases kind with rfl|rfl <;> constructor <;> simp only [tok] <;> decide
    obtain ⟨d,len,parsed⟩ := ty.syntaxAt (tail := xs ++ rest) finishTy
    obtain ⟨colon,eq,gt⟩ := ty.start (tok op j::(xs ++ rest))
    rw [List.append_assoc,List.cons_append]
    unfold record
    rw [marks]
    rcases kind with rfl|rfl
    · exact .typed j "=" (.inl rfl) colon eq gt parsed (by simp; omega) vals (by simp [ne]) endAt
    · exact .typed j ">" (.inr rfl) colon eq gt parsed (by simp; omega) vals (by simp [ne]) endAt
  | bare marks ty =>
    obtain ⟨colon,eq,gt⟩ := ty.start rest
    cases e with
    | header => exact (full rfl rfl).elim
    | @mark t tail stop =>
      have finishTy : TypeEnd t := by cases stop <;> constructor <;> simp only [tok] <;> decide
      obtain ⟨d,len,parsed⟩ := ty.syntaxAt (tail := tail) finishTy
      unfold record
      rw [marks]
      exact .bare colon eq gt parsed (by simp; omega) (by cases stop <;> rfl)

inductive Declaration (p : Extensions) : Tokens → Item → Option Token → Prop where
  | intro {g : Group} : Ordinary g.first → Clause p g rhs ty sep vs last →
      Declaration p (g.tokens ++ rhs) (record g ty sep vs last) sep

theorem bindingFromSource {p ts it sep rest} (h : Declaration p ts it sep)
    (e : Delimiter rest) (full : rest = [] → sep ≠ none) : LocalBinding p (ts ++ rest) it rest := by
  cases h with
  | @intro rhs ty sep vs last g ord body =>
    obtain ⟨y,ys,eq⟩ := groupStart g
    have ns := names g
    rw [List.append_assoc,eq]
    rw [eq] at ns
    exact .mk (rhs := rhs ++ rest) ord ns (clause body e full)

theorem read {ts it sep t} (h : Declaration {} ts it sep) (stop : Stop t) (tail n flag) :
    statement (n+1) flag (ts ++ t::tail) = some (it,t::tail) :=
  bindRead n flag (noLiteral _) (bindingFromSource h (.mark stop) (by simp))

theorem header {ts it sep} (h : Declaration {} ts it (some sep)) : HeaderStmt ts it := by
  have b := bindingFromSource h .header (by simp)
  rw [List.append_nil] at b
  exact .bind b

-- No alternative split can silently consume a sibling or change a
-- declaration's tree, even if a later initializer uses the same name.
theorem unique {ts it sep t tail right it' sep' t' tail'} (a : Declaration {} ts it sep)
    (b : Declaration {} right it' sep') (s : Stop t) (r : Stop t')
    (eq : ts ++ t::tail = right ++ t'::tail') :
    it = it' ∧ ts = right ∧ t = t' ∧ tail = tail' := by
  have left := read a s tail 0 false
  rw [eq,read b r] at left
  simp only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq] at left
  obtain ⟨rfl,rfl,rfl⟩ := left
  exact ⟨rfl,List.append_cancel_right eq,rfl,rfl⟩


-- Physical boundaries include the last initializer (or the type if
-- uninitialized) and exclude any following trivia and separator.
theorem valuesEnd {p ts vs last} (h : Initializers p ts vs last) : EndPos ts last.span.2 := by
  induction h with
  | one a => exact a.bounds.right
  | more j _ _ ih => exact (ih.prepend [tok "," j]).prepend _

theorem clauseEnd {p g ts ty sep vs last} (h : Clause p g ts ty sep vs last) :
    EndPos ts last.span.2 := by
  cases h with
  | bare _ t => exact t.bounds.right
  | inferred j op _ xs => exact (valuesEnd xs).prepend [tok op j]
  | explicit j op _ _ _ xs => exact ((valuesEnd xs).prepend [tok op j]).prepend _

theorem aligned {p ts d sep} (h : Declaration p ts d sep) : Aligned ts d.tree := by
  cases h with
  | @intro rhs ty sep vs last g ord body =>
    obtain ⟨y,ys,eq⟩ := groupStart g
    have valid := (groupMembers g (List.mem_cons_self ..)).2
    exact ⟨⟨g.first,by rw [eq]; rfl,letter valid (by decide),rfl⟩,(clauseEnd body).prepend g.tokens⟩

theorem progress {p ts it sep} (h : Declaration p ts it sep) :
    ∃ x xs, ts = x::xs ∧ x.text ≠ word "}" ∧ 1 ≤ xs.length := by
  cases h with
  | @intro rhs ty sep vs last g ord body =>
    obtain ⟨y,ys,eq⟩ := groupStart g
    have valid := (groupMembers g (List.mem_cons_self ..)).2
    exact ⟨g.first,y::(ys ++ rhs),by rw [eq]; rfl,letter valid (by decide),by simp⟩

def Anchored (raw : Bytes) (v : Tree) : Prop :=
  ∃ x y, Located raw x ∧ Located raw y ∧ v.span = (x.pos,finish y)

theorem anchor {ts raw v} (a : Aligned ts v)
    (loc : ∀ t ∈ ts, t.text ≠ [59] → Located raw t) : Anchored raw v := by
  obtain ⟨⟨x,left,xok,xp⟩,y,right,yok,yp⟩ := a
  exact ⟨x,y,loc x (List.mem_of_mem_head? left) xok,loc y (List.mem_of_getLast? right) yok,
    Prod.ext xp.symm yp.symm⟩

theorem valuesAnchored {p ts vs last raw} (h : Initializers p ts vs last)
    (loc : ∀ t ∈ ts, t.text ≠ [59] → Located raw t) :
    ∀ v ∈ vs, Anchored raw v := by
  induction h with
  | one exp =>
    intro v mem
    obtain rfl := List.mem_singleton.mp mem
    exact anchor exp.bounds loc
  | more j exp _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact anchor exp.bounds (fun t m => loc t (List.mem_append_left _ m))
    · exact ih (fun t m => loc t (List.mem_append_right _ (List.mem_cons_of_mem _ m))) _ later

-- Every identifier, marker, separator, optional type and initializer
-- has a physical byte witness in this same source. The trailing mark
-- is deliberately excluded. It may have been synthesized at a newline.
theorem fromBytes {raw start before g rhs ty sep vs last t tail}
    (src : Source raw start (before ++ ((g.tokens ++ rhs) ++ t::tail)))
    (ord : Ordinary g.first) (body : Clause {} g rhs ty sep vs last)
    (stop : Stop t) (n flag) :
    statement (n+1) flag (before ++ ((g.tokens ++ rhs) ++ t::tail) |>.drop before.length) =
      some (record g ty sep vs last,t::tail) ∧
    Anchored raw (record g ty sep vs last).tree ∧
    (∀ x ∈ g.first :: g.others, Located raw x) ∧
    (∀ i ∈ g.marks, Located raw (tok "~" i)) ∧
    (∀ op ∈ sep, Located raw op) ∧
    (∀ v ∈ ty, Anchored raw v) ∧ (∀ v ∈ vs, Anchored raw v) := by
  have loc : ∀ x ∈ g.tokens ++ rhs, x.text ≠ [59] → Located raw x :=
    fun _ m => locations src (List.mem_append_right _ (List.mem_append_left _ m))
  have right : ∀ x ∈ rhs, x.text ≠ [59] → Located raw x :=
    fun _ m => loc _ (List.mem_append_right _ m)
  have dec := Declaration.intro ord body
  rw [List.drop_left]
  refine ⟨read dec stop tail n flag,anchor (aligned dec) loc,?_,?_,?_⟩
  · intro x mem
    obtain ⟨m,v⟩ := groupMembers g mem
    exact loc _ (List.mem_append_left _ m) (letter v (by decide))
  · intro i mem
    exact loc _ (List.mem_append_left _ (groupMarks g mem)) (by intro bad; cases bad)
  · cases body with
    | bare _ form => simp [anchor form.bounds right]
    | inferred j op kind xs =>
      have v := valuesAnchored xs (raw := raw) (fun x m => right x (List.mem_cons_of_mem _ m))
      simp only [Option.mem_def,Option.some.injEq,forall_eq',reduceCtorEq,false_implies,implies_true,
        true_and]
      exact ⟨right _ (List.mem_cons_self ..) (by rcases kind with rfl|rfl <;> intro bad <;> cases bad),v⟩
    | explicit j op kind _ form xs =>
      have v := valuesAnchored xs (raw := raw)
        (fun x m => right x (List.mem_append_right _ (List.mem_cons_of_mem _ m)))
      have a := anchor form.bounds (raw := raw) (fun x m => right x (List.mem_append_left _ m))
      simp only [Option.mem_def,Option.some.injEq,forall_eq']
      exact ⟨right _ (List.mem_append_right _ (List.mem_cons_self ..))
        (by rcases kind with rfl|rfl <;> intro bad <;> cases bad),a,v⟩

-- Any finite sequence of declarations, with or without a final semicolon.
-- The flat list needs one statement level regardless of its length.
inductive Locals : Tokens → List Item → Nat → Prop where
  | last (b) : Declaration {} ts it sep → Locals (ts ++ [tok "}" b]) [it] b
  | trailing (i b) : Declaration {} ts it sep → Locals (ts ++ [tok ";" i,tok "}" b]) [it] b
  | more (i) : Declaration {} ts it sep → Locals next items b →
      Locals (ts ++ tok ";" i::next) (it::items) b

theorem rows {ts items b} (locals : Locals ts items b) (flag tail) :
    Rows 1 flag (ts ++ tail) items b tail := by
  induction locals with
  | last b dec =>
    obtain ⟨x,xs,rfl,ok,_⟩ := progress dec
    rw [List.append_assoc,List.cons_append]
    exact .last ok (.localVar (bindingFromSource dec (.mark (.close b)) (by simp)))
  | trailing i b dec =>
    obtain ⟨x,xs,rfl,ok,_⟩ := progress dec
    rw [List.append_assoc,List.cons_append]
    exact Rows.next (d := 1) (k := 0) (rest := tok "}" b::tail) i ok
      (.localVar (bindingFromSource dec (.mark (.semi i)) (by simp))) (by simp; omega) (.empty b)
  | more i dec _ ih =>
    obtain ⟨x,xs,rfl,ok,_⟩ := progress dec
    simp only [List.append_assoc,List.cons_append]
    exact Rows.next (d := 1) (k := 1) i ok
      (.localVar (bindingFromSource dec (.mark (.semi i)) (by simp))) (by simp; omega) ih

theorem routine {fields ts items b mode k l a sig d}
    (locals : Locals ts items b)
    (head : ∀ tail, Signature (callable mode k) d (tok "(" l::(fields ++ tok "{" a::(ts ++ tail)))
      sig (tok "{" a::(ts ++ tail))) (fit : d ≤ fields.length + 1) :
    Routine (callable mode k::tok "(" l::(fields ++ tok "{" a::ts))
      (routineTree k sig (blockItem a b items)) :=
  .define mode k l a b head fit (fun tail _ _ => .flat (rows locals _ tail) (Nat.succ_pos _))


-- Compose variable statements with independently derived statements
-- (e.g. a return) and with arbitrary file siblings.
theorem beforeRows {ts it sep rest items b flag k tail} (dec : Declaration {} ts it sep)
    (i) (after : Rows k flag rest items b tail) :
    Rows (max 1 k) flag (ts ++ tok ";" i::rest) (it::items) b tail := by
  obtain ⟨x,xs,rfl,ok,_⟩ := progress dec
  exact Rows.next (d := 1) (k := k) i ok (.localVar
    (bindingFromSource dec (.mark (.semi i)) (by simp))) (by simp; omega) after

inductive Earlier : Tokens → List Item → Prop where
  | nil : Earlier [] []
  | entry (i) : Entry x xs d → Earlier ts ds →
      Earlier (x::(xs ++ tok ";" i::ts)) (d::ds)
  | use (i) : Imports xs d → Earlier ts ds → Earlier (xs ++ tok ";" i::ts) (d::ds)
  | pick (i) : Picks xs d → Earlier ts ds → Earlier (xs ++ tok ";" i::ts) (d::ds)

theorem attachEarlier {pre before ts ds} (a : Earlier pre before) (b : Body ts ds) :
    Body (pre ++ ts) (before ++ ds) := by
  induction a with
  | nil => exact b
  | entry i h _ ih => simp only [List.cons_append,List.append_assoc]; exact .entry i h ih
  | use i h _ ih => simp only [List.cons_append,List.append_assoc]; exact .use i h ih
  | pick i h _ ih => simp only [List.cons_append,List.append_assoc]; exact .pick i h ih

def procSig (k r : Nat) :=
  let ps := build "Fields" (r,r)
  build "ProcedureType" (k,r+1) [ps] [("params",ps.span)]

def procedure (name : Token) (j k r a b : Nat) (items : List Item) :=
  constant name [] (routineTree k (procSig k r) (blockItem a b items)) j

def procTokens (name : Token) (i j k l r a : Nat) (ts : Tokens) :=
  name :: tok ":" i :: tok ":" j :: tok "proc" k :: tok "(" l :: tok ")" r :: tok "{" a :: ts

theorem procedureBody {ts items b name tail ds} (i j k l r a s)
    (reg : regular name) (id : isName name = true)
    (locals : Locals ts items b) (after : Body tail ds) :
    Body (procTokens name i j k l r a ts ++ tok ";" s::tail)
      (procedure name j k r a b items :: ds) := by
  have h := routine (fields := [tok ")" r]) (mode := false) (k := k) (l := l)
    (a := a) (sig := procSig k r) (d := 0) locals (by
      intro rest
      exact .none (ts := tok ")" r::tok "{" a::(ts ++ rest)) (fs := []) (named := false) l r
        (.anon (.punctuation (t := tok ")" r) (rest := tok "{" a::(ts ++ rest)) rfl
          (by simp only [txt,tok]; decide) (by simp only [isName,txt,tok]; decide)
          (by simp only [txt,tok]; decide))) (.empty r) rfl) (Nat.zero_le _)
  exact Body.decl (x := name) (y := tok ":" i) (xs := []) (more := [])
    (rhs := tok "proc" k::tok "(" l::tok ")" r::tok "{" a::ts)
    j s reg id (.one _ i (by simp [id])) (.routine h) after

-- The raw file theorem takes source syntax only. It computes the procedure
-- signature, declaration rows, spans and edits, and supplies all budgets.
theorem file {raw start kw pkg semi pre before name i j k l r a ts s tail ds items b}
    (src : Source raw start (kw::pkg::semi::(pre ++ (procTokens name i j k l r a ts ++ tok ";" s::tail))))
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (earlier : Earlier pre before) (reg : regular name) (id : isName name = true)
    (locals : Locals ts items b) (after : Body tail ds) :
    derive raw = some (exportTree raw (fileTree raw start kw pkg
      (before ++ procedure name j k r a b items :: ds))) := by
  obtain ⟨scanned,ops,lex,g,lines⟩ := src.tokens
  exact sourceGrammar src.bytes src.header lex g lines header
    (attachEarlier earlier (procedureBody i j k l r a s reg id locals after))


-- A string is a single token to the enclosing parser. Inside each
-- replacement field the physical tokens are ordered and disjoint.
inductive Within : Nat → Tokens → Nat → Prop where
  | nil : i ≤ j → Within i [] j
  | step {x : Token} : i ≤ x.pos → x.text ≠ [] → Within (finish x) ts j → Within i (x::ts) j

theorem withinCost {i ts j} (h : Within i ts j) : i + cost ts ≤ j := by
  induction h with
  | nil h => simpa [cost] using h
  | @step i ts j x pos ne _ ih =>
    have len : 0 < x.text.length := List.length_pos_iff.mpr ne
    unfold finish at ih
    rw [costCons]
    unfold weight
    split <;> omega

inductive Fields (p : Extensions) (t : Token) : List (Nat × Nat) → List Tree → Prop where
  | nil : Fields p t [] []
  | next : t.pos < i → i < j → j < finish t →
      Lexical ((t.text.drop (i-t.pos)).take (j-i)) i [] [] .code scanned →
      Grouped scanned ops → Lines t.text t.pos ops (ts ++ rest) →
      Within i ts j → Expression p 1 ts v → (rest = [] ∨ rest = [tok ";" j]) →
      Fields p t spans vs → Fields p t ((i,j)::spans) (v::vs)

theorem fieldDepth {p t spans vs d} (f : Fields p t spans vs) (enough : t.text.length ≤ d + 1) :
    Embedded (TermWith p d) {} t spans vs := by
  induction f with
  | nil => exact .empty
  | next lo range hi lex group lines positions expr stop _ ih =>
    have charge := withinCost positions
    unfold finish at hi
    refine .field lo range hi lex ?_ stop ih
    rw [groupRead group,lineRead lines]
    exact expr.syntaxAt (by rcases stop with rfl|rfl
                            · exact .eof
                            · exact (delimiterHalt (.mark (.semi _) (tail := []))).1) (by omega)

theorem interpolation {p lo t spans properties vs} (h : Interpolated t spans properties)
    (inside : Fields p t spans vs)
    (plain : t.text ≠ word "proc" ∧ t.text ≠ word "fn" ∧ t.text ≠ word "switch" ∧
      t.text ≠ word "#" ∧ txt t ≠ "$" ∧ txt t ≠ "cast" ∧ txt t ≠ "transmute") :
    Expression p lo [t] (annotated (featureTree "Interpolation" "__thor_interpolation"
      t.pos (finish t) vs) properties) := by
  have real : t.text ≠ [59] := by cases h <;> intro bad <;> cases bad
  refine ⟨by simp,⟨⟨t,rfl,real,rfl⟩,t,rfl,real,rfl⟩,?_⟩
  intro rest d stop enough
  have bytes : weight t = t.text.length := by
    cases h with
    | text _ q _ _ => simp [weight,q, Bool.or_assoc]
    | manual => simp [weight]
  rw [costCons,bytes] at enough
  have pos := weightPositive t
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨a,b,c,e,x,y,z⟩ := plain
    exact ⟨_,_,_,_,.primary (.interpolated a b c e x y z h (fieldDepth inside (by omega))),
      haltPost stop _ _ _,haltOps stop _ _⟩


-- These are the same header, lexer and continuation passes used by
-- derive. The token count selects the local start, never its end.
def atSource (raw : Bytes) (skip depth : Nat) (flag : Bool) : Option (Item × Tokens) := do
  guard (raw.all (fun c => c < 256))
  let start := fileStart raw
  guard (start ≤ raw.length)
  let tokens ← ThorFrontLex.scan (raw.drop start) start
  statement depth flag ((continuations raw (join tokens)).drop skip)

theorem localRead {raw start before ts it sep t tail}
    (src : Source raw start (before ++ (ts ++ t::tail)))
    (dec : Declaration {} ts it sep) (stop : Stop t) (n flag) :
    atSource raw before.length (n+1) flag = some (it,t::tail) := by
  obtain ⟨scanned,ops,lex,g,l⟩ := src.tokens
  obtain ⟨offset,len⟩ := fileOffset src.header
  have scannedEq : ThorFrontLex.scan (raw.drop start) start = some scanned := lexicalTotal lex
  simp only [atSource,src.bytes,offset,guard,len,ite_true,scannedEq,bind,pure,
    Option.bind_some,groupRead g]
  unfold continuations
  rw [lineRead l,List.drop_left]
  exact read dec stop tail n flag

theorem nested {ts it sep t n} (dec : Declaration (embedded (Commands n)) ts it sep)
    (stop : Stop t) (tail flag) : statement (n+1) flag (ts ++ t::tail) = some (it,t::tail) :=
  commandRead (n := n+1) (Command.localBinding (bindingFromSource dec (.mark stop) (by simp)))

theorem qualified {t f} (i) (h : ThorFrontGrammar.TypeName t) (field : isName f = true) :
    TypeForm [t,tok "." i,f] (typeSelector t f) := by
  have name : (isName t || txt t == "_") = true := by simp [h.valid]
  refine ⟨by simp,⟨⟨t,rfl,letter name (by decide),rfl⟩,
    f,rfl,letter (by simp [field]) (by decide),rfl⟩,?_,?_⟩
  · intro rest
    have colon : t.text ≠ word ":" := letter name (by decide)
    simp [starts,colon,h.ordinary.1,h.ordinary.2.1]
  · intro u tail stop
    exact ⟨1,by simp,.qualified i h field (.plain (by simp [starts,stop.paren]))⟩

theorem dynamic {ts v} (i j k) (base : TypeForm ts v) :
    TypeForm (tok "[" i::tok "dynamic" j::tok "]" k::ts) (dynamicType i [] v) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,
    base.bounds.right.prepend [tok "[" i,tok "dynamic" j,tok "]" k]⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro t tail stop
  obtain ⟨d,len,body⟩ := base.syntaxAt (tail := tail) stop
  exact ⟨d+1,by simp; omega,.dynamic i j k body⟩

theorem fixed {t size ts v} (i j) (simple : Simple t) (no : txt t ≠ "set")
    (dim : Scalar t size) (plain : t.text ≠ word "^" ∧ t.text ≠ word "]" ∧ t.text ≠ word "dynamic")
    (base : TypeForm ts v) : TypeForm (tok "[" i::t::tok "]" j::ts) (arrayNode i (some size) v) := by
  refine ⟨by simp,⟨⟨_,rfl,(fun bad => nomatch bad),rfl⟩,
    base.bounds.right.prepend [tok "[" i,t,tok "]" j]⟩,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro endAt tail stop
  obtain ⟨d,len,body⟩ := base.syntaxAt (tail := tail) stop
  exact ⟨d+1,by simp; omega,.array (k := 1) i j (by simp [starts,plain.1])
    (by simp [starts,plain.2.1]) (by simp [starts,plain.2.2])
    ⟨_,_,_,_,.scalar simple no dim,.stop (by constructor <;> simp only [txt,tok] <;> decide),
      .stop (by simp only [txt,tok]; decide)⟩ (Nat.succ_pos _) body⟩

-- Closed source language. These judgments mention no declaration tree,
-- reader, nesting index or fuel bound. Keep the general composition
-- theorems above usable for additional child grammars independently.
structure AtomText (t : Token) : Prop where
  plain : Simple t
  no : txt t ≠ "set"
  scalar : ∃ v, Scalar t v

inductive TypeText : Tokens → Prop where
  | name : ThorFrontGrammar.TypeName t → TypeText [t]
  | field (i) : ThorFrontGrammar.TypeName t → isName f = true → TypeText [t,tok "." i,f]
  | ptr (i) : TypeText ts → TypeText (tok "^" i::ts)
  | slice (i j) : TypeText ts → TypeText (tok "[" i::tok "]" j::ts)
  | dynamic (i j k) : TypeText ts → TypeText (tok "[" i::tok "dynamic" j::tok "]" k::ts)
  | fixed (i j) : AtomText t →
      (t.text ≠ word "^" ∧ t.text ≠ word "]" ∧ t.text ≠ word "dynamic") →
      TypeText ts → TypeText (tok "[" i::t::tok "]" j::ts)
  | map (i j l) : TypeText ks → TypeText vs → TypeText (tok "map" i::tok "[" j::(ks ++ tok "]" l::vs))

theorem typeDepth {ts} (h : TypeText ts) : ∃ t, TypeForm ts t := by
  induction h with
  | name h => exact ⟨_,typeAtom h⟩
  | field i h f => exact ⟨_,qualified i h f⟩
  | ptr i _ ih => exact ⟨_,pointer i ih.choose_spec⟩
  | slice i j _ ih => exact ⟨_,slice i j ih.choose_spec⟩
  | dynamic i j k _ ih => exact ⟨_,dynamic i j k ih.choose_spec⟩
  | fixed i j a ok _ ih => exact ⟨_,fixed i j a.plain a.no a.scalar.choose_spec ok ih.choose_spec⟩
  | map i j l _ _ key val => exact ⟨_,mapping i j l key.choose_spec val.choose_spec⟩

-- The index is the precedence context, independent of nesting depth.
inductive ValueText : Nat → Tokens → Prop where
  | scalar : AtomText t → ValueText lo [t]
  | paren (i j) : ValueText 1 ts → ValueText lo (tok "(" i::(ts ++ [tok ")" j]))
  | negate (i) : lo ≤ 8 → ValueText 8 ts → ValueText lo (tok "-" i::ts)
  | call (i j) : AtomText t → ValueText lo [t,tok "(" i,tok ")" j]
  | arg {t : Token} (i j) : AtomText f → t.text ≠ word ")" → t.text ≠ word ".." →
      ValueText 1 (t::ts) → ValueText lo (f::tok "(" i::t::(ts ++ [tok ")" j]))
  | index {t : Token} (i j) : AtomText f → t.text ≠ word ":" →
      ValueText 1 (t::ts) → ValueText lo (f::tok "[" i::t::(ts ++ [tok "]" j]))
  | infixOp {op : Token} : AtomText t → PostEnd op → lo ≤ rank {} (txt op) →
      ["?","if","when"].contains (txt op) = false → txt op ≠ "or_else" → memberOp (txt op) = false →
      lo ≤ rightMin (txt op) (rank {} (txt op)) →
      ValueText (rightMin (txt op) (rank {} (txt op))) ts → ValueText lo (t::op::ts)

theorem valueDepth {lo ts} (h : ValueText lo ts) (p : Extensions) :
    ∃ v, Expression p lo ts v := by
  induction h with
  | scalar a => exact ⟨_,atom a.plain a.no a.scalar.choose_spec⟩
  | paren i j _ ih => exact ⟨_,parens i j ih.choose_spec⟩
  | negate i le _ ih => exact ⟨_,negative i ih.choose_spec le⟩
  | call i j a => exact ⟨_,noArgs i j a.plain a.no a.scalar.choose_spec⟩
  | arg i j a endAt spread _ ih =>
    exact ⟨_,argument i j a.plain a.no a.scalar.choose_spec endAt spread ih.choose_spec⟩
  | index i j a start _ ih =>
    exact ⟨_,subscript i j a.plain a.no a.scalar.choose_spec start ih.choose_spec⟩
  | infixOp a endAt priority ternary alt member le _ ih =>
    exact ⟨_,operation a.plain a.no a.scalar.choose_spec endAt priority ternary alt member le ih.choose_spec⟩

inductive ListText : Tokens → Prop where
  | one : ValueText 1 ts → ListText ts
  | more (j) : ValueText 1 ts → ListText next → ListText (ts ++ tok "," j::next)

theorem listDepth {ts} (h : ListText ts) (p : Extensions) : ∃ vs last, Initializers p ts vs last := by
  induction h with
  | one x => exact ⟨_,_,.one (valueDepth x p).choose_spec⟩
  | more i x _ ih =>
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.more i (valueDepth x p).choose_spec tail⟩

inductive Written : Tokens → Prop where
  | bare (g : Group) : Ordinary g.first → g.marks = [] → TypeText ts → Written (g.tokens ++ ts)
  | typed (g : Group) (i op) : Ordinary g.first → g.marks = [] → TypeText ts →
      (op = "=" ∨ op = ">") → ListText xs → Written (g.tokens ++ (ts ++ tok op i::xs))
  | inferred (g : Group) (i op) : Ordinary g.first → (op = "=" ∨ op = ">") →
      ListText xs → Written (g.tokens ++ tok op i::xs)

theorem construct {ts} (h : Written ts) (p : Extensions) : ∃ it sep, Declaration p ts it sep := by
  cases h with
  | bare g ord marks ty =>
    exact ⟨_,_,.intro (g := g) ord (.bare marks (typeDepth ty).choose_spec)⟩
  | typed g i op ord marks ty ok init =>
    obtain ⟨_,_,vs⟩ := listDepth init p
    exact ⟨_,_,.intro (g := g) ord (.explicit i op ok marks (typeDepth ty).choose_spec vs)⟩
  | inferred g i op ord ok init =>
    obtain ⟨_,_,vs⟩ := listDepth init p
    exact ⟨_,_,.intro (g := g) ord (.inferred i op ok vs)⟩

theorem total {raw start before ts t tail} (src : Source raw start (before ++ (ts ++ t::tail)))
    (written : Written ts) (stop : Stop t) :
    ∃ it sep, Declaration {} ts it sep ∧ Anchored raw it.tree ∧
      ∀ n flag, atSource raw before.length (n+1) flag = some (it,t::tail) := by
  obtain ⟨it,sep,dec⟩ := construct written {}
  exact ⟨it,sep,dec,anchor (aligned dec) (fun x mem =>
    locations src (List.mem_append_right _ (List.mem_append_left _ mem))),localRead src dec stop⟩

inductive SequenceText : Tokens → Nat → Prop where
  | last (b) : Written ts → SequenceText (ts ++ [tok "}" b]) b
  | trailing (i b) : Written ts → SequenceText (ts ++ [tok ";" i,tok "}" b]) b
  | more (i) : Written ts → SequenceText next b → SequenceText (ts ++ tok ";" i::next) b

theorem sequenceDepth {ts b} (h : SequenceText ts b) : ∃ items, Locals ts items b := by
  induction h with
  | last b dec =>
    obtain ⟨_,_,row⟩ := construct dec {}
    exact ⟨_,.last b row⟩
  | trailing i b dec =>
    obtain ⟨_,_,row⟩ := construct dec {}
    exact ⟨_,.trailing i b row⟩
  | more i dec _ ih =>
    obtain ⟨_,_,row⟩ := construct dec {}
    exact ⟨_,.more i row ih.choose_spec⟩

theorem completeFile {raw start kw pkg semi pre before name i j k l r a ts s tail ds b}
    (src : Source raw start (kw::pkg::semi::(pre ++ (procTokens name i j k l r a ts ++ tok ";" s::tail))))
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (earlier : Earlier pre before) (reg : regular name) (id : isName name = true)
    (written : SequenceText ts b) (after : Body tail ds) :
    ∃ items, Locals ts items b ∧ derive raw = some (exportTree raw (fileTree raw start kw pkg
      (before ++ procedure name j k r a b items :: ds))) := by
  obtain ⟨items,locals⟩ := sequenceDepth written
  exact ⟨items,locals,file src header earlier reg id locals after⟩

end ThorLocalSource
