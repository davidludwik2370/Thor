import ThorFrontLex
import ThorFrontParser
import ThorFrontResolve

/- Independent derivation for complete files in the supported grammar. The only input to derive is the source.
   An exporter may supply evidence to compare but cannot choose the tree.
   Unsupported syntax, residual tokens or exhausted structural fuel fail. -/
namespace ThorFrontParse
open ThorInput ThorIndexFrontend ThorIndexRoute ThorFrontParser
open ThorFrontResolve (Input Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem installed :
    (include_str "../frontend/parser/precedence.odin") = precedenceOdin ∧
    (include_str "../frontend/tokenizer/semicolon.odin") = semicolonOdin := by decide +kernel

def finish (t : Token) := t.pos + t.text.length
def extent (t : Token) : Span := (t.pos,finish t)
def txt (t : Token) := (ThorFrontLex.decode t.text).getD ""
def isName (t : Token) := ThorFrontLex.name t.text &&
  !keywords.any (fun p => p.2 == txt t) && !["or_panic","_"].contains (txt t)

-- Maximal munch. Keep adjacent assignment operators intact so that invalid
-- inputs cannot split into two independent operators in the reader.
def doubles := ["++","--","**","%%","&~","<<",">>","||","&&","==","!=","<=",">=",
  "->","..","+=","-=","*=","/=","%=","&=","|=","~="]
def triples := ["..<","..=","---","**=","%%=","&~=","<<=",">>=","||=","&&="]

def merge (a b : Token) : Token := ⟨a.text ++ b.text,a.pos⟩

def pairOK (a b : Token) := finish a == b.pos && a.text.length == 1 && b.text.length == 1 &&
  a.text != [59] && b.text != [59] && doubles.contains (txt (merge a b))
def tripleOK (a b c : Token) := finish b == c.pos && c.text != [59] &&
  triples.contains (txt (merge (merge a b) c))

def join : Tokens → Tokens
  | [] => []
  | [a] => [a]
  | a::b::ts =>
    if pairOK a b then
      match ts with
      | [] => [merge a b]
      | c::cs =>
        if tripleOK a b c
        then merge (merge a b) c :: join cs
        else merge a b :: join (c::cs)
    else a :: join (b::ts)

theorem separated (a b : Token) (ts : Tokens) (h : finish a ≠ b.pos) :
    join (a::b::ts) = a :: join (b::ts) := by rw [join.eq_def]; simp [pairOK,h]

open ThorFrontBytes (Spelled Valid Cursor)

theorem adjacent {raw a b} (ha : Spelled raw a) (hb : Spelled raw b)
    (gap : finish a = b.pos) : Spelled raw (merge a b) := by
  obtain ⟨pre,tail,ra,pa⟩ := ha
  obtain ⟨pre',tail',rb,pb⟩ := hb
  have len : (pre ++ a.text).length = pre'.length := by
    simp only [finish, pa,pb] at gap
    simpa using gap
  have e := congrArg (List.drop pre'.length) (ra.symm.trans rb)
  rw [List.drop_left' len,List.append_assoc,List.drop_left] at e
  exact ⟨pre,tail',by simp [ra,e,merge],pa⟩

theorem tailValid {raw a ts} (h : Valid raw (a::ts)) : Valid raw ts :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem spellPair {raw a b ts} (v : Valid raw (a::b::ts)) (ab : pairOK a b = true) :
    Spelled raw (merge a b) ∧ finish (merge a b) = finish b := by
  simp only [pairOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ab
  obtain ⟨⟨⟨⟨⟨gap,_⟩,_⟩,lhs⟩,rhs⟩,_⟩ := ab
  refine ⟨adjacent ((v a (by simp)).resolve_left lhs)
    ((v b (by simp)).resolve_left rhs) gap,?_⟩
  simp [finish,merge] at *
  omega

theorem joinValid {raw ts} (v : Valid raw ts) : Valid raw (join ts) := by
  induction ts using join.induct with
  | case1 => exact v
  | case2 => exact v
  | case3 a b h =>
    rw [join.eq_def]
    simp only [h,ite_true]
    exact (tailValid (tailValid v)).add (spellPair v h).1
  | case4 a b h c cs hc ih =>
    rw [join.eq_def]
    simp only [h,hc,ite_true]
    have pair := spellPair v h
    simp only [tripleOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hc
    exact (ih (tailValid (tailValid (tailValid v)))).add
      (adjacent pair.1 ((v c (by simp)).resolve_left hc.1.2) (pair.2.trans hc.1.1))
  | case5 a b h c cs hc ih =>
    rw [join.eq_def]
    simp only [h,hc,ite_true]
    exact (ih (tailValid (tailValid v))).add (spellPair v h).1
  | case6 a b ts h ih =>
    rw [join.eq_def]
    simp only [h]
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact v _ (by simp)
    exact ih (tailValid v) t ht

theorem lexeme {raw ts t} (lexed : ThorFrontLex.scan raw 0 = some ts)
    (member : t ∈ join ts) (real : t.text ≠ [59]) : Spelled raw t := by
  have cur : Cursor raw raw 0 [] := ⟨[],rfl,rfl⟩
  have initial := ThorFrontLex.valid cur lexed
  exact (joinValid initial t member).resolve_left real


abbrev Edit := Nat × Nat × String

abbrev Separator := Nat × Nat × Nat

-- Keep syntax metadata on the node that produced it. In particular a
-- procedure passed as an argument may have its own local declarations.
structure Details where
  edits : List Edit := []
  separators : List Separator := []
  mutableName : Bool := false
  promoted : Bool := false
  attributes : List (String × String) := []
  parts : List (String × Span) := []

inductive Tree where
  | node (header : Row) (children : List Tree) (tags : List ThorFrontOverlay.Feature) (details : Details)

def Tree.span : Tree → Span
  | .node row _ _ _ => row.span

def build (kind : String) (s : Span) (children : List Tree := [])
    (roles : List (String × Span) := []) (groups : List (String × List Span) := [])
    (op := "") (name := "") : Tree :=
  .node ⟨kind,s,none,name,op,0,⟨roles,groups⟩⟩ children [] {}

-- Exporter traversal is preorder, not lexical order (in particular for '?').
mutual
def emit : Tree → Nat → Option Nat → Wire
  | .node r cs _ _, i, up => {r with parent := up} :: forest cs (i+1) i

def forest : List Tree → Nat → Nat → Wire
  | [],_,_ => []
  | c::cs,i,p =>
    let first := emit c i (some p)
    first ++ forest cs (i+first.length) p
end

theorem parent {r cs tags es i p} : (emit (.node r cs tags es) i p).head? = some {r with parent := p} := by
  rw [emit]; rfl

theorem childRoot {cs : List Tree} {c : Tree} {i p : Nat} (h : c ∈ cs) :
    ∃ j : Nat, (forest cs i p)[j]?.map Row.parent = some (some p) ∧
      (forest cs i p)[j]?.map Row.span = some c.span := by
  induction cs generalizing i with
  | nil => simp at h
  | cons a as ih =>
    rw [forest]
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨0, ?_⟩
      cases c
      rw [emit]
      exact ⟨rfl,rfl⟩
    · obtain ⟨j,hj⟩ := ih (i := i+(emit a i (some p)).length) h
      refine ⟨(emit a i (some p)).length+j, ?_⟩
      simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hj

-- This invariant is about every constructed tree, independent of whether
-- the resolver, native packet or any certificate has been consulted.
def Earlier (base : Nat) (w : Wire) :=
  ∀ i p, ThorFrontRoles.Parent w i p → p < base+i

theorem earlierAppend {base : Nat} {a b : Wire}
    (left : Earlier base a) (right : Earlier (base+a.length) b) :
    Earlier base (a ++ b) := by
  intro i p hp
  unfold ThorFrontRoles.Parent at hp
  by_cases l : i < a.length
  · rw [List.getElem?_append_left l] at hp
    exact left _ _ hp
  · rw [List.getElem?_append_right (by omega : a.length ≤ i)] at hp
    have h := right (i-a.length) p hp
    omega

mutual
theorem emitEarlier (t : Tree) (i : Nat) (up : Option Nat)
    (prior : ∀ p, up = some p → p < i) : Earlier i (emit t i up) := by
  cases t with
  | node row cs tags info =>
    rw [emit]
    intro j p hp
    cases j with
    | zero => exact prior p hp
    | succ j =>
      have h := forestEarlier cs (i+1) i (Nat.lt_succ_self _) j p hp
      omega

theorem forestEarlier (ts : List Tree) (i p : Nat) (prior : p < i) :
    Earlier i (forest ts i p) := by
  cases ts with
  | nil => intro j u h; simp [ThorFrontRoles.Parent,forest] at h
  | cons t ts =>
    rw [forest]
    exact earlierAppend (emitEarlier t i (some p) (by simpa using prior))
      (forestEarlier ts _ p (by omega))
end

theorem emitOrdered (t : Tree) : ThorFrontRoles.Ordered (emit t 0 none) := by
  intro i p h
  simpa using emitEarlier t 0 none (by simp) i p h

def annotated (t : Tree) (attributes : List (String × String)) :=
  let .node r cs fs info := t
  Tree.node r cs fs { info with attributes := attributes ++ info.attributes }

def checkedMode (v : Tree) (label : String) :=
  let .node r cs fs info := v
  let mode := if label == "bounds_check" then 1 else if label == "no_bounds_check" then -1 else r.mode
  Tree.node {r with mode} cs fs info

def nameTree (t : Token) := build "Ident" (extent t) (name := txt t)
def unary (t : Token) (x : Tree) :=
  build "Unary" (t.pos,x.span.2) [x] [("expr",x.span)] [] (txt t)
def binary (op : String) (x y : Tree) :=
  if op == "or_else" then build "OrElse" (x.span.1,y.span.2) [x,y] [("x",x.span),("y",y.span)]
  else build "Binary" (x.span.1,y.span.2) [x,y] [("left",x.span),("right",y.span)] [] op
def ternary (op : String) (a b y : Tree) :=
  let (x,cond) := if op == "?" then (b,a) else (a,b)
  let wh := op == "when"
  build (if wh then "WhenExpr" else "Ternary") (a.span.1,y.span.2) [x,cond,y]
    [("cond",cond.span),("x",x.span),("y",y.span)] [] (if wh then "" else op)

def starts (s : String) (ts : Tokens) := ts.head?.any fun t => t.text == word s
def expect (s : String) : Tokens → Option (Token × Tokens)
  | [] => none
  | t::ts => if t.text == word s then some (t,ts) else none

abbrev Read := Nat → Tokens → Option (Tree × Tokens)

def arrayNode (start : Nat) (len : Option Tree) (el : Tree) :=
  build "ArrayType" (start,el.span.2) (len.toList ++ [el])
    ([("elem",el.span)] ++ len.toList.map (fun e => ("len",e.span)))

def poly (d n : Token) :=
  build "PolyType" (d.pos,finish n) [nameTree n] (name := txt n)

def arguments (sub : Read) (close : String) : Nat → Tokens → Option (List Tree × Option Span × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (r,rest) := expect close ts then return ([],none,r,rest)
    let spread := if close == ")" then expect ".." ts else none
    let (a,ts) ← sub 1 ((spread.map Prod.snd).getD ts)
    let (v,ts) ← if let some (_,rest) := expect "=" ts then do
      let (b,rest) ← sub 1 rest
      pure (build "FieldValue" (a.span.1,b.span.2) [a,b] [("field",a.span),("value",b.span)],rest)
      else some (a,ts)
    if let some (_,rest) := expect "," ts then
      let (vs,later,r,rest) ← arguments sub close n rest
      guard (spread.isNone || later.isNone)
      return (v::vs,spread.map (extent ∘ Prod.fst) <|> later,r,rest)
    let (r,rest) ← expect close ts
    return ([v],spread.map (extent ∘ Prod.fst),r,rest)

def args (sub : Read) (close : String) (n : Nat) (ts : Tokens) :
    Option (List Tree × Token × Tokens) := do
  let (xs,none,r,rest) ← arguments sub close n ts | none
  return (xs,r,rest)

def tagged (x : Tree) (tag : String) (selector : Option Span := some (0,0)) :=
  let .node h cs fs es := x
  Tree.node h cs (fs ++ [ThorFrontOverlay.Feature.mk tag h.span selector]) es

def wrapper (tag : String) (s : Span) (xs : List Tree)
    (selector : Option Span := some (0,0)) : Option Tree := do
  let name ← ThorFrontResolve.wrappers.lookup tag
  let callee := build "Ident" (s.1,s.1) (name := name)
  return tagged (build "Call" s (callee::xs) [("callee",callee.span)] [("args",xs.map Tree.span)]) tag selector

def expressionType : Nat → Tokens → Option (Tree × Tokens)
  | n+1,t::ts => do
    if txt t == "^" then
      let (elem,rest) ← expressionType n ts
      return (build "PointerType" (t.pos,elem.span.2) [elem] [("elem",elem.span)],rest)
    if txt t == "typeid" then return (build "TypeidType" (extent t),ts)
    if txt t == "[" then
      let (count,ts) ← if starts "]" ts then some (none,ts) else do
        let k::tail := ts | none
        if isName k then pure (some (nameTree k),tail) else do
          if ThorFrontLex.number k.text == some "integer" then
            pure (some (build "Literal" (extent k) (op := "integer")),tail)
          else
            guard (txt k == "?")
            pure (some (build "Unary" (extent k) (op := "?")),tail)
      let (_,tail) ← expect "]" ts
      let (elem,rest) ← expressionType n tail
      return (arrayNode t.pos count elem,rest)
    guard (isName t)
    if let some (_,f::rest) := expect "." ts then
      guard (isName f)
      return (build "Selector" (t.pos,finish f) [nameTree t,nameTree f]
        [("expr",extent t),("field",extent f)] [] ".",rest)
    return (nameTree t,ts)
  | _,_ => none

-- A line break before the colon can continue a ternary. Preserve an
-- explicit semicolon in the same position, including after a comment.
def continuationsAt (raw : Bytes) (base : Nat) : Tokens → Tokens
  | [] => []
  | a::ts =>
    if a.text == [59] && starts ":" ts && base ≤ a.pos && raw[a.pos-base]? == some 10 then
      continuationsAt raw base ts
    else a::continuationsAt raw base ts

def continuations (raw : Bytes) := continuationsAt raw 0

theorem continuedSpelling {raw ts t} (valid : Valid raw ts)
    (member : t ∈ continuations raw ts) (real : t.text ≠ [59]) : Spelled raw t := by
  apply (valid t _).resolve_left real
  clear valid
  unfold continuations at member
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rw [continuationsAt] at member
    split at member
    · exact List.mem_cons_of_mem a (ih member)
    · rcases List.mem_cons.mp member with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h)

def fieldExpression (sub : Read) (t : Token) (s : Span) : Option Tree := do
  guard (t.pos < s.1 && s.1 < s.2 && s.2 < finish t)
  let body := (t.text.drop (s.1-t.pos)).take (s.2-s.1)
  let tokens := continuationsAt t.text t.pos (join (← ThorFrontLex.scan body s.1))
  let (x,rest) ← sub 1 tokens
  guard (rest.isEmpty || (starts ";" rest && rest.tail.isEmpty && rest.head?.any (·.pos == s.2)))
  return x

-- Stop only at an outer separator. In particular an if-expression
-- inside parentheses is not the optional comprehension filter.
def beforeTop (keys : List String) : Nat → Tokens → Tokens
  | _,[] => []
  | level,t::ts =>
    let k := txt t
    if level == 0 && (keys.contains k || [")","]","}"].contains k) then []
    else
      let next := if ["(","[","{"].contains k then level+1
        else if [")","]","}"].contains k then level-1 else level
      t :: beforeTop keys next ts

def iterHead (xs : Tokens) (second : Bool) : Option (Tree × Span × Option Span × Tokens) := do
  let par := expect "(" xs
  let ts := (par.map Prod.snd).getD xs
  let ref := expect "&" ts
  let a::rest := (ref.map Prod.snd).getD ts | none
  guard (isName a || txt a == "_")
  let name := (ref.map fun p => unary p.1 (nameTree a)).getD (nameTree a)
  let (binding,ty,tail) ← if starts ":" rest then do
      guard (!second || par.isSome)
      let (ty,tail) ← expressionType rest.length rest.tail
      let span := ((par.map (·.1.pos)).getD name.span.1, ty.span.2)
      pure (build "FieldValue" span [name,ty] [("field",name.span),("value",ty.span)],some ty.span,tail)
    else some (name,none,rest)
  let tail ← if par.isSome then (expect ")" tail).map Prod.snd else some tail
  return (binding,name.span,ty,tail)

-- The exporter walks the generated procedure before the container type.
-- All synthetic wrappers share the span of the opening and closing tokens.
-- Ordered metadata stays attached to the generating node. A single
-- wrapper may own repeated entries at different source positions.
abbrev Props := List (String × String)

def located (key : String) (span : Span) : String × String :=
  (key,toString span.1 ++ ":" ++ toString span.2)

def comprehensionTree (ty : Option Tree) (l kw r : Token) (spread : Bool)
    (first : Tree) (key : List Tree) (value b : Tree) (a : Span) (at' : Option Span)
    (bs : List Tree) (as' : List Span) (bt : Option Span) (src : Tree) (cond : Option Tree) :=
  let span := (l.pos,finish r)
  let outputs := key ++ [value]
  let result := build "Return" (first.span.1,finish kw) outputs [] [("values",outputs.map Tree.span)]
  let base := build "Block" span [result]
  let body := match cond with
    | none => base
    | some c => build "Block" span [build "If" span [c,base] [("body",span),("cond",c.span)]]
  let roles := [("body",span),("expr",src.span)] ++ bt.toList.map (fun t => ("index_type",t)) ++
      at'.toList.map (fun t => ("value_type",t))
  let loop := build "Range" span (b::bs ++ [src,body]) roles
    [("bindings",(b::bs).map Tree.span),("names",a::as')]
  let empty := (l.pos,l.pos)
  let sig := build "ProcedureType" empty [build "Fields" empty] [("params",empty)]
  let proc := tagged (build "Procedure" span [sig,build "Block" span [loop]]
    [("body",span),("type",empty)] [("where",[])]) "ComprehensionBody"
  let start := (ty.map (·.span.1)).getD l.pos
  let parts := ty.toList.map (fun x => ("type",x.span)) ++ key.map (fun x => ("key",x.span)) ++
    [("output",value.span)] ++ cond.toList.map (fun x => ("cond",x.span))
  let callee := build "Ident" (start,start)
    (name := if spread then "__thor_comprehension_unpack" else "__thor_comprehension")
  let xs := proc::ty.toList
  let call := build "Call" (start,finish r) (callee::xs) [("callee",callee.span)] [("args",xs.map Tree.span)]
  let .node h cs fs info := tagged call "Comprehension" (some src.span)
  let attributes := [located "loop" span] ++ (if spread then [("spread","true")] else [])
  Tree.node h cs fs {info with parts,attributes}

def comprehensionOutput (sub : Read) (head : Tokens) : Option (Bool × Tree × List Tree × Tree) := do
  let spread := starts ".." head
  let (first,unused) ← sub 1 (if spread then head.tail else head)
  let (key,value,unused) ← if let some (_,more) := expect "=" unused then do
      let (v,tail) ← sub 1 more
      pure ([first],v,tail)
    else some ([],first,unused)
  guard (unused.isEmpty || (starts ";" unused && unused.tail.isEmpty))
  return (spread,first,key,value)

def comprehensionBindings (rest : Tokens) :
    Option (Tree × Span × Option Span × List Tree × List Span × Option Span × Tokens) := do
  let (b,a,at',rest) ← iterHead rest false
  let (bs,as',bt,rest) ← if let some (_,more) := expect "," rest then do
      let (b,a,t,tail) ← iterHead more true
      pure ([b],[a],t,tail)
    else some ([],[],none,rest)
  let (_,rest) ← expect "in" rest
  return (b,a,at',bs,as',bt,rest)

def comprehensionSource (ranged : Read) (rest : Tokens) : Option (Tree × Option Tree × Tokens) := do
  let input := beforeTop ["if",";"] 0 rest
  let (src,[]) ← ranged 1 input | none
  let rest := rest.drop input.length
  let rest := if starts ";" rest then rest.tail else rest
  let (cond,rest) ← if let some (_,more) := expect "if" rest then do
      let (c,tail) ← ranged 1 more
      pure (some c,tail)
    else some (none,rest)
  return (src,cond,rest)

def comprehension (sub ranged : Read) (ty : Option Tree) (l : Token) (ts : Tokens) :
    Option (Tree × Tokens) := do
  let head := beforeTop ["for"] 0 ts
  let (_,rest) ← expect "for" (ts.drop head.length)
  let kw ← (ts.drop head.length).head?
  let (spread,first,key,value) ← comprehensionOutput sub head
  let (b,a,at',bs,as',bt,rest) ← comprehensionBindings rest
  let (src,cond,rest) ← comprehensionSource ranged rest
  let (r,rest) ← expect (if txt l == "[" then "]" else "}") (if starts ";" rest then rest.tail else rest)
  return (comprehensionTree ty l kw r spread first key value b a at' bs as' bt src cond,rest)

def capacity (sub : Read) (ts : Tokens) : Option (List Tree × Token × Tokens) := do
  let (vs,rest) ← if starts ";" ts then do
      let (v,rest) ← sub 1 ts.tail
      pure ([v],rest)
    else some ([],ts)
  let (r,tail) ← expect "]" rest
  return (vs,r,tail)

def dynamicType (start : Nat) (vs : List Tree) (el : Tree) :=
  build "DynamicArrayType" (start,el.span.2) (vs ++ [el])
    (vs.map (fun v => ("capacity",v.span)) ++ [("elem",el.span)])

-- Source offsets of literal text, fields, formats and nested widths.
-- A field inside a nested f-string belongs only to that inner wrapper.
def formatStep (st next : ThorFrontLex.Interpolation) (pos start : Nat) : Props × Nat :=
  if st.skip != 0 then ([],start) else
  match st.stack, next.stack with
  | [.text _], [] | [.text _], [.field ..,.text _] =>
    ([located "literal" (start,pos)],start)
  | [.field lo [] false,.text _], [.text _] =>
    ([located "field" (lo,pos),("format","-1:-1")],pos+1)
  | [.field lo [] false,.text _], [.format _,.text _] =>
    ([located "field" (lo,pos)],pos+1)
  | [.field lo [] true,.format _,.text _], [.format _,.text _] =>
    ([located "width" (lo,pos)],start)
  | [.format _,.text _], [.text _] =>
    ([located "format" (start,pos)],pos+1)
  | _,_ => ([],start)

def formatRanges : Bytes → Nat → Nat → ThorFrontLex.Interpolation → Option Props
  | [],_,_,st => if st.stack.isEmpty then some [] else none
  | c::cs,pos,start,st => do
    let next ← ThorFrontLex.nextByte st pos c cs
    let (marks,after) := formatStep st next pos start
    return marks ++ (← formatRanges cs (pos+1) after next)

def interpolationRanges (t : Token) : Option Props := do
  let offset := if t.text[1]? == some 33 then 2 else 1
  let q::body := t.text.drop offset | none
  let pos := t.pos+offset+1
  formatRanges body pos pos (ThorFrontLex.beginString q)

abbrev TypeReader := Tokens → Option (Tree × Tokens)

-- A cast or assertion supplies a closing delimiter. Do not accept just
-- the name in Box(T), or just the qualifier in pkg.Box(T). At statement
-- level the complete type grammar is available as a fallback.
structure Readers where
  procedure : TypeReader := fun _ => none
  explicitType : TypeReader := fun _ => none

def delimitedType (more : TypeReader) (fuel : Nat) (ts : Tokens) : Option (Tree × Tokens) :=
  match expressionType fuel ts with
  | some (v,rest) => if starts ")" rest then some (v,rest) else more ts
  | none => more ts

-- In a compound type, a qualified name may be only the prefix of
-- an application. Keep the short parse for ordinary element names.
def memberType (more : TypeReader) (fuel : Nat) (ts : Tokens) : Option (Tree × Tokens) :=
  match expressionType fuel ts with
  | some (v,rest) =>
    if starts "(" rest || starts "[" rest then more ts <|> some (v,rest)
    else some (v,rest)
  | none => more ts

def atom (more : TypeReader) (ranged : Read) (sub : Read) : Tokens → Option (Tree × Tokens)
  | [] => none
  | t::ts => do
    if txt t == "$" then
      let a::rest := ts | none
      guard (isName a)
      return (poly t a,rest)
    if txt t == "cast" || txt t == "transmute" then
      let (_,tail) ← expect "(" ts
      let (ty,tail) ← delimitedType more ts.length tail
      let (_,tail) ← expect ")" tail
      let (e,tail) ← sub 8 tail
      return (build "Cast" (t.pos,e.span.2) [ty,e] [("expr",e.span),("type",ty.span)] [] (txt t),tail)
    if let some ss := ThorFrontLex.pieces t then
      let vs ← ss.mapM (fieldExpression sub t)
      let call ← wrapper "Interpolation" (extent t) vs
      let lifetime := if t.text[1]? == some 33 then [("manual_lifetime","true")] else []
      return (annotated call (lifetime ++ (← interpolationRanges t)),ts)
    if txt t == "---" then return (build "Unsafe" (extent t),ts)
    if txt t == "auto_cast" then
      let (x,rest) ← sub 8 ts
      return (build "AutoCast" (t.pos,x.span.2) [x] [("expr",x.span)],rest)
    if txt t == "map" && starts "[" ts then
      let (key,tail) ← memberType more ts.length ts.tail
      let (_,tail) ← expect "]" tail
      let (val,tail) ← memberType more ts.length tail
      return (build "MapType" (t.pos,val.span.2) [key,val] [("key",key.span),("value",val.span)],tail)
    if txt t == "context" then return (build "Implicit" (extent t) (name := "context"),ts)
    if txt t == "." then
      let f::rest := ts | none
      guard (isName f)
      return (build "ImplicitSelector" (t.pos,finish f) [nameTree f],rest)
    if txt t == "set" && starts "[" ts then
      let (ty,rest) ← sub 1 ts.tail
      let (r,rest) ← expect "]" rest
      return (← wrapper "SetType" (t.pos,finish r) [ty],rest)
    if isName t || txt t == "_" then return (nameTree t, ts)
    if txt t == "[" || txt t == "{" then
      let square := txt t == "["
      if square then
        if let some parsed := comprehension sub ranged none t ts then return parsed
      let dynamic := square && starts "dynamic" ts
      let (vs,r,rest) ← if dynamic then capacity sub ts.tail else if square && starts "?" ts then do
          let a::tail := ts | none
          let (r,tail) ← expect "]" tail
          pure ([build "Unary" (extent a) (op := "?")],r,tail)
        else args sub (if square then "]" else "}") (ts.length+1) ts
      if square && vs.length ≤ 1 then
        if let some (item,tail) := memberType more (rest.length+1) rest then
            if dynamic then
              return (dynamicType t.pos vs item,tail)
            return (arrayNode t.pos vs.head? item,tail)
      guard (!dynamic)
      return (build "Compound" (t.pos,finish r) vs [("open",extent t)] [("elems",vs.map Tree.span)],rest)
    if txt t == "#" then
      let d::tail := ts | none
      guard (finish t == d.pos)
      if txt d == "run" || txt d == "runtime" then
        let (e,rest) ← sub 8 tail
        let tag := if txt d == "run" then "Run" else "Runtime"
        return (← wrapper tag (t.pos,e.span.2) [e],rest)
      if ["config","assert","hash","load","exists","defined","caller_expression","caller_location","file","directory",
        "line","procedure","branch_location","location"].contains (txt d) then
        return (build "Directive" (t.pos,finish d) (name := txt d),tail)
      if txt d == "force_inline" || txt d == "force_no_inline" then return ← sub 8 tail
      guard (txt d == "soa" || txt d == "simd")
      return ← more (t::ts)
    if let some k := ThorFrontLex.number t.text then return (build "Literal" (extent t) (op := k),ts)
    if t.text.head? == some 39 then return (build "Literal" (extent t) (op := "rune"),ts)
    if t.text.head? == some 34 || t.text.head? == some 96 then return (build "Literal" (extent t) (op := "string"),ts)
    if txt t == "(" then
      let (x,ts) ← sub 1 ts
      let (r,ts) ← expect ")" ts
      return (build "Paren" (t.pos,finish r) [x] [("expr",x.span)],ts)
    guard (["+","-","~","!","&","**"].contains (txt t))
    let (x,ts) ← sub 8 ts
    return (unary t x,ts)

def bracket (sub : Read) (x : Tree) (ts : Tokens) : Option (Tree × Tokens) := do
  let (lo,ts) ← if starts ":" ts then some (none,ts) else do
    let (v,ts) ← sub 1 ts
    pure (some v,ts)
  if let some (_,rest) := expect ":" ts then
    let (hi,rest) ← if starts "]" rest then some (none,rest) else do
      let (v,rest) ← sub 1 rest
      pure (some v,rest)
    let (r,rest) ← expect "]" rest
    let roles := [("expr",x.span)] ++ hi.toList.map (fun v => ("high",v.span)) ++
      lo.toList.map (fun v => ("low",v.span))
    return (build "Slice" (x.span.1,finish r) ([x] ++ lo.toList ++ hi.toList) roles,rest)
  let i ← lo
  if let some (_,tail) := expect "," ts then
    let (j,tail) ← sub 1 tail
    let (r,tail) ← expect "]" tail
    return (build "MatrixIndex" (x.span.1,finish r) [x,i,j]
      [("column",j.span),("expr",x.span),("row",i.span)],tail)
  let (r,rest) ← expect "]" ts
  return (build "Index" (x.span.1,finish r) [x,i] [("expr",x.span),("index",i.span)],rest)

def suffixes (moreTypes : TypeReader) (ranged : Read) (sub : Read) : Nat → Tree → Tokens → Option (Tree × Tokens)
  | 0,_,_ => none
  | n+1,x,ts => do
    if let some (_,rest) := expect "(" ts then
      let (vs,spread,r,rest) ← arguments sub ")" (rest.length+1) rest
      let roles := [("callee",x.span)] ++ spread.toList.map (fun s => ("ellipsis",s))
      let call := build "Call" (x.span.1,finish r) (x::vs) roles [("args",vs.map Tree.span)]
      let .node row _ _ _ := x
      let value := if row.kind == "Selector" && row.op == "->" then
        build "Other" call.span [x,call] else call
      return ← suffixes moreTypes ranged sub n value rest
    if let some (l,rest) := expect "{" ts then
      let .node head _ _ _ := x
      guard (head.kind == "Ident" || head.kind == "Selector" || head.kind == "ArrayType" || head.kind == "DynamicArrayType" || head.kind == "MapType" || head.kind == "Call")
      if let some (v,tail) := comprehension sub ranged (some x) l rest then
        return ← suffixes moreTypes ranged sub n v tail
      let (vs,r,rest) ← args sub "}" (rest.length+1) rest
      let lit := build "Compound" (x.span.1,finish r) (x::vs)
        [("open",extent l),("type",x.span)] [("elems",vs.map Tree.span)]
      return ← suffixes moreTypes ranged sub n lit rest
    if let some (_,rest) := expect "[" ts then
      let (v,rest) ← bracket sub x rest
      return ← suffixes moreTypes ranged sub n v rest
    if let t::tail := ts then
      if ["or_panic","or_return","or_break","or_continue"].contains (txt t) then
        let k := if txt t == "or_panic" then "OrPanic" else if txt t == "or_return" then "OrReturn" else "OrBranch"
        return ← suffixes moreTypes ranged sub n (build k (x.span.1,finish t) [x] [("expr",x.span)]) tail
    if let some (r,rest) := expect "^" ts then
      return ← suffixes moreTypes ranged sub n (build "Deref" (x.span.1,finish r) [x] [("expr",x.span)]) rest
    if starts "." ts && starts "(" ts.tail then
      let (ty,rest) ← delimitedType moreTypes ts.length (ts.drop 2)
      let (r,rest) ← expect ")" rest
      let a := build "TypeAssertion" (x.span.1,finish r) [x,ty] [("expr",x.span),("type",ty.span)]
      return ← suffixes moreTypes ranged sub n a rest
    if let some (op,t::rest) := (expect "." ts <|> expect "->" ts) then
      if !isName t then
        guard (txt op == "." && txt t == "?")
        let ty := build "Unary" (extent t) (op := "?")
        let a := build "TypeAssertion" (x.span.1,finish t) [x,ty] [("expr",x.span),("type",ty.span)]
        return ← suffixes moreTypes ranged sub n a rest
      guard (isName t && (txt op != "->" || starts "(" rest))
      let sel := build "Selector" (x.span.1,finish t) [x,nameTree t] [("expr",x.span),("field",extent t)] [] (txt op)
      return ← suffixes moreTypes ranged sub n sel rest
    return (x,ts)


def interval (s : String) := ["..","..<","..="].contains s
def memberOp (s : String) := s == "in" || s == "not_in"

-- Only a top-level interval can extend a membership operand. Never scan
-- past the end of this arithmetic phrase, even in a range-enabled context.
def rangeAhead : Nat → Tokens → Bool
  | _,[] => false
  | depth,t::ts =>
    let s := txt t
    if depth == 0 && interval s then true
    else if depth == 0 && ["&&","||","==","!=","<",">","<=",">=","?","if","when","else",
      "do","or_else","in","not_in",",",":",";",")","]","}"].contains s then false
    else if ["(","[","{"].contains s then rangeAhead (depth+1) ts
    else if [")","]","}"].contains s then rangeAhead (depth-1) ts
    else rangeAhead depth ts

theorem branchBoundary (ts : Tokens) (i : Nat) :
    rangeAhead 0 (⟨word "else",i⟩::ts) = false ∧
    rangeAhead 0 (⟨word "do",i⟩::ts) = false := by constructor <;> rfl

def rightMin (s : String) (prec : Nat) :=
  if s == "**" || s == "or_else" then prec else prec+1

theorem association (s : String) (p : Nat) :
    rightMin s p ≤ p ↔ s = "**" ∨ s = "or_else" := by
  simp [rightMin]; split <;> simp_all

abbrev Nested := Context → Read

def step (sub : Nested) (c : Context) (x : Tree) (s : String) (prec : Nat) (ts : Tokens) :
    Option (Tree × Tokens) := do
  if ["?","if","when"].contains s then
    let (b,ts) ← sub c 1 ts
    let (_,ts) ← expect (if s == "?" then ":" else "else") ts
    let (y,ts) ← sub c 1 ts
    return (ternary s x b y,ts)
  if s == "or_else" then
    if let some (l,rest) := expect "(" ts then
      if let some (vs,r,tail) := args (sub c) ")" (rest.length+1) rest then
        if vs.length > 1 then return (binary s x (← wrapper "FallbackList" (l.pos,finish r) vs),tail)
  if memberOp s && starts "[" ts then
    let l::rest := ts | none
    if let some (vs,r,tail) := args (sub c) "]" (rest.length+1) rest then
      unless starts "{" tail || tail.head?.any (fun a => isName a && starts "{" tail.tail) do
        let list := build "Compound" (l.pos,finish r) vs [("open",extent l)] [("elems",vs.map Tree.span)]
        return (binary s x list,tail)
  if memberOp s && rangeAhead 0 ts then
    let inner := {c with stopIn := true}
    let (lo,op::ts) ← sub inner 6 ts | none
    guard (interval (txt op))
    let (hi,ts) ← sub inner 6 ts
    return (binary s x (binary (txt op) lo hi),ts)
  let rhs := if memberOp s then {c with ranges := true} else c
  let (y,ts) ← sub rhs (rightMin s prec) ts
  return (binary s x y,ts)

def tails (sub : Nested) (c : Context) (lo : Nat) :
    Nat → Tree → Tokens → Option (Tree × Tokens)
  | 0,_,_ => none
  | _+1,x,[] => some (x,[])
  | n+1,x,t::ts => do
    let s := txt t
    let p := rank c s
    if p < lo || (c.stopIn && memberOp s) then return (x,t::ts)
    let (v,rest) ← step sub c x s p ts
    tails sub c lo n v rest

theorem weaker {sub c lo n x t ts} (lt : rank c (txt t) < lo) :
    tails sub c lo (n+1) x (t::ts) = some (x,t::ts) := by simp [tails,lt]

theorem consumes {sub c lo n x t ts} (ge : lo ≤ rank c (txt t))
    (allowed : (c.stopIn && memberOp (txt t)) = false) :
    tails sub c lo (n+1) x (t::ts) =
    (step sub c x (txt t) (rank c (txt t)) ts >>= fun (v,rest) => tails sub c lo n v rest) := by
  simp [tails, Nat.not_lt.mpr ge, allowed]


-- Specification of infix continuation, independent of the loop counter.
-- A subparser is a parameter. Determinism therefore does not depend on
-- whether a right operand contains further calls or nested operators.
inductive Chain (sub : Nested) (c : Context) (lo : Nat) :
    Tree → Tokens → Tree → Tokens → Prop where
  | done (x) : Chain sub c lo x [] x []
  | stop (x t ts) (h : rank c (txt t) < lo ∨ (c.stopIn && memberOp (txt t)) = true) :
      Chain sub c lo x (t::ts) x (t::ts)
  | more {x t ts y rest z tail}
      (ge : lo ≤ rank c (txt t)) (ok : (c.stopIn && memberOp (txt t)) = false)
      (rhs : step sub c x (txt t) (rank c (txt t)) ts = some (y,rest))
      (next : Chain sub c lo y rest z tail) :
      Chain sub c lo x (t::ts) z tail

theorem sound {sub c lo n x ts z tail}
    (run : tails sub c lo n x ts = some (z,tail)) : Chain sub c lo x ts z tail := by
  induction n generalizing x ts with
  | zero => contradiction
  | succ n ih =>
    cases ts with
    | nil =>
      simp only [tails,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact .done _
    | cons t ts =>
      by_cases stop : rank c (txt t) < lo ∨ (c.stopIn && memberOp (txt t)) = true
      · have b : (decide (rank c (txt t) < lo) || (c.stopIn && memberOp (txt t))) = true := by
          simpa only [Bool.or_eq_true,decide_eq_true_eq] using stop
        simp only [tails,b,ite_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        exact .stop _ _ _ stop
      · simp only [not_or, Nat.not_lt,Bool.not_eq_true] at stop
        rw [consumes stop.1 stop.2] at run
        obtain ⟨⟨y,rest⟩,rhs,next⟩ := Option.bind_eq_some_iff.mp run
        exact .more stop.1 stop.2 rhs (ih next)

theorem enough {sub c lo x ts z tail} (h : Chain sub c lo x ts z tail) :
    ∃ k : Nat, ∀ n ≥ k, tails sub c lo n x ts = some (z,tail) := by
  induction h with
  | done => exact ⟨1, fun | 0,h => by contradiction | n+1,_ => by rw [tails]⟩
  | stop x t ts h =>
    refine ⟨1, ?_⟩
    intro n hn
    cases n with
    | zero => contradiction
    | succ n =>
      have b : (decide (rank c (txt t) < lo) || (c.stopIn && memberOp (txt t))) = true := by
        simpa only [Bool.or_eq_true,decide_eq_true_eq] using h
      simp only [tails,b,ite_true,Option.pure_def]
  | more ge ok rhs _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [consumes ge ok,rhs]
      exact h n (Nat.le_of_succ_le_succ hn)

theorem deterministic {sub c lo x ts a b u v} (ha : Chain sub c lo x ts a u)
    (hb : Chain sub c lo x ts b v) : a = b ∧ u = v := by
  obtain ⟨k,f⟩ := enough ha
  obtain ⟨m,g⟩ := enough hb
  exact Prod.mk.inj (Option.some.inj ((f (max k m) (Nat.le_max_left _ _)).symm.trans
    (g _ (Nat.le_max_right _ _))))

-- At a normal expression site, the native operator decision agrees with
-- the source guard for every listed token, including disabled operators.
theorem nativeStep {p : String × String} (known : p ∈ labels) (c : Context)
    (filter : c.filterAt = none) (line : c.later = false) (lo : Nat) :
    (lo ≤ rank c p.2 ∧ (c.stopIn && memberOp p.2) = false) ↔
    ∃ n ≥ lo, continues c p.1 n = true := by
  have eq : (p.1 == "In" || p.1 == "Not_In") = memberOp p.2 := by
    have all : labels.all (fun q => (q.1 == "In" || q.1 == "Not_In") == memberOp q.2) = true := by
      decide +kernel
    exact eq_of_beq (List.all_eq_true.mp all p known)
  simp only [continues,guardKind,filter,line,eq,agreement c known]
  cases c.stopIn <;> simp [and_comm]


def readLabels (sub : Read) (selector : Bool) : Nat → Tokens → Option (List Tree × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (colon,rest) := expect ":" ts then return ([],colon,rest)
    let t::rest := ts | none
    let cmp := ["<",">","<=",">=","==","!="].contains (txt t)
    guard (!cmp || (selector && txt t != "=="))
    let (v,more) ← sub 1 (if cmp then rest else ts)
    let label := if cmp then build "CaseComparison" (t.pos,v.span.2) [v] [("expr",v.span)] [] (txt t) else v
    if let some (_,after) := expect "," more then
      let (xs,colon,tail) ← readLabels sub selector n after
      return (label::xs,colon,tail)
    let (colon,tail) ← expect ":" more
    return ([label],colon,tail)

-- Ignore the braces of literals inside parenthesized headers.
def beforeBodyAt : Nat → Tokens → Tokens
  | _,[] => []
  | level,t::ts =>
    if level == 0 && ["{","do"].contains (txt t) then []
    else
      let next := if ["(","["].contains (txt t) then level+1
        else if [")","]"].contains (txt t) then level-1 else level
      t :: beforeBodyAt next ts

def beforeBody (ts : Tokens) : Tokens := Id.run do
  let header := beforeBodyAt 0 ts
  -- A literal in a header can be followed immediately by the actual body.
  let rest := ts.drop header.length
  if starts "{" rest then
    let elems := beforeTop [] 0 rest.tail
    let tail := rest.drop (elems.length+2)
    if starts "{" tail || starts "do" tail then return ts.take (header.length+elems.length+2)
  return header

def resultList (sub : Read) : Nat → Tokens → Option (List Tree × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (x,rest) ← sub 1 ts
    if let some (_,tail) := expect "," rest then
      let (xs,rest) ← resultList sub n tail
      return (x::xs,rest)
    return ([x],rest)

def switchArms (sub labels : Read) (selector : Bool) :
    Nat → Tokens → Option (List Tree × List Tree × Props × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (r,rest) := expect "}" ts then return ([],[],[],r,rest)
    let (kw,ts) ← expect "case" ts
    let (xs,_,ts) ← readLabels labels selector ts.length ts
    let (v,tail) ← if let some (k,rest) := expect "break" ts then do
        pure (← wrapper "SwitchBreak" (extent k) [],rest)
      else do
        let (vs,rest) ← resultList sub ts.length ts
        let first ← vs.head?
        if vs.length == 1 then pure (first,rest)
        else pure (← wrapper "SwitchResults" (first.span.1,(← vs.getLast?).span.2) vs,rest)
    guard (starts ";" tail || starts "}" tail)
    let (ys,matches',later,r,rest) ← switchArms sub labels selector n (if starts ";" tail then tail.tail else tail)
    let payload := located "case" (kw.pos,v.span.2) ::
      (xs.map fun e => located "match" e.span) ++ [located "result" v.span]
    return (v::ys,xs ++ matches',payload ++ later,r,rest)

def switchValue (sub labels : Read) (t : Token) (rest : Tokens) : Option (Tree × Tokens) := do
  let partialSwitch := txt t == "#" && starts "partial" rest
  let compileTime := txt t == "#" && !partialSwitch
  let rest := if partialSwitch then rest.drop 2 else if compileTime then rest.tail else rest
  let head := beforeBody rest
  let selector ← if head.isEmpty then some none else do
      let (x,[]) ← sub 1 head | none
      pure (some x)
  let (_,body) ← expect "{" (rest.drop head.length)
  let (vs,xs,payload,r,rest) ← switchArms sub labels selector.isSome (body.length+1) body
  guard (!vs.isEmpty)
  let tag := if compileTime then "CompileSwitchExpr" else "SwitchExpr"
  let tree ← wrapper tag (t.pos,finish r) (vs ++ selector.toList ++ xs) (selector.map Tree.span)
  return (annotated tree ((if partialSwitch then [("partial","true")] else []) ++ payload),rest)


def exprUsing (readers : Readers) : Nat → Nested
  | 0,_,_,_ => none
  | n+1,c,lo,ts => do
    let sub := exprUsing readers n
    let nested := {c with stopIn := false}
    let (x,rest) ← if starts "proc" ts || (starts "fn" ts && starts "(" ts.tail) then
        readers.procedure ts
      else if starts "switch" ts || (starts "#" ts && (starts "switch" ts.tail ||
        (starts "partial" ts.tail && starts "switch" (ts.drop 2)))) then do
        let t::tail := ts | none
        switchValue (sub nested) (sub {nested with ranges := true}) t tail
      else atom readers.explicitType (sub {nested with ranges := true}) (sub nested) ts
    let (x,rest) ← suffixes readers.explicitType (sub {nested with ranges := true}) (sub nested) (rest.length+1) x rest
    tails sub c lo (rest.length+1) x rest

def expr := exprUsing {}

-- A single interpolation token can contain a nested expression longer
-- than the surrounding token list. Charge its bytes to AST nesting fuel.
def expressionFuel (ts : Tokens) := ts.foldl (fun n t =>
  n + (if t.text.head? == some 102 && t.text[1]?.any (fun c => c == 33 || c == 34 || c == 96)
    then t.text.length else 1)) 1

def expression (ts : Tokens) := expr (expressionFuel ts) {} 1 ts



-- A type reader is passed down a level for each nested signature. Parameter
-- groups consume the colon once, even for several names with a shared type.


-- Keep each scoped marker in source order, including mixed groups. A
-- discard can accompany an owner, but cannot itself own storage.
def nameGroup : Tokens → Option (Tokens × List Nat × Tokens)
  | [] => none
  | t::ts => do
    guard (isName t || txt t == "_")
    match ts with
    | c::rest =>
      if txt c == ":" then return ([t],[],rest)
      if txt c == "," then
        let (xs,marks,tail) ← nameGroup rest
        return (t::xs,marks,tail)
      guard (txt c == "~" && isName t)
      let sep::more := rest | none
      if txt sep == ":" then return ([t],[c.pos],more)
      guard (txt sep == ",")
      let (xs,marks,tail) ← nameGroup more
      return (t::xs,c.pos::marks,tail)
    | [] => none

def unmodified : Tokens → Tokens
  | t::ts =>
    if txt t == "using" then unmodified ts
    else match ts with
      | d::rest => if txt t == "#" && ["mut","ro","any_int","no_alias","c_vararg","by_ptr","subtype"].contains (txt d)
          then unmodified rest else t::ts
      | _ => t::ts
  | [] => []

def fieldEdits : Tokens → List Edit
  | h::d::ts => if txt h == "#" && ["mut","ro"].contains (txt d)
    then (h.pos,finish d,"")::fieldEdits ts else fieldEdits (d::ts)
  | _ => []

def paramNames : Nat → Tokens → Option (List Tree × Tokens)
  | n+1,tokens => do
    let t::ts := unmodified tokens | none
    let (x,rest) ← if txt t == "$" then do
        let a::rest := ts | none
        guard (isName a)
        pure (poly t a,rest)
      else do
        guard (isName t || txt t == "_")
        pure (nameTree t,ts)
    if let some (_,tail) := expect ":" rest then return ([x],tail)
    let (_,more) ← expect "," rest
    let (xs,tail) ← paramNames n more
    return (x::xs,tail)
  | _,_ => none

def fieldNode (names : List Tree) (ty : Tree) (fallback : Option Tree := none) :=
  let start := (names.head?.getD ty).span.1
  build "Field" (start,(fallback.getD ty).span.2) (names ++ [ty] ++ fallback.toList)
    (fallback.toList.map (fun d => ("default",d.span)) ++ [("type",ty.span)])
    [("names",names.map Tree.span)]

structure Item where
  tree : Tree

abbrev StatementReader := Tokens → Option (Item × Tokens)

def plainValue (ts : Tokens) : Option (Item × Tokens) := do
  let (v,rest) ← expression ts
  return ({tree := v},rest)

def fieldFlags (source : Tokens) : List (String × String) :=
  let flags := (source.zip source.tail).filterMap fun (h,d) =>
    if txt h == "#" then some (txt d) else none
  (if flags.contains "by_ptr" then [("by_ptr","true")] else []) ++
  (if flags.contains "subtype" then [("subtype_field","true")] else [])

def fieldItems (readTy : TypeReader) (readValue : StatementReader) (endMark : String) (named : Bool) :
    Nat → Tokens → Option (List Item × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (endToken,rest) := expect endMark ts then return ([],endToken,rest)
    let (names,rest) ← if named then paramNames ts.length ts else some ([],ts)
    let source := ts.take (ts.length-rest.length)
    let modifiers := fieldEdits source
    let shorthand := named && starts ">" rest
    let edits := if shorthand then modifiers ++ [( (rest.head?.map Token.pos).getD 0 - 1,
      (rest.head?.map finish).getD 0,":=")] else modifiers
    let variadic := starts ".." rest
    let (ty,rest) ← if named && (starts "=" rest || shorthand) then some (none,rest) else do
      let (ty,rest) ← readTy rest
      pure (some ty,rest)
    let (d,rest) ← if let some (_,more) := expect (if shorthand then ">" else "=") rest then do
      guard named
      let (e,tail) ← readValue more
      pure (some e,tail)
      else some (none,rest)
    let field ← match ty with
      | some t =>
        -- Unnamed formal parameters have a zero-width blank slot.
        let ns := if named then names else [build "Ident" (t.span.1,t.span.1) (name := "_")]
        some (fieldNode ns t (d.map Item.tree))
      | none => do
        let first ← names.head?
        let v := (← d).tree
        pure (build "Field" (first.span.1,v.span.2) (names ++ [v])
          [("default",v.span)] [("names",names.map Tree.span)])
    let .node row cs fs info := field
    -- A struct tag is exported separately and is outside the Field span.
    let tag := rest.head?.filter (fun t => endMark == "}" &&
      (t.text.head? == some 96 || t.text.head? == some 34))
    let attributes := tag.toList.map (fun t => ("field_tag",txt t)) ++ fieldFlags source ++
      (if variadic then [("variadic","true")] else [])
    let f : Item := ⟨.node row cs fs {info with
      edits := edits ++ info.edits
      promoted := source.any (fun t => txt t == "using")
      attributes := attributes}⟩
    let rest := if tag.isSome then rest.tail else rest
    if let some (_,more) := expect "," rest then
      let (fs,close,tail) ← fieldItems readTy readValue endMark named n more
      return (f::fs,close,tail)
    let (close,tail) ← expect endMark rest
    return ([f],close,tail)

def fields (readTy : TypeReader) (endMark : String) (named : Bool) (fuel : Nat) (ts : Tokens) := do
  let (fs,r,rest) ← fieldItems readTy plainValue endMark named fuel ts
  return (fs.map Item.tree,r,rest)

def params (readTy : TypeReader) (ts : Tokens) : Option (Tree × Token × Tokens) := do
  let (fs,r,rest) ← fields readTy ")" (paramNames ts.length ts).isSome (ts.length+1) ts
  let span := match fs.head?, fs.getLast? with
    | some x,some _ => (x.span.1,r.pos)
    | _,_ => (r.pos,r.pos)
  return (build "Fields" span fs,r,rest)

def signatureWith (readTy : TypeReader) (readValue : StatementReader) (kw : Token) (ts : Tokens) :
    Option (Item × Tokens) := do
  let convention := ts.head?.filter (fun t => t.text.head? == some 34 || t.text.head? == some 96)
  let decorate := fun t => match convention with
    | none => t
    | some name => annotated t [("calling_convention",((txt name).drop 1 |>.dropEnd 1).toString)]
  let ts := if convention.isSome then ts.tail else ts
  let (_,ts) ← expect "(" ts
  let opening := ts.head?
  let (fs,r,ts) ← fieldItems readTy readValue ")" (paramNames ts.length ts).isSome (ts.length+1) ts
  let span := match fs.head?,fs.getLast? with
    | some a,some _ => ((opening.map Token.pos).getD a.tree.span.1,r.pos)
    | _,_ => (r.pos,r.pos)
  let args := build "Fields" span (fs.map Item.tree)
  let some (_,tail) := expect "->" ts |
    return (Item.mk (decorate (build "ProcedureType" (kw.pos,finish r) [args] [("params",args.span)])),ts)
  if let some (bang,rest) := expect "!" tail then
    let sig := build "ProcedureType" (kw.pos,finish bang) [args] [("params",args.span)]
    return (Item.mk (decorate (annotated sig [("diverging","true")])),rest)
  let (out,hi,ts) ← if let some (_,more) := expect "(" tail then do
      let (result,e,rest) ← params readTy more
      pure (result,finish e,rest)
    else do
      let (ty,rest) ← readTy tail
      pure (build "Fields" ty.span [fieldNode [] ty],ty.span.2,rest)
  return (Item.mk (decorate (build "ProcedureType" (kw.pos,hi) [args,out]
    [("params",args.span),("results",out.span)])),ts)

def signature (readTy : TypeReader) (kw : Token) (ts : Tokens) : Option (Tree × Tokens) := do
  let (s,rest) ← signatureWith readTy plainValue kw ts
  return (s.tree,rest)

def structFlags : Tokens → List String × Tokens
  | a::b::ts =>
    if txt a == "#" && ["packed","all_or_none"].contains (txt b) then
      let (more,tail) := structFlags ts
      (txt b :: more,tail)
    else ([],a::b::ts)
  | ts => ([],ts)

def typeList (readTy : TypeReader) (bits : Bool) : Nat → Tokens → Option (List Tree × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (close,tail) := expect "}" ts then return ([],close,tail)
    let (field,rest) ← if !bits then readTy ts else do
      let name::tail := ts | none
      guard (isName name || txt name == "_")
      let (_,tail) ← expect ":" tail
      let (ty,tail) ← readTy tail
      let (_,tail) ← expect "|" tail
      let (size,tail) ← expression tail
      pure (build "Field" (name.pos,size.span.2) [nameTree name,ty,size]
        [("bit_size",size.span),("type",ty.span)] [("names",[extent name])],tail)
    if let some (_,tail) := expect "," rest then
      let (others,close,tail) ← typeList readTy bits n tail
      return (field::others,close,tail)
    let (close,tail) ← expect "}" rest
    return ([field],close,tail)

def typeTree : Nat → TypeReader
  | n+1,t::ts => do
    if txt t == "typeid" then return (build "TypeidType" (extent t),ts)
    if txt t == ".." then
      let (el,tail) ← typeTree n ts
      return (build "Ellipsis" el.span [el] [("expr",el.span)],tail)
    if txt t == "matrix" then
      let (_,ts) ← expect "[" ts
      let (rows,ts) ← expression ts
      let (_,ts) ← expect "," ts
      let (cols,ts) ← expression ts
      let (_,ts) ← expect "]" ts
      let (el,tail) ← typeTree n ts
      return (build "MatrixType" (t.pos,el.span.2) [rows,cols,el]
        [("columns",cols.span),("elem",el.span),("rows",rows.span)],tail)
    if txt t == "#" && (starts "row_major" ts || starts "column_major" ts) then
      let d::tail := ts | none
      let (el,tail) ← typeTree n tail
      let node := build "HelperType" (t.pos,el.span.2) [el] [("expr",el.span)] [] (txt d)
      let tag := if txt d == "row_major" then "MatrixRowMajor" else "MatrixColumnMajor"
      return (tagged node tag,tail)
    if txt t == "#" && (starts "soa" ts || starts "simd" ts) then
      let d::tail := ts | none
      let (ty,tail) ← typeTree n tail
      let .node row cs fs info := ty
      guard (["ArrayType","DynamicArrayType"].contains row.kind)
      let tag := build "Directive" (t.pos,finish d) (name := txt d)
      let wire := {row.wire with roles := row.wire.roles ++ [("tag",tag.span)]}
      return (.node {row with wire, op := txt d} (tag::cs) fs info,tail)
    if txt t == "bit_field" then
      let (base,tail) ← typeTree n ts
      let (_,tail) ← expect "{" tail
      let (fs,r,tail) ← typeList (typeTree n) true (tail.length+1) tail
      return (build "BitFieldType" (t.pos,finish r) (base::fs)
        [("base",base.span)] [("fields",fs.map Tree.span)],tail)
    if txt t == "[" && starts "^" ts && starts "]" ts.tail then
      let (el,tail) ← typeTree n (ts.drop 2)
      return (build "MultiPointerType" (t.pos,el.span.2) [el] [("elem",el.span)],tail)
    if txt t == "distinct" then
      let (el,tail) ← typeTree n ts
      return (build "DistinctType" (t.pos,el.span.2) [el] [("type",el.span)],tail)
    if txt t == "map" then
      let (_,ts) ← expect "[" ts
      let (key,ts) ← typeTree n ts
      let (_,ts) ← expect "]" ts
      let (v,rest) ← typeTree n ts
      return (build "MapType" (t.pos,v.span.2) [key,v] [("key",key.span),("value",v.span)],rest)
    if txt t == "[" && starts "dynamic" ts then
      let (vs,_,ts) ← capacity (expr (expressionFuel ts) {}) ts.tail
      let (el,rest) ← typeTree n ts
      return (dynamicType t.pos vs el,rest)
    if txt t == "set" && starts "[" ts then
      let (ty,rest) ← typeTree n ts.tail
      let (r,rest) ← expect "]" rest
      return (← wrapper "SetType" (t.pos,finish r) [ty],rest)
    if txt t == "bit_set" && starts "[" ts then
      let (v,rest) ← expr (expressionFuel ts) {ranges := true} 1 ts.tail
      let (ys,rest) ← if starts ";" rest then do
          let (typ,tail) ← typeTree n rest.tail
          pure ([typ],tail)
        else some ([],rest)
      let (r,tail) ← expect "]" rest
      return (build "BitSetType" (t.pos,finish r) (v::ys)
        (("elem",v.span)::ys.map (fun a => ("underlying",a.span))),tail)
    if ["proc","fn"].contains (txt t) then return ← signature (typeTree n) t ts
    if txt t == "$" then
      let a::ts := ts | none
      guard (isName a)
      if let some (_,more) := expect "/" ts then
        let (spec,tail) ← typeTree n more
        return (build "PolyType" (t.pos,spec.span.2) [nameTree a,spec]
          [("specialization",spec.span)] [] "" (txt a),tail)
      return (poly t a,ts)
    if txt t == "^" then
      let (el,ts) ← typeTree n ts
      return (build "PointerType" (t.pos,el.span.2) [el] [("elem",el.span)],ts)
    if txt t == "[" then
      let (len,ts) ← if starts "]" ts then some (none,ts) else do
        let (e,tail) ← expression ts
        pure (some e,tail)
      let (_,ts) ← expect "]" ts
      let (el,ts) ← typeTree n ts
      return (arrayNode t.pos len el,ts)
    if txt t == "enum" then
      if !starts "{" ts then
        let (base,tail) ← typeTree n ts
        let (_,body) ← expect "{" tail
        let (elems,r,rest) ← args (expr (body.length+1) {}) "}" (body.length+1) body
        return (build "EnumType" (t.pos,finish r) (base::elems) [("base",base.span)]
          [("members",elems.map Tree.span)],rest)
      let (_,body) ← expect "{" ts
      let (elems,r,rest) ← args (expr (body.length+1) {}) "}" (body.length+1) body
      return (build "EnumType" (t.pos,finish r) elems [] [("members",elems.map Tree.span)],rest)
    if txt t == "struct" || txt t == "union" then
      let (ps,ts) ← if let some (_,ps) := expect "(" ts then do
          let (p,_,rest) ← params (typeTree n) ps
          pure ([p],rest)
        else some ([],ts)
      if txt t == "union" then
        let ts := if starts "#" ts && (starts "no_nil" ts.tail || starts "shared_nil" ts.tail)
          then ts.drop 2 else ts
        let (_,body) ← expect "{" ts
        let (vs,r,rest) ← typeList (typeTree n) false (body.length+1) body
        return (build "UnionType" (t.pos,finish r) (ps ++ vs) (ps.map fun a => ("params",a.span))
          [("variants",vs.map Tree.span),("where",[])],rest)
      let (flags,ts) := structFlags ts
      let (align,ts) ← if starts "#" ts && starts "align" ts.tail then do
          let input := ts.drop 2
          let align := beforeTop ["{"] 0 input
          let (x,[]) ← expression align | none
          pure ([x],input.drop align.length)
        else some ([],ts)
      let (_,body) ← expect "{" ts
      let (fs,r,rest) ← fields (typeTree n) "}" true (body.length+1) body
      let group := build "Fields" ((← body.head?).pos,r.pos) fs
      let roles := align.map (fun x => ("align",x.span)) ++ [("fields",group.span)] ++ ps.map (fun p => ("params",p.span))
      let node := build "StructType" (t.pos,finish r) (ps ++ align ++ [group]) roles [("where",[])]
      if flags.isEmpty then return (node,rest)
      let val := (if flags.contains "packed" then " #packed" else "") ++
        (if flags.contains "all_or_none" then " #all_or_none" else "")
      return (annotated node [("struct_flags",val)],rest)
    guard (isName t)
    let (head,ts) ← if let some (_,f::rest) := expect "." ts then do
        guard (isName f)
        pure (build "Selector" (t.pos,finish f) [nameTree t,nameTree f]
          [("expr",extent t),("field",extent f)] [] ".",rest)
      else some (nameTree t,ts)
    if let some (_,more) := expect "(" ts then
      let (vs,r,rest) ← args (expr (more.length+1) {}) ")" (more.length+1) more
      return (build "Call" (t.pos,finish r) (head::vs) [("callee",head.span)]
        [("args",vs.map Tree.span)],rest)
    return (head,ts)
  | _,_ => none

def boundary (ts : Tokens) := starts ";" ts || starts "}" ts

def exprList (fuel : Nat) (ts : Tokens) :=
  resultList (expr (expressionFuel ts) {}) fuel ts

def declItem (names : Tokens) (ty : Option Tree) (eq : Option Token) (xs : List Tree) :
    Option Item := do
  let start := (← names.head?).pos
  let last ← xs.getLast? <|> ty
  let tree := build "Declaration" (start,last.span.2) (names.map nameTree ++ ty.toList ++ xs)
    (ty.toList.map fun t => ("type",t.span))
    [("attributes",[]),("names",names.map extent),("values",xs.map Tree.span)]
  let mutableName := !eq.any (fun t => txt t == ":")
  let edits := eq.toList.filterMap fun e => if txt e == ">" then some (e.pos,finish e,"=") else none
  let .node r cs fs info := tree
  let separators := eq.toList.map fun t => (start,t.pos,finish t)
  return ⟨.node r cs fs {info with separators, mutableName, edits}⟩

def ret (start : Nat) (stop : Nat) (values : List Tree) : Tree :=
  build "Return" (start,stop) values [] [("values",values.map Tree.span)]

abbrev BlockReader := Bool → StatementReader

-- The type span ends before the tags. Their order and repetition in
-- source do not affect the exported flags. Mutually exclusive modes fail.
def procedureTags (sig : Tree) (ts : Tokens) : Option (Tree × Tokens) := do
  unless starts "#" ts do return (sig,ts)
  let (labels,rest) ← collect ts
  let yes := labels.contains "bounds_check"
  let no := labels.contains "no_bounds_check"
  guard (!(yes && no))
  let .node row cs fs info := sig
  let mode := if yes then 1 else if no then -1 else row.mode
  -- The exporter treats an optional allocator error as a kind of optional result.
  let tags := if labels.contains "optional_allocator_error" then ["optional_ok","optional_allocator_error"]
    else if labels.contains "optional_ok" then ["optional_ok"] else []
  return (.node {row with mode} cs fs {info with
    attributes := info.attributes ++ tags.map (fun label => (label,"true"))},rest)
where
  collect : Tokens → Option (List String × Tokens)
    | [] => some ([],[])
    | h::ts => do
      unless txt h == "#" do return ([],h::ts)
      let tag::tail := ts | none
      guard (["bounds_check","no_bounds_check","optional_ok","optional_allocator_error"].contains (txt tag))
      let (tags,rest) ← collect tail
      return (txt tag::tags,rest)

def hasResult (sig : Tree) : Bool :=
  match sig with
  | .node _ [_,.node _ (_::_) _ _] _ _ => true
  | _ => false

-- Reuse the enclosing declaration depth for nested procedure literals.
-- Types have their own structural bound, including in default arguments.
def valueReaders (sub : StatementReader) : Readers where
  explicitType := fun xs => typeTree xs.length xs
  procedure := fun xs => do
    let (v,tail) ← sub xs
    return (v.tree,tail)

def valueExpr (sub : StatementReader) (ts : Tokens) :=
  exprUsing (valueReaders sub) (expressionFuel ts) {} 1 ts

def readValue (readBody : BlockReader) (sub : StatementReader) (ts : Tokens) : Option (Item × Tokens) := do
  let kw::rest := ts | none
  if txt kw == "#" then
    if let d::tail := rest then
      if ["force_inline","force_no_inline","bounds_check","no_bounds_check"].contains (txt d) then
        let (it,after) ← sub tail
        return (⟨checkedMode it.tree (txt d)⟩,after)
  if txt kw == "proc" && starts "{" rest then
    let (xs,r,tail) ← args (expr ts.length {}) "}" rest.length rest.tail
    return ({tree := build "ProcedureGroup" (kw.pos,finish r) xs [] [("args",xs.map Tree.span)]},tail)
  if txt kw == "#" && starts "type" rest then
    let (ty,tail) ← typeTree rest.length rest.tail
    return ({tree := build "HelperType" (kw.pos,ty.span.2) [ty] [("expr",ty.span)]},tail)
  if txt kw == "[" then
    if let some (v,rest) := valueExpr sub ts then
      if boundary rest || starts "," rest || starts ")" rest then return ({tree := v},rest)
  if ["struct","union","matrix","bit_field","distinct","map","enum","bit_set","[","^"].contains (txt kw) ||
      (txt kw == "#" && (starts "row_major" rest || starts "column_major" rest)) then
    let (tree,tail) ← typeTree ts.length ts
    if txt kw == "map" && starts "{" tail then
      let (v,rest) ← valueExpr sub ts
      return ({tree := v},rest)
    return ({tree},tail)
  unless starts "fn" ts || starts "proc" ts do
    let (v,rest) ← valueExpr sub ts
    return ({tree := v},rest)
  let (head,rest) ← signatureWith (typeTree rest.length) sub kw rest
  let (terms,rest) ← if let some (_,tail) := expect "where" rest then do
      -- A leading # can belong to the condition itself, as in
      -- #defined(T). Only the suffix after the expression list is tags.
      let input := beforeTop ["{"] 0 tail
      let (xs,suffix) ← exprList input.length input
      guard (suffix.isEmpty || starts "#" suffix)
      pure (xs,tail.drop (input.length-suffix.length))
    else some ([],rest)
  let (sig,rest) ← procedureTags head.tree rest
  if let some (r,tail) := expect "---" rest then
    guard terms.isEmpty
    return (⟨build "Procedure" (kw.pos,finish r) [sig] [("type",sig.span)] [("where",[])]⟩,tail)
  unless starts "{" rest || !terms.isEmpty do return (⟨sig⟩,rest)
  let (body,rest) ← readBody (txt kw == "fn" && hasResult sig) rest
  let proc := build "Procedure" (kw.pos,body.tree.span.2) (sig::body.tree::terms)
    [("body",body.tree.span),("type",sig.span)] [("where",terms.map Tree.span)]
  return (Item.mk proc,rest)

def valueWith (readBody : BlockReader) : Nat → StatementReader
  | 0,_ => none
  | n+1,ts => readValue readBody (valueWith readBody n) ts

def literalReader (readBody : BlockReader) : Readers where
  explicitType := fun ts => typeTree ts.length ts
  procedure := fun ts => do
    let (item,rest) ← valueWith readBody ts.length ts
    return (item.tree,rest)

def scopeEdits (marks : List Nat) (v : Item) : Item :=
  let .node r cs fs info := v.tree
  let edits := marks.map (fun i => (i,i+1,"")) ++ info.edits
  ⟨.node r cs fs {info with edits}⟩

-- A selector call is serialized as an Other wrapper with both the
-- selector and its call. This is also a legal expression statement.
-- In particular, do not admit unrelated Other nodes such as jumps.
def invokeStmt (r : Row) (cs : List Tree) :=
  r.kind == "Call" || (r.kind == "Other" && match cs with
    | [.node sel _ _ _,.node call _ _ _] =>
      sel.kind == "Selector" && sel.op == "->" && call.kind == "Call" &&
      call.span == r.span && call.wire.roles.lookup "callee" == some sel.span
    | _ => false)

def simpleWith (procedure : Readers) (implicitTail : Bool) (ts : Tokens) : Option (Item × Tokens) := do
  let exprList := fun fuel (xs : Tokens) =>
    resultList (exprUsing procedure (expressionFuel xs) {}) fuel xs
  let t::tail := ts | none
  if txt t == "return" then
    if boundary tail then return (⟨ret t.pos (finish t) []⟩,tail)
    let (xs,rest) ← exprList tail.length tail
    return ({tree := ret t.pos (← xs.getLast?).span.2 xs},rest)
  if txt t == "using" then
    let (xs,rest) ← exprList tail.length tail
    return (⟨build "Using" (t.pos,(← xs.getLast?).span.2) xs [] [("values",xs.map Tree.span)]⟩,rest)
  if txt t == "break" || txt t == "continue" then
    return ({tree := build "Other" (extent t) (op := txt t)},tail)
  if let some (names,marks,rest) := nameGroup ts then
    guard (marks.isEmpty || starts "=" rest || starts ">" rest)
    if let some (eq,body) := expect ":" rest then
      if ["struct","union","matrix","bit_field","enum","distinct","bit_set","map"].any (fun k => starts k body) then
        let (ty,tail) ← typeTree body.length body
        return (← declItem names none (some eq) [ty],tail)
    let (ty,rest) ← if starts ":" rest || starts "=" rest || starts ">" rest then some (none,rest)
      else do
        let (v,tail) ← typeTree rest.length rest
        pure (some v,tail)
    if boundary rest then return (← declItem names ty none [],rest)
    let eq::tail := rest | none
    guard ([":","=",">"].contains (txt eq))
    let (xs,rest) ← exprList tail.length tail
    return (scopeEdits marks (← declItem names ty (some eq) xs),rest)
  let (lhs,rest) ← exprList ts.length ts
  if let op::more := rest then
    if ["=","+=","-=","*=","/=","%=","&=","|=","~=","%%=","&~=","<<=",">>=","||=","&&=","**="].contains (txt op) then
      let (rhs,after) ← exprList more.length more
      let tree := build "Assignment" (t.pos,(← rhs.getLast?).span.2) (lhs ++ rhs)
        [] [("lhs",lhs.map Tree.span),("rhs",rhs.map Tree.span)] (txt op)
      return ({tree},after)
  let [x] := lhs | none
  if implicitTail && starts "}" (if starts ";" rest then rest.tail else rest) then
    return ({tree := ret x.span.1 x.span.2 [x]},rest)
  let .node r cs _ _ := x
  guard (invokeStmt r cs)
  return ({tree := build "ExpressionStatement" r.span [x] [("expr",r.span)]},rest)



def simple := simpleWith {}

def conditional (kw : Token) (init : Option Item) (cond : Tree) (yes : Item) (no : Option Item) :=
  let last := (no.getD yes).tree
  let items := yes::no.toList
  let kind := if txt kw == "when" then "When" else "If"
  Item.mk (build kind (kw.pos,last.span.2) (init.toList.map Item.tree ++ cond::items.map Item.tree)
    ([("body",yes.tree.span),("cond",cond.span)] ++ no.toList.map (fun x => ("else",x.tree.span)) ++
       init.toList.map (fun x => ("init",x.tree.span))))



def initPart (ts : Tokens) : Option (Option Item × Tokens) := do
  let part := ts.takeWhile (fun t => txt t != ";")
  if part.length == ts.length then return (none,ts)
  let rest := ts.drop (part.length+1)
  if part.isEmpty then return (none,rest)
  let (x,[]) ← simple false part | none
  return (some x,rest)

structure IterationVar where
  binding : Tree
  name : Span
  ty : Option Span

def iterVar (second : Bool) (ts : Tokens) : Option (IterationVar × Tokens) := do
  let par := expect "(" ts
  let ts := (par.map Prod.snd).getD ts
  let ref := expect "&" ts
  let a::rest := (ref.map Prod.snd).getD ts | none
  guard (isName a || txt a == "_")
  let name := (ref.map fun p => unary p.1 (nameTree a)).getD (nameTree a)
  unless starts ":" rest do
    guard par.isNone
    return (⟨name,name.span,none⟩,rest)
  guard (!second || par.isSome)
  let (ty,rest) ← typeTree rest.length rest.tail
  let (s,tail) ← if let some (l,_) := par then do
      let (r,tail) ← expect ")" rest
      pure ((l.pos,finish r),tail)
    else some ((name.span.1,ty.span.2),rest)
  let binding := build "FieldValue" s [name,ty] [("field",name.span),("value",ty.span)]
  return (⟨binding,name.span,some ty.span⟩,tail)

def iteration (ts : Tokens) (lane : Bool := false) : Option (List IterationVar × Tree) := do
  let (x,ts) ← iterVar false ts
  let (ys,ts) ← if let some (_,tail) := expect "," ts then do
      let (y,after) ← iterVar true tail
      pure ([y],after)
    else some ([],ts)
  let (zs,ts) ← if lane && !ys.isEmpty && starts "," ts then do
      let (z,after) ← iterVar true ts.tail
      pure ([z],after)
    else some ([],ts)
  let (_,ts) ← expect "in" ts
  let (e,[]) ← expr (expressionFuel ts) {ranges := true} 1 ts | none
  return (x::(ys ++ zs),e)

def loopTree (kw : Token) (ts : Tokens) (body : Item) (lane : Bool := false) : Option Item := do
  let s := (kw.pos,body.tree.span.2)
  let (init,tail) ← initPart ts
  let first := init.toList.map Item.tree
  let initRole := first.map (fun y => ("init",y.span))
  if let some (vs,x) := iteration tail lane then
    let index := (vs[1]?.bind IterationVar.ty).toList.map (fun a => ("index_type",a))
    let value := (vs[0]?.bind IterationVar.ty).toList.map (fun a => ("value_type",a))
    let binds := vs.map IterationVar.binding
    let roles := [("body",body.tree.span),("expr",x.span)] ++ index ++ initRole ++ value
    return Item.mk (build "Range" s (first ++ binds ++ [x,body.tree]) roles
      [("bindings",binds.map Tree.span),("names",vs.map IterationVar.name)])
  let cond := tail.takeWhile (fun t => txt t != ";")
  let (xs,[]) ← if cond.isEmpty then some ([],[]) else do
      let (x,r) ← expression cond
      pure ([x],r)
    | none
  let rest := tail.drop (cond.length+1)
  let (post,[]) ← if rest.isEmpty then some ([],[]) else do
      let (p,r) ← simple false rest
      pure ([p],r)
    | none
  let roles := [("body",body.tree.span)] ++ xs.map (fun y => ("cond",y.span)) ++ initRole ++
    post.map (fun y => ("post",y.tree.span))
  return Item.mk (build "For" s (first ++ xs ++ post.map Item.tree ++ [body.tree]) roles)

-- A label is not a typed declaration. Do not treat a keyword after the
-- colon as its type. Label children precede the loop variables in ast.walk.
def labelled (inCase : Bool) (readStmt : StatementReader) (ts : Tokens) : Option (Item × Tokens) := do
  let t::tail := ts | none
  if inCase && txt t == "fallthrough" then return (⟨build "Other" (extent t) (op := txt t)⟩,tail)
  let x::more := tail | none
  if txt t == "break" || txt t == "continue" then
    guard (isName x)
    return (⟨build "Other" (t.pos,finish x) [nameTree x] [("label",extent x)] [] (txt t)⟩,more)
  guard (isName t && txt x == ":")
  let (it,rest) ← readStmt more
  let .node r cs fs info := it.tree
  guard (["Range","For","Switch","If","Block","TypeSwitch"].contains r.kind)
  let roles := (("label",extent t)::r.wire.roles).mergeSort (fun a b => a.1 ≤ b.1)
  let row := {r with span := (t.pos,r.span.2), wire := {r.wire with roles}}
  return (⟨.node row (nameTree t::cs) fs info⟩,rest)

def caseBody (reader : StatementReader) :
    Nat → Tokens → Option (List Item × Option Nat × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if starts "case" ts || starts "}" ts then return ([],none,ts)
    let (x,after) ← match reader ts with
      | some (x,after) => if boundary after then some (x,after) else labelled true reader ts
      | none => labelled true reader ts
    guard (boundary after)
    let semi := expect ";" after
    let (xs,stop,rest) ← caseBody reader n ((semi.map Prod.snd).getD after)
    return (x::xs,some (stop.getD ((semi.map (finish ∘ Prod.fst)).getD x.tree.span.2)),rest)

def casesOf (reader : StatementReader) :
    Nat → Tokens → Option (List Item × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (r,tail) := expect "}" ts then return ([],r,tail)
    let (kw,ts) ← expect "case" ts
    let (xs,colon,ts) ← readLabels (expr (expressionFuel ts) {ranges := true}) true ts.length ts
    let (items,stop,ts) ← caseBody reader (ts.length+1) ts
    let cs := items.map Item.tree
    let node := build "Case" (kw.pos,stop.getD (finish colon)) (xs ++ cs) [("colon",extent colon)]
      [("body",cs.map Tree.span),("types",xs.map Tree.span)]
    let (others,r,tail) ← casesOf reader n ts
    return (Item.mk node::others,r,tail)

def control (block : BlockReader) (reader : StatementReader) (kw : Token) (ts : Tokens)
    (lane : Bool := false) :
    Option (Item × Tokens) := do
  let header := beforeBody ts
  let ts := ts.drop header.length
  if txt kw == "switch" || txt kw == "#" then
    let (init,tail) ← initPart header
    let xs ← if tail.isEmpty then some [] else do
      let (x,[]) ← expression tail | none
      pure [x]
    let (l,ts) ← expect "{" ts
    let (cs,r,rest) ← casesOf reader (ts.length+1) ts
    let body := build "Block" (l.pos,finish r) (cs.map Item.tree)
    if txt kw == "switch" && init.isNone && starts "in" tail.tail then
      if let [.node row [binder,val] _ _] := xs then
        if row.kind == "Binary" && row.op == "in" then
          let assign := build "Assignment" row.span [binder,val] []
            [("lhs",[binder.span]),("rhs",[val.span])] "in"
          return (⟨build "TypeSwitch" (kw.pos,finish r) [assign,body]
            [("body",body.span),("expr",val.span)] [("names",[binder.span])]⟩,rest)
    let node := build "Switch" (kw.pos,finish r) (init.toList.map Item.tree ++ xs ++ [body])
      ([("body",body.span)] ++ xs.map (fun x => ("expr",x.span)) ++
        init.toList.map (fun y => ("init",y.tree.span)))
    let payload := cs.flatMap fun item =>
      let .node row _ _ _ := item.tree
      located "case" row.span :: ((row.wire.groups.lookup "types").getD []).map (located "match") ++
        ((row.wire.groups.lookup "body").getD []).map (located "statement")
    let out := if txt kw == "#" then
      annotated (tagged node "CompileSwitch" (xs.head?.map Tree.span)) payload else node
    return (Item.mk out,rest)
  let (yes,rest) ← if let some (_,tail) := expect "do" ts then do
      let (b,rest) ← reader tail
      pure ({tree := build "Block" b.tree.span [b.tree]},rest)
    else block false ts
  if txt kw == "for" then return (← loopTree kw header yes lane,rest)
  let (init,tail) ← initPart header
  guard (txt kw != "when" || init.isNone)
  let (cond,[]) ← expression tail | none
  if let some (_,more) := expect "else" rest then
    let (no,after) ← if starts "if" more || starts "when" more then reader more else block false more
    return (conditional kw init cond yes (some no),after)
  return (conditional kw init cond yes none,rest)

-- A contract condition ends at its entry's comma or closing brace.
-- Unlike a conditional expression it has no else arm. Only enable this
-- fallback in the attribute value itself, after ordinary parsing failed.
def contractEntry (sub : Read) : Read := fun prec ts => do
  let lhs := beforeTop ["if",","] 0 ts
  let (value,[]) ← sub prec lhs | none
  let tail := ts.drop lhs.length
  let some (_,rest) := expect "if" tail | return (value,tail)
  let .node v (callee::_) _ _ := value | none
  let .node c _ _ _ := callee
  guard (v.kind == "Call" && c.kind == "ImplicitSelector")
  let (cond,after) ← sub 1 rest
  return (binary "if" value cond,after)

def contractElement (sub : Read) : Read := fun prec ts => do
  if let key::eq::l::rest := ts then
    if txt key == "contract" && txt eq == "=" && txt l == "{" then
      let (vs,r,tail) ← args (contractEntry sub) "}" (rest.length+1) rest
      let val := build "Compound" (l.pos,finish r) vs [("open",extent l)] [("elems",vs.map Tree.span)]
      return (build "FieldValue" (key.pos,finish r) [nameTree key,val]
        [("field",extent key),("value",val.span)],tail)
  sub prec ts

def attributeArgs (ts : Tokens) :=
  let sub := expr (ts.length+1) {}
  args sub ")" (ts.length+1) ts <|> args (contractElement sub) ")" (ts.length+1) ts

def attributes : Nat → Tokens → Option (List Tree × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let some (a,rest) := expect "@" ts | return ([],ts)
    let (xs,r,tail) ← if let some (_,rest) := expect "(" rest then
        attributeArgs rest
      else do
        let name::tail := rest | none
        guard (isName name)
        pure ([nameTree name],name,tail)
    let attr := build "Attribute" (a.pos,finish r) xs [] [("elems",xs.map Tree.span)]
    let (more,tail) ← attributes n (if starts ";" tail then tail.tail else tail)
    return (attr::more,tail)

def attributed (readItem : StatementReader) (ts : Tokens) : Option (Item × Tokens) := do
  let (attrs,ts) ← attributes (ts.length+1) ts
  let (v,tail) ← readItem ts
  let .node r cs tags es := v.tree
  guard (["Declaration","Import","ForeignBlock","ForeignImport"].contains r.kind)
  let start := (← attrs.head?).span.1
  let groups := ("attributes",attrs.map Tree.span)::r.wire.groups.filter (·.1 != "attributes")
  let head := {r with span := (start,r.span.2), wire := {r.wire with groups}}
  return (⟨.node head (attrs ++ cs) tags es⟩,tail)

def stmt (block : BlockReader) (reader : StatementReader) (implicitTail : Bool)
    (ts : Tokens) : Option (Item × Tokens) := do
  let t::tail := ts | none
  if txt t == "@" then return ← attributed reader ts
  if implicitTail && txt t == "switch" then
    if let some (item,tail) := simpleWith (literalReader block) true ts then return (item,tail)
  if txt t == "#" && (starts "no_bounds_check" tail || starts "bounds_check" tail) then
    let d::more := tail | none
    let (it,after) ← reader more
    return (⟨checkedMode it.tree (txt d)⟩,after)
  if txt t == "#" && (starts "type_assert" tail || starts "no_type_assert" tail) then
    let (it,after) ← reader tail.tail
    let flag := if starts "type_assert" tail then "1" else "-1"
    return (⟨annotated it.tree [("type_assert_check",flag)]⟩,after)
  if txt t == "#" && (starts "reverse" tail || starts "unroll" tail) then
    let d::more := tail | none
    let (opts,more) ← if txt d == "unroll" && starts "(" more then do
        let (vs,_,rest) ← args (fun _ => expression) ")" more.length more.tail
        guard (!vs.isEmpty)
        pure (vs,rest)
      else some ([],more)
    let (kw,ts) ← expect "for" more
    let (it,after) ← control block reader kw ts (!opts.isEmpty)
    let .node row cs fs info := it.tree
    if txt d == "reverse" then
      guard (row.kind == "Range")
      return (⟨.node {row with op := "reverse"} cs fs info⟩,after)
    let span := (t.pos,row.span.2)
    if row.kind == "For" then
      guard (!opts.isEmpty)
      return (⟨.node {row with span} (opts ++ cs) fs info⟩,after)
    guard (row.kind == "Range")
    let roles := (("unroll_prefix",(t.pos,kw.pos))::row.wire.roles).mergeSort (fun a b => a.1 ≤ b.1)
    let head := {row with op := "unroll", span, wire := {row.wire with roles}}
    return (⟨.node head (opts ++ cs) fs info⟩,after)
  if txt t == "#" && starts "switch" tail then return ← control block reader t tail.tail
  if txt t == "{" then return ← block false ts
  if ["if","when","for","switch"].contains (txt t) then return ← control block reader t tail
  if txt t == "defer" then
    let (s,rest) ← reader tail
    return (Item.mk (build "Defer" (t.pos,s.tree.span.2) [s.tree] [("stmt",s.tree.span)]),rest)
  simpleWith (literalReader block) implicitTail ts


def statements (readStmt : Tokens → Option (Item × Tokens)) :
    Nat → Tokens → Option (List Item × Token × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some (r,rest) := expect "}" ts then return ([],r,rest)
    let (s,rest) ← match readStmt ts with
      | some (s,rest) => if boundary rest then some (s,rest) else labelled false readStmt ts
      | none => labelled false readStmt ts
    guard (boundary rest)
    let (items,r,tail) ← statements readStmt n (if starts ";" rest then rest.tail else rest)
    return (s::items,r,tail)

def blockWith (readStmt : Tokens → Option (Item × Tokens)) (ts : Tokens) :
    Option (Item × Tokens) := do
  let (l,ts) ← expect "{" ts
  let (items,r,tail) ← statements readStmt (ts.length+1) ts
  return (Item.mk (build "Block" (l.pos,finish r) (items.map Item.tree)),tail)

def statement : Nat → Bool → StatementReader
  | 0,_,_ => none
  | n+1,implicitTail,ts => stmt (fun b => blockWith (statement n b)) (statement n false) implicitTail ts

def block (fuel : Nat) (implicitTail : Bool) := blockWith (statement fuel implicitTail)

def value (fuel : Nat) := valueWith (block (fuel+1)) fuel

def importTail : Tokens → Option (Tokens × Tokens)
  | a::sep::rest => do
    guard (isName a)
    if txt sep == ";" then return ([a],sep::rest)
    guard (txt sep == ",")
    let (names,tail) ← importTail rest
    return (a::names,tail)
  | _ => none

def selection (marker : Token) (names : Tokens) : List (String × String) :=
  ("selection",toString marker.pos) :: names.flatMap fun t =>
    [("member",txt t),("offset",toString t.pos)]

def topLevel : Nat → Tokens → Option (Item × Tokens)
  | n+1,t::ts => do
    if txt t == "@" then return ← attributed (topLevel n) (t::ts)
    if txt t == "when" then
      return ← control (fun _ => blockWith (topLevel n)) (topLevel n) t ts
    if txt t == "foreign" then
      if let some (_,tail) := expect "import" ts then
        let (name,tail) := match tail with
          | a::rest => if isName a || txt a == "_" then ([nameTree a],rest) else ([],tail)
          | [] => ([],[])
        let (paths,hi,rest) ← if starts "{" tail then do
            let (vs,r,rest) ← args (expr (expressionFuel tail) {}) "}" (tail.length+1) tail.tail
            pure (vs,finish r,rest)
          else do
            let path::rest := tail | none
            guard (path.text.head? == some 34)
            pure ([build "Literal" (extent path) (op := "string")],finish path,rest)
        return (⟨build "ForeignImport" (t.pos,hi) (name ++ paths)
          [] [("attributes",[]),("paths",paths.map Tree.span)]⟩,rest)
      let a::tail := ts | none
      guard (isName a || txt a == "_")
      let (body,rest) ← blockWith (topLevel n) tail
      return (⟨build "ForeignBlock" (t.pos,body.tree.span.2) [nameTree a,body.tree] [] [("attributes",[])]⟩,rest)
    if txt t == "import" then
      let star := starts "*" ts
      let extra := if star then [("wildcard",toString ((ts.head?.map Token.pos).getD 0))] else []
      let (alias,ts) := match ts with
        | a::rest => if isName a || txt a == "_" then (some a,rest) else (none,if star then rest else ts)
        | [] => (none,[])
      let path::ts := ts | none
      guard (path.text.head? == some 34)
      let (attrs,ts) ← if let some (slash,picks) := expect "/" ts then do
          guard (!star)
          let (names,rest) ← importTail picks
          pure (selection slash names,rest)
        else some (extra,ts)
      let roles := alias.toList.map (fun a => ("alias",extent a)) ++ [("path",extent path)]
      let r := build "Import" (t.pos,finish path) [] roles [("attributes",[])]
        (txt path) ((alias.map txt).getD "")
      return ({tree := annotated r attrs},ts)
    if txt t == "#" && starts "assert" ts then return ← simple false (t::ts)
    let original := t::ts
    let (names,[],ts) ← nameGroup original | none
    if !starts ":" ts then
      -- Use the same expression grammar as a body, including anonymous
      -- callbacks and full type operands in casts and assertions.
      return ← simpleWith (literalReader (block (original.length+1))) false original
    let (eq,ts) ← expect ":" ts
    guard (isName t)
    let (v,rest) ← value ts.length ts
    if names.length > 1 && starts "," rest then
      let (vs,tail) ← exprList rest.length rest.tail
      return (← declItem names none (some eq) (v.tree::vs),tail)
    let d ← declItem names none (some eq) [v.tree]
    return (d,rest)
  | _,_ => none

def decls : Nat → Tokens → Option (List Item)
  | _,[] => some []
  | n+1,ts => do
    let (v,rest) ← topLevel (ts.length+1) ts
    -- The tokenizer does not insert a semicolon after '!'. A diverging
    -- type can end a declaration there. No other suffix gets this rule.
    let rest ← if let some (_,tail) := expect ";" rest then some tail else do
      let bang::arrow::_ := (ts.take (ts.length-rest.length)).reverse | none
      guard (txt bang == "!" && txt arrow == "->")
      pure rest
    return v::(← decls n rest)
  | _,_ => none

-- Lowerings are exported in postorder. A procedure literal also owns the
-- ProcedureType at the same byte, so mark that spelling exactly once.
def annotations (raw : Bytes) (r : Row) (literal : Bool) :
    List ThorFrontOverlay.Feature × List Edit :=
  if r.kind == "Return" && r.wire.groups.lookup "values" == some [r.span] then
    ([⟨"ImplicitReturn",r.span,some (0,0)⟩],[])
  else if (r.kind == "Procedure" || (r.kind == "ProcedureType" && !literal)) &&
      (raw.drop r.span.1).take 2 == word "fn" then
    let tag := if r.kind == "Procedure" then "PureFunction" else "PureFunctionType"
    ([⟨tag,r.span,some (0,0)⟩],[(r.span.1,r.span.1+2,"proc")])
  else ([],[])

structure Metadata where
  features : List ThorFrontOverlay.Feature := []
  edits : List Edit := []
  parts : List (Span × List (String × Span)) := []
  separators : List Separator := []
  muts : List Nat := []
  promoted : List Span := []
  extras : List (Span × String × String) := []

mutual
def marks (raw : Bytes) (literal foreign : Bool) : Tree → Metadata
  | .node r cs tags info =>
    let sub := childMarks raw (r.kind == "Procedure") (foreign || r.kind == "ForeignBlock") cs
    let attrs := if r.kind == "ForeignBlock" then ("calling_convention","c")::info.attributes
      else if foreign && r.kind == "ProcedureType" && (info.attributes.lookup "calling_convention").isNone
        then ("calling_convention","foreign")::info.attributes
      else info.attributes
    -- Child visitation can differ from parser order. Comprehensions put
    -- the container type last and their result under a synthetic return.
    let fs := if info.parts.isEmpty then sub.features else
      sub.features.mergeSort (fun a b => a.span.2 ≤ b.span.2)
    let own := annotations raw r literal
    let parts := if info.parts.isEmpty then [] else [(r.span,info.parts)]
    ⟨fs ++ tags ++ own.1, info.edits ++ sub.edits ++ own.2,
     sub.parts ++ parts, info.separators ++ sub.separators,
     if info.mutableName then r.span.1::sub.muts else sub.muts,
     if info.promoted then r.span::sub.promoted else sub.promoted,
     (attrs.map fun a => (r.span,a)) ++ sub.extras⟩
def childMarks (raw : Bytes) (literal foreign : Bool) : List Tree → Metadata
  | [] => {}
  | x::xs =>
    let a := marks raw literal foreign x
    let b := childMarks raw literal foreign xs
    ⟨a.features ++ b.features,a.edits ++ b.edits,a.parts ++ b.parts,
     a.separators ++ b.separators,a.muts ++ b.muts, a.promoted ++ b.promoted, a.extras ++ b.extras⟩
end

deriving instance DecidableEq for ThorFrontResolve.Input

structure Packet where
  input : Input
  separators : List Separator
  edits : List Edit
  extras : List (Span × String × String)
  deriving DecidableEq

-- Source comments can contribute Other nodes to the preorder numbering.
-- Count only the last adjacent group before a declaration and the first
-- group on the same line after it. A nested comment is one token.
def blockTail : Nat → Bytes → Option Bytes
  | _,[] => none
  | d,47::42::xs => blockTail (d+1) xs
  | 0,42::47::xs => some xs
  | d+1,42::47::xs => blockTail d xs
  | d,_::xs => blockTail d xs

-- scan_comment consumes the whole line but shortens only a // token's
-- trailing CR run. Leave those bytes to the horizontal trivia reader.
def lineWidth (bs : Bytes) :=
  ((bs.takeWhile (· != 10)).reverse.dropWhile (· == 13)).length

def commentTail : Bytes → Option Bytes
  | 47::47::bs => some (bs.drop (lineWidth bs))
  | 35::33::bs => some (bs.dropWhile (· != 10))
  | 47::42::bs => blockTail 0 bs
  | _ => none

def horizontal (c : Nat) := c == 32 || c == 9 || c == 13

def docGroup (trailing : Bool) (hi : Nat) :
    Nat → Bytes → Bool → Option Span → Option Span
  | 0,_,_,_ => none
  | n+1,bs,canStart,group => Id.run do
    let text := bs.dropWhile horizontal
    if text.isEmpty then return group
    if text.head? == some 10 then
      if trailing then return group
      return docGroup false hi n text.tail true
        (if ((text.tail.dropWhile horizontal).head? == some 10) then none else group)
    let some tail := commentTail text | do
      if trailing then return group
      -- A selective import ends its exported span at the path, before
      -- the selection list. Finish that line before collecting docs.
      if !canStart then
        return docGroup false hi n (text.dropWhile (· != 10)) false none
      return none
    let start := (group.map Prod.fst).getD (hi-text.length)
    let next := if canStart then some (start,hi-tail.length) else none
    return docGroup trailing hi n tail canStart next

def docsAt (raw : Bytes) (lo hi : Nat) (trailing := false) :=
  let gap := (raw.drop lo).take (hi-lo)
  (docGroup trailing hi (hi-lo+1) gap (trailing || lo == 0 || lo == ThorFrontLex.bomWidth raw) none).toList.map (build "Other" ·)

mutual
def withDocs (raw : Bytes) (lo hi : Nat) : Tree → Tree
  | .node row cs tags changes =>
    let declaration := row.kind == "Declaration" || row.kind == "Import" || row.kind == "Field"
    let pre := if declaration then docsAt raw lo row.span.1 else []
    let after := if row.kind == "Field" && raw[row.span.2]? == some 44 then row.span.2+1 else row.span.2
    let post := if declaration && row.kind != "Import" then docsAt raw after hi true else []
    let start := if row.kind == "Block" then row.span.1+1
      else if row.kind == "Fields" then lo else row.span.1
    .node row (pre ++ documented raw start row.span.2 cs ++ post) tags changes
def documented (raw : Bytes) (prior hi : Nat) : List Tree → List Tree
  | [] => []
  | x::xs =>
    let stop := (xs.head?.map (fun t => t.span.1)).getD hi
    withDocs raw prior stop x :: documented raw x.span.2 hi xs
end


-- The package reader checks whether the file is selected. Splitting
-- the header here must retain absolute byte positions in the packet.
def headerBytes : Nat → Bytes → Nat
  | 0,_ => 0
  | fuel+1,raw =>
    if (word "#+").isPrefixOf raw then
      let width := (raw.takeWhile (· != 10)).length + 1
      width + headerBytes fuel (raw.drop width)
    else 0

-- The discovery reader and syntax reader consume the same physical prefix.
-- Build decisions are separate from the byte length of the selected header.
def fileStart (raw : Bytes) :=
  let body := ThorFrontLex.headerBody raw
  ThorFrontLex.initialOffset raw + headerBytes (body.length+1) body

theorem afterHeader {raw : Bytes} {start ts t} (within : start ≤ raw.length)
    (lexed : ThorFrontLex.scan (raw.drop start) start = some ts)
    (member : t ∈ join ts) (real : t.text ≠ [59]) : Spelled raw t := by
  have cur : Cursor raw (raw.drop start) start [] := by
    refine ⟨raw.take start,?_⟩
    simp [List.take_append_drop, Nat.min_eq_left within]
  have initial := ThorFrontLex.valid cur lexed
  exact (joinValid initial t member).resolve_left real

def fileTree (raw : Bytes) (offset : Nat) (kw pkg : Token) (ds : List Item) : Tree :=
  -- parse_file captures file docs before it advances through file tags.
  let first := ThorFrontLex.initialOffset raw
  let docs := docsAt raw (ThorFrontLex.bomWidth raw) (if offset == first then kw.pos else first)
  let children := docs ++ documented raw (finish pkg) raw.length (ds.map Item.tree)
  build "File" (0,raw.length) children [("package",extent pkg)] [] "" (txt pkg)

def exportTree (raw : Bytes) (root : Tree) : Packet :=
  let wire := emit root 0 none
  let metadata := marks raw false false root
  let ids := metadata.muts
  let mutableRows := wire.zipIdx.filterMap fun (r,i) =>
    if r.kind == "Declaration" && ids.contains r.span.1 then some i else none
  let promoted := if metadata.promoted.isEmpty then [] else wire.zipIdx.filterMap fun (r,i) =>
    if r.kind == "Field" && metadata.promoted.contains r.span then some i else none
  let input : Input := ⟨wire,metadata.features,mutableRows,metadata.parts,promoted⟩
  ⟨input,metadata.separators,metadata.edits,metadata.extras⟩

def derive (raw : Bytes) : Option Packet := do
  guard (raw.all (fun c => c < 256))
  let offset := fileStart raw
  guard (offset ≤ raw.length)
  let kw::pkg::semi::ts := continuations raw (join (← ThorFrontLex.scan (raw.drop offset) offset)) | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  let ds ← decls ts.length ts
  return exportTree raw (fileTree raw offset kw pkg ds)

theorem packetOrdered {raw p} (h : derive raw = some p) :
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) := by
  unfold derive at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,ts,_,h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    apply ThorFrontOverlay.order
    exact emitOrdered _
  · contradiction

-- Grammar of complete declaration sequences. Each declaration is parsed
-- locally. The caller supplies neither a file parse nor a fuel bound.
inductive Sequence : Tokens → List Item → Prop where
  | empty : Sequence [] []
  | cons {ts sep rest d ds}
      (head : topLevel (ts.length+1) ts = some (d,sep::rest))
      (terminated : sep.text = word ";") (progress : rest.length < ts.length)
      (tail : Sequence rest ds) : Sequence ts (d::ds)

theorem sequenceTotal {ts ds} (derivation : Sequence ts ds) {fuel : Nat}
    (enough : ts.length ≤ fuel) : decls fuel ts = some ds := by
  induction derivation generalizing fuel with
  | empty => cases fuel <;> rfl
  | @cons ts sep rest d ds head terminated progress tail ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have nonempty : ts ≠ [] := by intro e; subst ts; simp at progress
      cases ts with
      | nil => contradiction
      | cons t ts =>
        have done := ih (fuel := n) (by omega)
        simp only [List.length_cons] at head
        simp [decls,head,expect,terminated,done]

theorem sourceTotal {raw : Bytes} {start scanned kw pkg semi ts ds}
    (bytes : raw.all (fun c => c < 256) = true)
    (offset : fileStart raw = start) (within : start ≤ raw.length)
    (lexed : ThorFrontLex.scan (raw.drop start) start = some scanned)
    (packet : continuations raw (join scanned) = kw::pkg::semi::ts)
    (header : txt kw = "package" ∧ isName pkg = true ∧ txt semi = ";")
    (body : Sequence ts ds) :
    derive raw = some (exportTree raw (fileTree raw start kw pkg ds)) := by
  simp [derive,bytes,offset,within,lexed,packet,header.1,header.2.1,header.2.2,
        guard,sequenceTotal body (Nat.le_refl _)]

-- The frontend selects Thor only for a .thor source without --odin.
-- On the Odin route accept the common, unextended projection. Never use
-- Thor-only rewrites as evidence for a plain Odin file.
def thorMode (name : String) (forceOdin : Bool) :=
  !forceOdin && name.length > 5 && name.endsWith ".thor"

def common (p : Packet) :=
  p.input.features.isEmpty && p.edits.isEmpty &&
  (p.extras.all fun e => !["wildcard","selection"].contains e.2.1) &&
  p.input.raw.all fun r => !["OrPanic","CaseComparison"].contains r.kind &&
    !["++","**","**="].contains r.op

def forFile (name : String) (forceOdin : Bool) (raw : Bytes) : Option Packet := do
  let p ← derive raw
  if thorMode name forceOdin then return p
  guard (common p)
  return {p with separators := []}

theorem route {name forceOdin raw p} : forFile name forceOdin raw = some p ↔
    if thorMode name forceOdin then derive raw = some p
    else ∃ source, derive raw = some source ∧ common source = true ∧
      {source with separators := []} = p := by
  cases h : thorMode name forceOdin <;>
    simp [forFile,guard,Option.bind_eq_some_iff,h]

theorem forcedOdin {name raw p} (parsed : forFile name true raw = some p) :
    p.input.features = [] ∧ p.edits = [] ∧ p.separators = [] := by
  have h := route.mp parsed
  simp [thorMode,common] at h
  obtain ⟨q,_,⟨⟨⟨f,e⟩,_⟩,_⟩,rfl⟩ := h
  exact ⟨f,e,rfl⟩

theorem fileOrdered {name forced raw p} (parsed : forFile name forced raw = some p) :
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) := by
  have h := route.mp parsed
  split at h
  · exact packetOrdered h
  · obtain ⟨q,read,_,rfl⟩ := h
    exact packetOrdered (p := q) read

def agrees (src : Bytes) (p : Packet) := decide (derive src = some p)
def checks (src : Bytes) (p : Packet) (obs : List Observation) :=
  agrees src p && ThorFrontResolve.accepts src p.input obs

theorem origin {src p obs} (ok : checks src p obs = true) :
    derive src = some p ∧ ThorFrontResolve.valid src (ThorFrontResolve.rows p.input) = true ∧
    ThorFrontResolve.observe p.input = obs := by
  simp only [checks,agrees,Bool.and_eq_true,decide_eq_true_eq,ThorFrontResolve.exact] at ok
  exact ok

theorem unique {src p q a b} (h : checks src p a = true) (h' : checks src q b = true) :
    p = q ∧ a = b := by
  have eq := Option.some.inj ((origin h).1.symm.trans (origin h').1)
  subst q
  exact ⟨rfl,(origin h).2.2.symm.trans (origin h').2.2⟩

theorem allParents {src p obs} (h : checks src p obs = true) :
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) :=
  ThorFrontResolve.ordered (origin h).2.1

theorem sourceRows {src p obs} (h : checks src p obs = true) {i : Nat} {r : Row}
    (site : (ThorFrontResolve.rows p.input)[i]? = some r) :
    let w := ThorFrontResolve.rows p.input
    let link := if r.kind == "Ident" && r.span.1 < r.span.2 then
      (ThorFrontLookup.search r.name
        ((ThorFrontFrames.lexical w w.length i).map (ThorFrontResolve.buckets p.input i))).map
        (fun c => (c.declaration,c.slot))
    else none
    obs[i]? = some (r.kind,ThorFrontFrames.lexical w w.length i,link,
      (ThorFrontResolve.links p.input)[i]?.getD ⟨[],[]⟩) := by
  simp only [checks,Bool.and_eq_true] at h
  exact ThorFrontResolve.observed h.2 site

end ThorFrontParse
