import ThorFrontParse

/- Read emitted Odin from scratch. Operators wait for the next operator
   or closing delimiter. This is independent of the source precedence
   climber, the emitter's tree, witnesses and any source map. -/
namespace ThorPrintSyntax
open ThorInput
inductive Expr where
  | atom (text : String)
  | binary (op : String) (left right : Expr)
  | call (fn : Expr)
  | arg (call value : Expr)
  | index (base sub : Expr)
  deriving DecidableEq, Repr

inductive Tok where
  | atom (text : String)
  | op (name : String) (rank : Nat)
  | l | r | sub | stop | comma

-- Only the target dialect. In particular ** and ++ are not target infixes.
def classify (t : Token) : Option Tok := do
  let s ← ThorFrontLex.decode t.text
  match s with
  | "(" => return .l
  | ")" => return .r
  | "[" => return .sub
  | "]" => return .stop
  | "," => return .comma
  | _ =>
    let k := ThorFrontParser.rank {thor := false} s
    if k ≥ 3 then return .op s k
    guard (ThorFrontParse.isName t || ["true","false","nil"].contains s ||
      (!t.text.isEmpty && t.text.all digit) || t.text.head?.any (fun c => c == 34 || c == 96 || c == 39))
    return .atom s

abbrev Pending := List (Expr × String × Nat)
inductive Frame where
  | group (ops : Pending)
  | args (ops : Pending) (app : Expr) (first : Bool)
  | index (ops : Pending) (base : Expr)
abbrev Stack := List Frame

def reduce (level : Nat) (x : Expr) : Pending → Pending × Expr
  | [] => ([],x)
  | (y,op,n)::ops =>
    if level ≤ n then reduce level (.binary op y x) ops else ((y,op,n)::ops,x)

theorem complete (x ops) : (reduce 0 x ops).1 = [] := by
  induction ops generalizing x with
  | nil => rfl
  | cons entry ops ih => simp [reduce,ih]

theorem precedence (x y op level n ops) :
    reduce level x ((y,op,n)::ops) =
      if n < level then ((y,op,n)::ops,x) else reduce level (.binary op y x) ops := by
  rw [reduce]; split <;> split <;> first | rfl | omega

def close (ops : Pending) (x : Expr) := (reduce 0 x ops).2

def read (ops : Pending) (x : Option Expr) (stack : Stack) : List Tok → Option Expr
  | [] => match stack,x with
    | [],some a => some (close ops a)
    | _,_ => none
  | .atom s::ts => match x with
    | none => read ops (some (.atom s)) stack ts
    | some _ => none
  | .op s n::ts => match x with
    | none => none
    | some a =>
      let (rest,v) := reduce n a ops
      read ((v,s,n)::rest) none stack ts
  | .l::ts => match x with
    | none => read [] none (.group ops::stack) ts
    | some a => read [] none (.args ops (.call a) true::stack) ts
  | .r::ts => match stack,x with
    | .group prev::tail,some a => read prev (some (close ops a)) tail ts
    | .args prev app _::tail,some a => read prev (some (.arg app (close ops a))) tail ts
    | .args prev app true::tail,none =>
        if ops.isEmpty then read prev (some app) tail ts else none
    | _,_ => none
  | .comma::ts => match stack,x with
    | .args prev app _::tail,some a =>
        read [] none (.args prev (.arg app (close ops a)) false::tail) ts
    | _,_ => none
  | .sub::ts => match x with
    | some a => read [] none (.index ops a::stack) ts
    | none => none
  | .stop::ts => match stack,x with
    | .index prev base::tail,some a => read prev (some (.index base (close ops a))) tail ts
    | _,_ => none

-- A grammar for the protected operands produced by a conservative printer.
-- Each constructor composes under any preceding pending operator and suffix.
inductive Form where
  | atom (text : String)
  | binary (op : String) (level : Nat) (left right : Form)
  | index (base sub : Form)
  | invoke (fn value : Form)

def tree : Form → Expr
  | .atom s => .atom s
  | .binary op _ x y => .binary op (tree x) (tree y)
  | .index x y => .index (tree x) (tree y)
  | .invoke f x => .arg (.call (tree f)) (tree x)

def print : Form → List Tok
  | .atom s => [.atom s]
  | .binary s k x y => .l :: (print x ++ .op s k :: (print y ++ [.r]))
  | .index x y => print x ++ .sub :: (print y ++ [.stop])
  | .invoke f x => print f ++ .l :: (print x ++ [.r])

theorem operand (f ops stack tail) :
    read ops none stack (print f ++ tail) = read ops (some (tree f)) stack tail := by
  induction f generalizing ops stack tail with
  | atom => rfl
  | binary op level x y hx hy | index x y hx hy | invoke x y hx hy =>
    simp only [print,tree,List.append_assoc,List.cons_append,List.nil_append,
      hx,hy,read,close,reduce,Nat.zero_le,↓reduceIte]

theorem roundtrip (f) : read [] none [] (print f) = some (tree f) := by
  simpa only [List.append_nil,read,close,reduce] using operand f [] [] []

abbrev Decl := String × Option String × Expr

def expression (ts : Tokens) : Option Expr := do
  let semi::rev := ts.reverse | none
  guard (semi.text == [59])
  read [] none [] (← rev.reverse.mapM classify)

def declaration (raw : Bytes) : Option Decl := do
  guard (raw.all (· < 256) && (ThorFrontLex.decode raw).isSome)
  let name::colon::rest := ThorFrontParse.join (← ThorFrontLex.scan raw 0) | none
  guard (ThorFrontParse.isName name && colon.text == [58])
  let id ← ThorFrontLex.decode name.text
  match rest with
  | eq::ts =>
    if eq.text == [61] then
      guard (ThorFrontParse.finish colon == eq.pos)
      return (id,none,← expression ts)
    let sign::tail := ts | none
    guard (ThorFrontParse.isName eq && sign.text == [61])
    return (id,some (← ThorFrontLex.decode eq.text),← expression tail)
  | [] => none

def bytes (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat

-- A sufficient input condition on real lexer output, rather than the
-- result of the declaration reader. The suffix has exactly one terminator.
theorem explicit {raw ts name colon ty eq rhs semi id t f}
    (valid : raw.all (· < 256) && (ThorFrontLex.decode raw).isSome)
    (scanned : ThorFrontLex.scan raw 0 = some ts)
    (joined : ThorFrontParse.join ts = name::colon::ty::eq::(rhs ++ [semi]))
    (first : ThorFrontParse.isName name = true) (label : ThorFrontLex.decode name.text = some id)
    (ann : ThorFrontParse.isName ty = true) (typeName : ThorFrontLex.decode ty.text = some t)
    (symbols : colon.text = [58] ∧ eq.text = [61] ∧ semi.text = [59] ∧ ty.text ≠ [61])
    (body : rhs.mapM classify = some (print f)) :
    declaration raw = some (id,some t,tree f) := by
  obtain ⟨c,e,s,ne⟩ := symbols
  simp [declaration,valid,scanned,joined,first,label,ann,typeName,c,e,guard,expression,ne,s,body,roundtrip]

theorem inferred {raw ts name colon eq rhs semi id f}
    (valid : raw.all (· < 256) && (ThorFrontLex.decode raw).isSome)
    (scanned : ThorFrontLex.scan raw 0 = some ts)
    (joined : ThorFrontParse.join ts = name::colon::eq::(rhs ++ [semi]))
    (first : ThorFrontParse.isName name = true) (label : ThorFrontLex.decode name.text = some id)
    (symbols : colon.text = [58] ∧ eq.text = [61] ∧ semi.text = [59])
    (adjacent : ThorFrontParse.finish colon = eq.pos)
    (body : rhs.mapM classify = some (print f)) :
    declaration raw = some (id,none,tree f) := by
  obtain ⟨c,e,s⟩ := symbols
  simp [declaration,valid,scanned,joined,first,label,adjacent,c,e,guard,expression,s,body,roundtrip]

end ThorPrintSyntax
