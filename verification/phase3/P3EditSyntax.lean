import P3EditRules

namespace Production.Corrections
open PartC Native
open ThorInput (Token Tokens Bytes word)
set_option autoImplicit false

def portion (b : Bytes) (lo hi : Nat) := (b.drop lo).take (hi-lo)
def spelled (b : Bytes) (t : Token) :=
  portion b t.pos (t.pos+t.text.length) == t.text

-- Compare comments in the spaces between real tokens. Inserted line
-- terminators have no bytes. A slash in a string belongs to its token.
def white (b : Nat) := [9,10,13,32].contains b
def comment (bs : Bytes) : Bytes := ((bs.dropWhile white).reverse.dropWhile white).reverse

def trivia (b : Bytes) : Nat → Tokens → List Bytes
  | pos, [] => [comment (b.drop pos)]
  | pos,t::ts =>
    if spelled b t then
      comment (portion b pos t.pos) :: trivia b (t.pos+t.text.length) ts
    else trivia b pos ts

-- Grouping can change when an intervening import vanishes. Compare
-- each comment in order, retaining whitespace inside nested comments.
def comments : Bytes → Nat → Bool → Bytes → List Bytes
  | [],_,_,rev => if rev.isEmpty then [] else [rev.reverse]
  | 10::xs,_,true,rev => rev.reverse :: comments xs 0 false []
  | x::xs,_,true,rev => comments xs 0 true (x::rev)
  | 47::47::xs,0,false,_ => comments xs 0 true [47,47]
  | 47::42::xs,d,false,rev => comments xs (d+1) false (42::47::rev)
  | 42::47::xs,1,false,rev => (47::42::rev).reverse :: comments xs 0 false []
  | 42::47::xs,d+2,false,rev => comments xs (d+1) false (47::42::rev)
  | x::xs,0,false,rev =>
    if white x then comments xs 0 false rev else comments xs 0 false (x::rev)
  | x::xs,d+1,false,rev => comments xs (d+1) false (x::rev)

def gaps (b : Bytes) (ts : Tokens) := (trivia b 0 ts).flatMap (comments · 0 false [])

-- A rich string is one token in the containing scanner. Only recurse
-- into the actual field spans, never literal text or a quoted fill.
def fieldSemi (b : Bytes) (pos : Nat) : Nat → Token → Bool
  | 0,_ => false
  | more+1,t =>
    (ThorFrontLex.pieces t).any fun fields => fields.any fun (lo,hi) =>
      lo ≤ pos && pos < hi &&
        (ThorFrontLex.scan (portion b lo hi) lo).any fun ts =>
          ts.any fun inner =>
            (inner.pos == pos && inner.text == [59] && spelled b inner) ||
            fieldSemi b pos more inner

-- Entire spelled tokens, never substrings of identifiers, string contents
-- or synthetic newline semicolons. Several adjacent removals can be part
-- of one revision, so the legality test uses the old token boundaries.
def inside (e : Change) (t : Token) := e.lo ≤ t.pos && t.pos+t.text.length ≤ e.hi

def picks : List Bytes → Bool
  | [x] => ThorFrontLex.name x || x == [42]
  | x::[44]::more => ThorFrontLex.name x && picks more
  | _ => false

-- A bare blank import denotes intentional initialization. The same
-- underscore with a selection just suppresses the package namespace.
-- A semicolon can only terminate this edit, never absorb the next
-- declaration or statement into the discarded import.
def importRow (xs : List Bytes) : Bool := Id.run do
  let k::rest := xs | return false
  if k != word "import" then return false
  let head::tail := rest | return false
  let path := if ThorFrontLex.name head || head == [42] then tail else rest
  let p::fields := path | return false
  if !(p.head?.any fun c => c == 34 || c == 96) then return false
  let fields := if fields.getLast? == some [59] then fields.dropLast else fields
  if fields.isEmpty then return head != word "_"
  let [47]::names := fields | return false
  return picks names

def form (b : Bytes) (ts : Tokens) (e : Change) : Bool := Id.run do
  let old := portion b e.lo e.hi
  let touched := ts.filter (inside e)
  let replacement := e.text
  if e.lo == e.hi then
    return replacement == word "@(unused) " && ts.any (fun t => t.pos == e.lo)
  if old == [59] && replacement.isEmpty && touched.isEmpty then
    return ts.any (fieldSemi b e.lo b.length)
  if touched.isEmpty || ts.any (fun t =>
      (t.pos < e.lo && e.lo < t.pos+t.text.length) ||
      (t.pos < e.hi && e.hi < t.pos+t.text.length)) then return false
  if old == word "proc" then return replacement == word "fn"
  if old == word "=" then return replacement == word ">"
  if old == word ";" then return replacement.isEmpty
  let texts := touched.map Token.text
  if importRow texts then
    let some parts := ThorFrontLex.scan replacement 0 | return false
    return !parts.any (spelled replacement)
  if let [[38],name] := texts then return ThorFrontLex.name name && replacement == [95]
  let [name] := texts | do
    let [[44],last] := texts | return false
    if !ThorFrontLex.name last then return false
    let some parts := ThorFrontLex.scan replacement 0 | return false
    return !parts.any (spelled replacement)
  return ThorFrontLex.name name && (replacement == [95] || replacement == [38,95])

-- This is a necessary syntactic condition. A syntactically plausible
-- revision still has to pass the independent semantic obligations.
def replay (w : SourceWrite) (changes : List Change) : Bool := Id.run do
  unless splice w.prior 0 changes == some w.updated do return false
  let some prior := ThorFrontLex.scan w.prior 0 | return false
  let some after := ThorFrontLex.scan w.updated 0 | return false
  let actual := prior.filter (spelled w.prior)
  return authorized w.prior prior changes && changes.all (form w.prior actual) &&
    gaps w.prior prior == gaps w.updated after

def Explains (ws : Batch) (plan : Script) :=
  plan.map Prod.fst = ws.map address ∧
  ∀ w ∈ ws, ∃ es, plan.lookup (address w) = some es ∧ replay w es

end Production.Corrections
