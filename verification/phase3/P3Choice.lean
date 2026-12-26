import P3Constants

/- Compile-time selection is a source operation. Keep the arms as
   original syntax until a selector has been evaluated. An undecided
   test is never permission to continue to the default. -/
namespace Production.Standard.Choice
open PartC Calls
set_option autoImplicit false

abbrev Terms := List Node
abbrev Rows := List Terms
inductive Scalar where
  | integer (n : Int)
  | flag (b : Bool)
  | text (s : Standard.Constants.Text)
  | sequence (a : Standard.Constants.Sequence)
  deriving DecidableEq

abbrev Constants := List (String × Scalar)
abbrev Evaluate := Terms → Option Scalar

def asBool : Scalar → Option Bool
  | .flag b => some b
  | _ => none

-- Mathematical integer constants are converted only at the use site.
-- For |x| >= 2, no exponent above 127 has an Odin-sized result. Deal
-- with the three exceptional bases before computing any large power.
def exactPower (x n : Int) : Option Int := do
  guard (0 ≤ n)
  if n == 0 || x == 1 then return 1
  if x == 0 then return 0
  if x == -1 then return if n % 2 == 0 then 1 else -1
  guard (n < 128 && -(2^127) ≤ x && x < 2^128)
  let value := x ^ n.toNat
  guard (-(2^127) ≤ value && value < 2^128)
  return value

def compute (op : String) (a b : Scalar) : Option Scalar :=
  match a,b with
  | .integer l,.integer r =>
    match op with
    | "+" => some (.integer (l+r))
    | "-" => some (.integer (l-r))
    | "*" => some (.integer (l*r))
    | "**" => (exactPower l r).map Scalar.integer
    | "==" => some (.flag (l == r))
    | "!=" => some (.flag (l != r))
    | "<" => some (.flag (decide (l < r)))
    | "<=" => some (.flag (decide (l ≤ r)))
    | ">" => some (.flag (decide (l > r)))
    | ">=" => some (.flag (decide (l ≥ r)))
    | _ => none
  | .text s,.integer n | .integer n,.text s =>
    if op == "*" then (Standard.Constants.times s n).map Scalar.text else none
  | .text l,.text r =>
    if op == "+" then (Standard.Constants.plus l r).map Scalar.text
    else if ["==","!="].contains op && Standard.Constants.compatible l r then
      some (.flag ((l.bytes == r.bytes) == (op == "==")))
    else none
  | .flag l,.flag r =>
    match op with
    | "==" => some (.flag (l == r))
    | "!=" => some (.flag (l != r))
    | "&&" => some (.flag (l && r))
    | "||" => some (.flag (l || r))
    | _ => none
  | _,_ => none

def prefixOp (key : String) := ["<","<=",">",">=","!="].contains key

def range (f : Evaluate) (v : Scalar) (lo hi : Terms) (closed : Bool) : Option Bool := do
  let .integer x := v | none
  let .integer l ← f lo | none
  let .integer r ← f hi | none
  return decide (l ≤ x) && (if closed then decide (x ≤ r) else decide (x < r))

def matchesOne (f : Evaluate) (selector : Option Scalar) (option : Terms) : Option Bool := do
  let x::rest := option | none
  let some value := selector | asBool (← f option)
  if prefixOp x.text then
    return ← asBool (← compute x.text value (← f rest))
  let lo := option.takeWhile (fun t => t.text != "..<" && t.text != "..=")
  if let op::hi := option.drop lo.length then
    return ← range f value lo hi (op.text == "..=")
  asBool (← compute "==" value (← f option))

def anyLabel (f : Evaluate) (v : Option Scalar) : Rows → Option Bool
  | [] => some false
  | x::xs => do
    if ← matchesOne f v x then return true
    anyLabel f v xs

structure Arm where
  labels : Rows
  body : Terms

structure Cases where
  ordered : List Arm := []
  otherwise : Option Terms := none

-- A default in the middle is still a fallback. Validate the syntactic
-- shape of all labels, but never resolve names here.
def addArm (hasSelector : Bool) (cs : Cases) (row : Terms) : Option Cases := do
  let labels := row.takeWhile (·.text != ":")
  let _::body := row.drop labels.length | none
  if labels.isEmpty then
    guard cs.otherwise.isNone
    return {cs with otherwise := some body}
  let tests := arguments labels
  guard (tests.all fun xs => xs.head?.any fun x =>
    x.text != "==" && (!prefixOp x.text || (hasSelector && xs.length > 1)))
  return {cs with ordered := ⟨tests,body⟩ :: cs.ordered}

def parseCases (hasSelector : Bool) (body : Terms) : Option Cases := do
  let []::rows := split "case" body | none
  let cs ← rows.foldlM (addArm hasSelector) {}
  return {cs with ordered := cs.ordered.reverse}

def search (test : Rows → Option Bool) (fallback : Option Terms) :
    List Arm → Option (Option Terms)
  | [] => some fallback
  | a::more =>
    match test a.labels with
    | none => none
    | some true => some (some a.body)
    | some false => search test fallback more

def pick (f : Evaluate) (selector : Terms) (cs : Cases) : Option (Option Terms) := do
  let key ← if selector.isEmpty then some none else (f selector).map some
  search (anyLabel f key) cs.otherwise cs.ordered

def tagged : Terms → Bool
  | hash::tag::_ => hash.text == "#" && tag.text == "switch"
  | _ => false

def statements (xs : Terms) : Rows := (split ";" xs).filter (!·.isEmpty)

-- Compare and calculate untyped constants before converting them to a
-- machine integer. Never use wrapping arithmetic to decide an arm.
def rank : String → Option Nat
  | "||" => some 1
  | "&&" => some 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 3
  | "in" | "not_in" => some 4
  | "+" | "-" | "++" => some 5
  | "*" => some 6
  | "**" => some 8
  | _ => none

-- The outermost power is the leftmost one. Prefix signs bind
-- outside a power, including on the right of an earlier power.
def unaryKey (op : String) := ["!","+","-"].contains op

def outer (xs : Terms) : Option (Nat × Nat) :=
  let best : Option (Nat × Nat) := xs.zipIdx.foldl (fun best (node,i) =>
    match rank node.text with
    | none => best
    | some r =>
      let unary := i == 0 || (xs[i-1]?).any (fun prev =>
        (rank prev.text).isSome || prev.text == "!" ||
          ["..","..<","..="].contains prev.text)
      if unary || best.any (fun p => p.1 < r || (p.1 == r && node.text == "**"))
      then best else some (r,i)) none
  if xs.head?.any (unaryKey ·.text) && best.any (·.1 > 7) then none else best

def ungroup : Terms → Terms
  | [x] => if x.text == "(" then x.body else [x]
  | xs => xs

def elements (xs : Terms) :=
  let rows := arguments xs
  if rows.getLast?.any List.isEmpty then rows.dropLast else rows

def membership (f : Evaluate) (x : Scalar) (xs : Terms) : Option Bool := do
  let body := ungroup xs
  if let [box] := body then
    if box.text == "[" then
      let entries ← (elements box.body).mapM f
      let matchesAll ← entries.mapM fun v => do asBool (← compute "==" x v)
      return matchesAll.contains true
  let lo := body.takeWhile fun t => !["..","..<","..="].contains t.text
  let op::hi := body.drop lo.length | none
  range f x lo hi (op.text == "..=")

def atom (env : Constants) (x : Node) : Option Scalar := do
  if x.text == "true" || x.text == "false" then return .flag (x.text == "true")
  if x.text.startsWith "\"" || x.text.startsWith "`" then
    return .text (← Standard.Constants.literal x.text)
  if x.id then return ← env.lookup x.text
  let bs := ThorFrontResolve.spelling x.text
  guard (!bs.isEmpty && bs.all Blocks.digit && (bs.length == 1 || bs.head? != some 48))
  return .integer (.ofNat (bs.foldl (fun n b => n*10 + (b-48)) 0))

-- A bound array has an established element type even if its
-- initializer was a bare literal. No empty type hole can escape.
def declare : Scalar → Option Scalar
  | .sequence a => if a.elem == .unknown then none else some (.sequence {a with flexible := false})
  | x => some x

section
open Standard.Constants

def typedCell : Scalar → Option (Kind × Cell)
  | .integer i => some (.number "int",.num i)
  | .flag b => some (.flag,.bit b)
  | .text s => if s.nominal.all (· == "string") then some (.text,.string s.bytes) else none
  | .sequence a => if a.elem == .unknown then none else some (a.type,a.cell)

def sequenceLiteral (f : Evaluate) (dim : Node) (rest : Terms) : Option Scalar := do
  if rest.isEmpty then
    let values ← (elements dim.body).mapM fun row => do typedCell (← f row)
    let k := (values.head?.map Prod.fst).getD .unknown
    guard (values.all fun (other,v) => k == other && holds k v)
    return .sequence ⟨.array,k,values.map Prod.snd,true⟩
  let [ty,body] := rest | none
  guard (body.text == "{")
  let k ← scalarType ty.text
  let values ← (elements body.body).mapM fun row => do
    let (_,v) ← typedCell (← f row)
    guard (holds k v)
    pure v
  if dim.body.isEmpty then
    return .sequence ⟨.slice none (span dim.site body.site),k,values,false⟩
  let .integer n ← f dim.body | none
  guard (0 ≤ n && n < 2^63)
  if values.isEmpty then
    return .sequence ⟨.array,k,List.replicate n.toNat (← zero k),false⟩
  guard (n.toNat == values.length)
  return .sequence ⟨.array,k,values,false⟩

def builtin (f : Evaluate) (head arg : Node) : Option Scalar := do
  guard (arg.text == "(")
  let v ← f arg.body
  if head.text == "string" then
    let .text t := v | none
    return .text {t with nominal := some "string"}
  match v with
  | .text t => return .integer t.bytes.length
  | .sequence a =>
    guard (a.elem != .unknown)
    return .integer a.content.length
  | _ => none
end

-- Grouping does not freeze a bare literal as a typed array. Traverse
-- exactly the concatenations, stopping at a different outer operator.
-- Each descent consumes at least one byte of delimiter or operator.
def fragments : Nat → Terms → Option (List Terms)
  | 0,_ => none
  | n+1,xs => do
    if let [x] := xs then
      if x.text == "(" then return ← fragments n x.body
    if let some (_,i) := outer xs then
      if (← xs[i]?).text == "++" then
        return (← fragments n (xs.take i)) ++ (← fragments n (xs.drop (i+1)))
    return [xs]

def sequences (f : Evaluate) (xs : Terms) : Option (List (Site × Standard.Constants.Sequence)) := do
  let p ← region xs
  let pieces ← fragments (p.2.2 - p.2.1 + 1) xs
  pieces.mapM fun terms => do
    let .sequence q ← f terms | none
    return (← region terms,q)

def scalarStep (env : Constants) (f : Evaluate) (xs : Terms) : Option Scalar := do
  if let some (_,i) := outer xs then
    let op := (← xs[i]?).text
    if op == "++" then
      let pieces ← sequences f xs
      return .sequence (← Standard.Constants.chain (← region xs) (pieces.map Prod.snd))
    let a ← f (xs.take i)
    if op == "in" || op == "not_in" then
      let hit ← membership f a (xs.drop (i+1))
      return .flag (hit != (op == "not_in"))
    -- Both operands of constant operators must be well typed.
    -- Only arm selection and label matching suppress name resolution.
    return ← compute op a (← f (xs.drop (i+1)))
  let x::rest := xs | none
  if x.text == "!" then return .flag (!(← asBool (← f rest)))
  if x.text == "-" || x.text == "+" then return ← compute x.text (.integer 0) (← f rest)
  if x.text == "[" then return ← sequenceLiteral f x rest
  if x.text == "len" || x.text == "string" then
    let [arg] := rest | none
    return ← builtin f x arg
  if let [dot,name] := rest then
    guard (x.id && dot.text == "." && name.id)
    return ← env.lookup (x.text ++ "." ++ name.text)
  guard rest.isEmpty
  if x.text == "(" then return ← f x.body
  atom env x

-- Classifying literals for duplicate diagnostics cannot call the
-- selector interpreter. This evaluator has no case for host work,
-- nested directives, procedure calls or reads of runtime storage.
def literalValue (env : Constants) : Nat → Evaluate
  | 0,_ => none
  | n+1,xs => scalarStep env (literalValue env n) xs

-- Duplicate ordinary constants and intersecting ranges are structural
-- errors even past the first match. Classify only static syntax here.
-- This pass cannot demand a procedure, a directive or a host evaluation.
-- Comparison predicates deliberately may overlap.
structure Interval where
  low : Int
  high : Int

structure Checked where
  intervals : List Interval := []
  flags : List Bool := []

def interval (f : Evaluate) (xs : Terms) : Option Interval := do
  let lo := xs.takeWhile fun x => x.text != "..<" && x.text != "..="
  if let op::hi := xs.drop lo.length then
    let .integer a ← f lo | none
    let .integer b ← f hi | none
    return ⟨a,if op.text == "..=" then b else b-1⟩
  let .integer x ← f xs | none
  return ⟨x,x⟩

def disjoint (a b : Interval) : Bool := decide (a.high < b.low ∨ b.high < a.low)

def verifyLabel (f : Evaluate) (seen : Checked) (xs : Terms) : Option Checked := do
  guard (!xs.any (·.text == ".."))
  if xs.head?.any (fun x => prefixOp x.text) then return seen
  if let [x] := xs then
    if x.text == "true" || x.text == "false" then
      let key := x.text == "true"
      guard (!seen.flags.contains key)
      return {seen with flags := key::seen.flags}
  let some r := interval f xs | return seen
  guard (r.low ≤ r.high && seen.intervals.all (disjoint r))
  return {seen with intervals := r::seen.intervals}

def verifyLabels (f : Evaluate) (cs : Cases) :=
  (cs.ordered.flatMap Arm.labels).foldlM (verifyLabel f) {}

-- Compare evaluated bytes, including escaped spellings, before a
-- first match can hide a later duplicate. Never run a host job here.
def uniqueText (f : Evaluate) (cs : Cases) : Bool :=
  let values := (cs.ordered.flatMap Arm.labels).filterMap fun row =>
    match f row with
    | some (.text s) => some s.bytes
    | _ => none
  decide values.Nodup

def choose (env : Constants) (f : Evaluate) (value : Bool) (xs : Terms) : Option Rows := do
  let hash::tag::more := xs | none
  guard (tagged xs && hash.site.2.2 == tag.site.2.1)
  let group ← more.getLast?
  guard (group.text == "{" && !more.dropLast.any (·.text == "{"))
  let selector := more.dropLast
  let cs ← parseCases (!selector.isEmpty) group.body
  guard (!value || cs.otherwise.isSome)
  let staticOnly := literalValue env (group.site.2.2 - group.site.2.1 + 1)
  let _ ← verifyLabels staticOnly cs
  guard (uniqueText staticOnly cs)
  let selection ← pick f selector cs
  return statements (selection.getD [])

def one (env : Constants) (f : Evaluate) (xs : Terms) : Option Terms := do
  let [row] ← choose env f true xs | none
  return row

def eval (env : Constants) : Nat → Evaluate
  | 0,_ => none
  | n+1,xs => do
    let f := eval env n
    if tagged xs then return ← f (← one env f xs)
    scalarStep env f xs

-- Validate the entire else/when skeleton independently of name
-- lookup. A known true arm suppresses later condition evaluation,
-- never delimiter checks or a trailing malformed else.
def whenShape : Nat → Terms → Bool
  | 0,_ | _,[] => false
  | n+1,kw::rest =>
    let cond := rest.takeWhile (·.text != "{")
    kw.text == "when" && !cond.isEmpty &&
      match rest.drop cond.length with
      | [_] => true
      | _::tag::no::after =>
        tag.text == "else" &&
          if no.text == "when" then whenShape n (no::after)
          else no.text == "{" && after.isEmpty
      | _ => false

-- This is the depth of a syntactic traversal, never an execution limit.
-- Inactive children do not introduce names into the surrounding scope.
def conditional (f : Evaluate) : Nat → Terms → Option Rows
  | 0,_ => none
  | n+1,kw::rest => do
    guard (whenShape (n+1) (kw::rest))
    let test := rest.takeWhile (·.text != "{")
    let yes::more := rest.drop test.length | none
    let active ← asBool (← f test)
    if active then return statements yes.body
    match more with
    | [] => return []
    | other::no::tail =>
      guard (other.text == "else")
      if no.text == "when" then return ← conditional f n (no::tail)
      guard (no.text == "{" && tail.isEmpty)
      return statements no.body
    | _ => none
  | _,[] => none

end Production.Standard.Choice
