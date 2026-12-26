/-
A second, closed reading of the structured-buffer fragment. Input is the
original ASCII byte sequence, not tokens, AST node IDs, names chosen by a
resolver or effects supplied by vet. This is an admission grammar for
already type-checked Thor. It deliberately declines other syntax.
-/
import VetReplay

deriving instance DecidableEq for VetSource.Action
deriving instance DecidableEq for VetReplay.Program

namespace ThorSource
open VetReplay

abbrev Word := List Nat
abbrev Tokens := List Word

def kw (s : String) : Word := s.toList.map Char.toNat
def digit (n : Nat) : Bool := n >= 48 && n <= 57
def letter (n : Nat) : Bool := (n >= 65 && n <= 90) || (n >= 97 && n <= 122)
def part (n : Nat) : Bool := letter n || digit n || n == 95

-- Single punctuation tokens below are their ASCII byte values.
-- For example, [91] and [93] delimit a slice and [58] denotes a colon.
-- Maximal identifier / decimal runs. Never concatenate across whitespace.
-- Newlines terminate a bare return, among other simple statements.
def finishWord (rev : Word) (acc : Tokens) := if rev.isEmpty then acc else rev.reverse :: acc

def lineEnd : Tokens → Bool
  | [] => false
  | (c::_)::_ => part c || c == 41 || c == 93 || c == 125
  | _ => false

def scan : Word → Word → Tokens → Tokens
  | [], w, ts => (finishWord w ts).reverse
  | c :: cs, w, ts =>
    if part c then scan cs (c::w) ts else
    let out := finishWord w ts
    if c == 10 && lineEnd out then scan cs [] ([59]::out)
    else if c == 32 || c == 9 || c == 10 || c == 13 then scan cs [] out
    else scan cs [] ([c]::out)

def ident : Word → Bool
  | c::cs => letter c && cs.all part
  | [] => false

def number (w : Word) : Option Nat := do
  let c :: cs := w | none
  guard (cs.length < 9 && (cs.isEmpty || c != 48) && w.all digit)
  return w.foldl (fun a n => a * 10 + (n - 48)) 0

def skip (ts : Tokens) : Tokens := ts.dropWhile (· == [59])

-- Return exactly the tokens before the matching right brace. The same
-- splitter isolates switch arms without capturing cases of inner switches.
def splitBody (arm : Bool) : Tokens → Nat → Tokens → Option (Tokens × Tokens)
  | [], _, _ => none
  | t::ts, d, acc =>
    if d == 0 && (t == [125] || (arm && t == kw "case")) then
      some (acc.reverse, if arm then t::ts else ts)
    else
      splitBody arm ts (if t == [123] then d+1 else if t == [125] then d-1 else d) (t::acc)

def braced : Tokens → Option (Tokens × Tokens)
  | [123]::ts => splitBody false ts 0 []
  | _ => none

inductive Promise where | plain | view | owner | consume | transfer
  deriving DecidableEq

structure Proc where
  name : Word
  param : Option Word
  named : Option Word
  promise : Promise
  body : Tokens

def annotation : Tokens → Option (Promise × Option Word × Tokens)
  | [64]::[40]::c::[61]::[123]::[46]::r::[40]::x::[41]::[44]::[46]::kind::ts => do
    guard (c == kw "contract")
    if r == kw "take" then
      let [125]::[41]::rest := ts | none
      guard (kind == kw "return_owned")
      return (.transfer, some x, skip rest)
    guard (r == kw "read")
    match ts with
    | [40]::y::[41]::[125]::[41]::rest =>
      guard (x == y && kind == kw "return_view")
      return (.view, some x, skip rest)
    | [125]::[41]::rest =>
      guard (kind == kw "return_owned")
      return (.owner, some x, skip rest)
    | _ => none
  | [64]::[40]::c::[61]::[123]::[46]::r::[40]::x::[41]::[125]::[41]::rest => do
    guard (c == kw "contract" && r == kw "consume")
    return (.consume,some x,skip rest)
  | ts => some (.plain, none, ts)

def element (t : Word) := t == kw "int" || t == kw "u8"

def signatureOf (ts : Tokens) : Option (Word × Option Word × Tokens) := do
  let x :: [58] :: [91] :: [93] :: args := ts | none
  let (generic, tail) ← match args with
    | [36]::t::more => do guard (t == kw "T"); pure (true,more)
    | t::more => do guard (element t); pure (false,more)
    | _ => none
  let [41] :: [45] :: [62] :: ret := tail | none
  let (out,ty,rest) ← match ret with
    | [40]::y::[58]::[91]::[93]::t::[41]::more => some (some y,t,more)
    | [91]::[93]::t::more => some (none,t,more)
    | _ => none
  guard (if generic then ty == kw "T" else element ty)
  return (x,out,rest)

-- The only admitted consuming implementation is one release of the
-- parameter. With no other effects in the body, deferring it is equivalent.
def releases (x : Word) (body : Tokens) : Bool :=
  let ts := skip body
  let rest := if ts.head? == some (kw "defer") then ts.drop 1 else ts
  match rest with
  | del::[40]::arg::[41]::after =>
    del == kw "delete" && arg == x && (skip after).isEmpty
  | _ => false

def declaration (ts : Tokens) : Option (Proc × Tokens) := do
  let (promise,formal,rest) ← annotation ts
  let name::[58]::[58]::proc::[40]::sig := rest | none
  guard (ident name && proc == kw "proc")
  if name == kw "main" then
    guard formal.isNone
    let [41]::more := sig | none
    let (body,after) ← braced more
    return (⟨name,none,none,.plain,body⟩,after)
  if let x::[58]::[91]::[93]::t::[41]::[123]::rest := sig then
    guard (element t && (promise == .plain || (promise == .consume && formal == some x)))
    let (body,after) ← braced ([123]::rest)
    guard (releases x body)
    return (⟨name,some x,none,.consume,body⟩,after)
  guard (promise != .consume)
  let (x,y,more) ← signatureOf sig
  guard (formal.isNone || formal == some x)
  let (body,after) ← braced more
  return (⟨name,some x,y,promise,body⟩,after)

def declarations : Nat → Tokens → List Proc → Option (List Proc)
  | 0, _, _ => none
  | fuel+1, ts, acc => do
    let rest := skip ts
    if rest.isEmpty then return acc
    let (p,after) ← declaration rest
    guard (!acc.any fun q => q.name == p.name)
    declarations fuel after (p::acc)

structure Frame where
  slots : List (Word × Nat) := []
  indices : List Word := []
  maps : List Nat := []
  next : Nat := 0
  helper : Bool := false
  result : Option Nat := none

def lookup (s : Frame) (name : Word) : Option Nat := s.slots.lookup name
def fresh (ps : List Proc) (s : Frame) (x : Word) : Bool :=
  ident x && (lookup s x).isNone && !(s.indices.contains x) && !(ps.any fun p => p.name == x) &&
    !["make","delete","len","int","u8","true","false"].any (fun w => x == kw w)

def bind (s : Frame) (x : Word) : Frame :=
  {s with slots := (x,s.next)::s.slots, next := s.next+1}

def resume (outer inner : Frame) : Frame := {outer with next := inner.next}

theorem bind_new (s : Frame) (x : Word) : lookup (bind s x) x = some s.next := by
  simp [lookup,bind]

theorem bind_other (s : Frame) {x y : Word} (ne : x ≠ y) :
    lookup (bind s x) y = lookup s y := by
  simp [lookup,bind,List.lookup,show (y == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm ne)]

theorem scope_restores (s inner : Frame) (x : Word) :
    lookup (resume s inner) x = lookup s x ∧ (resume s inner).next = inner.next :=
  ⟨rfl,rfl⟩

abbrev Reader := Frame → Tokens → Option (Program × Frame)
def seq (a b : Program) := match b with | .done => a | _ => .seq a b

def invoke (ps : List Proc) (read : Reader) (dst arg : Nat) (name : Word) :
    Option Program := do
  let p ← ps.find? fun p => p.name == name
  let some x := p.param | none
  let base : Frame := {helper := true}
  guard (fresh ps base x)
  let localArg := bind base x
  let entry ← match p.named with
    | none => some localArg
    | some y => do
      guard (fresh ps localArg y)
      pure {bind localArg y with result := some 1}
  let (body,_) ← read entry p.body
  match p.promise with
    | .plain => return .call dst arg body
    | .view => return .callView dst arg body
    | .owner => return .callOwner dst arg body
    | .consume => none
    | .transfer =>
      guard (p.named.isNone && decide (body = .result 0))
      return .transfer dst arg

def sliceBounds : Tokens → Option (Nat × Option Nat × Tokens) := fun ts => do
  let (lo,rest) ← match ts with
    | [58]::rest => some (0,rest)
    | n::[58]::rest => do pure (← number n,rest)
    | _ => none
  match rest with
  | [93]::after => return (lo,none,after)
  | n::[93]::after => return (lo,some (← number n),after)
  | _ => none

def value (ps : List Proc) (read : Reader) (s : Frame) (dst : Nat) :
    Tokens → Option (Program × Tokens)
  | m::[40]::[91]::[93]::t::[44]::n::[41]::panicOp::rest => do
    guard (m == kw "make" && element t && panicOp == kw "or_panic")
    let size ← number n
    guard (size > 0)
    return (.act (.make dst size),rest)
  | callee::[40]::x::[41]::rest => do
    let arg ← lookup s x
    return (← invoke ps read dst arg callee, rest)
  | x::[91]::ts => do
    let (lo,hi,rest) ← sliceBounds ts
    return (.act (.slice dst (← lookup s x) lo hi),rest)
  | x::rest => do
    let src ← lookup s x
    guard (!(s.maps.contains src) && !(s.maps.contains dst))
    return (.act (.copy dst src),rest)
  | [] => none

-- The continuation of a binding, and only that continuation, is inside
-- its scope. Defers are registered by the path that reaches the statement.
inductive Head where
  | effect (p : Program)
  | localSlot (dst : Nat) (init : Program) (automatic : Bool)
  | later (dst : Nat)

def prepend : Head → Program → Program
  | .effect p, tail => seq p tail
  | .localSlot dst init automatic, tail =>
    .scope dst (seq init (if automatic then .unwind dst tail else tail))
  | .later dst, tail => .unwind dst tail

theorem automatic_order (x : Nat) (init rest : Program) :
    prepend (.localSlot x init true) rest = .scope x (.seq init (.unwind x rest)) := rfl

theorem registration_order (x y : Nat) (rest : Program) :
    prepend (.later x) (prepend (.later y) rest) = .unwind x (.unwind y rest) := rfl

def touch (s : Frame) (x i : Word) : Option Program := do
  let slot ← lookup s x
  if s.maps.contains slot then
    let _ ← number i
    return .act (.touch slot 0)
  if s.indices.contains i then return .indexed slot
  return .act (.touch slot (← number i))

def compareEnd : Tokens → Option Tokens
  | [61]::[61]::n::ts | [33]::[61]::n::ts | [60]::[61]::n::ts | [62]::[61]::n::ts
  | [60]::n::ts | [62]::n::ts => do
    let _ ← number n
    return ts
  | _ => none

def conditional (read : Reader) (s : Frame) (ts : Tokens) :
    Option (Program × Frame × Tokens) := do
  let (cond,rest) ← match ts with
    | x::[91]::i::[93]::op => do
      let access ← touch s x i
      pure (Sum.inl access, ← compareEnd op)
    | b::more => do
      guard (b == kw "true" || b == kw "false")
      pure (Sum.inr (b == kw "true"),more)
    | _ => none
  let (left,after) ← braced rest
  let (yes,sy) ← read s left
  let outer := resume s sy
  let (no,sn,tail) ← match after with
    | e::more =>
      if e == kw "else" then do
        let (right,tail) ← braced more
        let (no,sn) ← read outer right
        pure (no,sn,tail)
      else some (Program.done,outer,after)
    | _ => some (Program.done,outer,after)
  let result := match cond with
    | .inl access => Program.seq access (.fork yes no)
    | .inr b => if b then yes else no
  return (result, resume s sn,tail)

def labels : Tokens → Option Tokens
  | n::[58]::rest => do let _ ← number n; return rest
  | n::[44]::rest => do let _ ← number n; labels rest
  | _ => none

def arms (read : Reader) : Nat → Frame → Tokens → Option Program → Option (Program × Frame × Tokens)
  | 0, _, _, _ => none
  | fuel+1, s, ts, fallback => do
    let head::tail := skip ts | none
    if head == [125] then return (fallback.getD .done,s,tail)
    guard (head == kw "case")
    let (otherwise,stmts) ← match tail with
      | [58]::rest => some (true,rest)
      | _ => do pure (false,← labels tail)
    let (body,more) ← splitBody true stmts 0 []
    let (p,t) ← read s body
    let outer := resume s t
    if otherwise then
      guard fallback.isNone
      return ← arms read fuel outer more (some p)
    let (next,u,after) ← arms read fuel outer more fallback
    return (.fork p next,u,after)

def rangeEnd (s : Frame) : Tokens → Option Tokens
  | len::[40]::x::[41]::ts => do
    guard (len == kw "len")
    let _ ← lookup s x
    return ts
  | n::ts => do let _ ← number n; return ts
  | _ => none

def control (ps : List Proc) (read : Reader) (s : Frame) (ts : Tokens) :
    Option (Program × Frame × Tokens) := do
  let head::tail := ts | none
  if head == kw "if" then return ← conditional read s tail
  if head == kw "switch" then
    let x::[91]::i::[93]::[123]::more := tail | none
    let access ← touch s x i
    let (choices,outer,rest) ← arms read 7 s more none
    return (.seq access choices,outer,rest)
  if head == kw "for" then
    let i::inWord::[48]::[46]::[46]::[60]::more := tail | none
    guard (inWord == kw "in" && fresh ps s i)
    let (body,rest) ← braced (← rangeEnd s more)
    let (p,t) ← read {s with indices := i :: s.indices} body
    return (.loop p,resume s t,rest)
  let (body,rest) ← braced ts
  let (p,t) ← read s body
  return (p,resume s t,rest)

def endStmt (ts : Tokens) := ts.isEmpty || ts.head? == some [59]

def returning (ps : List Proc) (read : Reader) (s : Frame) (ts : Tokens) :
    Option (Program × Tokens) := do
  if endStmt ts then
    if !s.helper then return (.leave,ts)
    return (.result (← s.result),ts)
  guard s.helper
  if let x::tail := ts then
    if s.result.isNone && endStmt tail then return (.result (← lookup s x),tail)
  let dst := s.result.getD s.next
  let (p,after) ← value ps read s dst ts
  return (.seq p (.result dst),after)

def releaser (ps : List Proc) (name : Word) : Bool :=
  name == kw "delete" || ps.any fun p => p.name == name && p.promise == .consume

def simple (ps : List Proc) (read : Reader) (s : Frame) (ts : Tokens) :
    Option (Head × Frame × Tokens) := do
  let head::tail := ts | none
  if head == kw "return" then
    let (p,after) ← returning ps read s tail
    return (.effect p,s,after)
  if head == kw "defer" then
    let del::[40]::x::[41]::after := tail | none
    guard (releaser ps del)
    return (.later (← lookup s x),s,after)
  if releaser ps head then
    let [40]::x::[41]::after := tail | none
    return (.effect (.act (.free (← lookup s x))),s,after)
  if head == [95] then
    let [61]::x::[91]::i::[93]::after := tail | none
    return (.effect (← touch s x i),s,after)
  match tail with
  | [91]::i::[93]::[61]::n::after =>
    let _ ← number n
    return (.effect (← touch s head i),s,after)
  | [61]::rhs =>
    let (p,after) ← value ps read s (← lookup s head) rhs
    return (.effect p,s,after)
  | _ =>
    guard (fresh ps s head)
    let (automatic,binding) := match tail with
      | [126]::rest => (true,rest)
      | _ => (false,tail)
    let [58]::op::rhs := binding | none
    guard (op == [61] || op == [62])
    if let m::[40]::mapTy::[91]::key::[93]::elem::[41]::after := rhs then
      guard (!s.helper && m == kw "make" && mapTy == kw "map" &&
        key == kw "int" && elem == kw "int")
      let next := {bind s head with maps := s.next :: s.maps}
      return (.localSlot s.next (.act (.make s.next 1)) automatic,next,after)
    let (p,after) ← value ps read s s.next rhs
    return (.localSlot s.next p automatic,bind s head,after)

def sequenceOf (ps : List Proc) : Nat → Reader
  | 0 => fun _ _ => none
  | fuel+1 => fun s ts => do
    let read := sequenceOf ps fuel
    let input := skip ts
    if input.isEmpty then return (.done,s)
    let x::_ := input | none
    let (first,t,rest) ←
      if x == [123] || x == kw "if" || x == kw "for" || x == kw "switch" then do
        let (p,t,rest) ← control ps read s input
        pure (Head.effect p,t,rest)
      else simple ps read s input
    guard (endStmt rest)
    let (tail,last) ← read t rest
    return (prepend first tail,last)

def translate (raw : List Nat) : Option Program := do
  let pkg::name::[59]::body := skip (scan raw [] []) | none
  guard (pkg == kw "package" && name == kw "main")
  let ps ← declarations 1024 body []
  let entry ← ps.find? (·.name == kw "main")
  let (p,_) ← sequenceOf ps 1024 {} entry.body
  return p

-- State the guarantee about the translation of these exact bytes. The
-- compiler and adapter can propose a program; they cannot supply this equality.
def AccessSafe (raw : List Nat) : Prop :=
  ∃ p, translate raw = some p ∧ (bounds p).Pre {} (fun _ _ => True)

def Clean (raw : List Nat) : Prop :=
  ∃ p, translate raw = some p ∧ (bounds p).Pre {} (fun t _ => VetSource.NoLeak t)

def Checked (raw : List Nat) : Prop :=
  ∃ p, translate raw = some p ∧ Guarantee p

theorem from_source {raw : List Nat} {p : Program} (source : translate raw = some p)
    (ok : Guarantee p) : Checked raw := ⟨p,source,ok⟩

theorem unique_translation {raw : List Nat} {p q : Program}
    (a : translate raw = some p) (b : translate raw = some q) : p = q :=
  Option.some.inj (a.symm.trans b)

theorem no_certificate_on_gap {raw : List Nat} (gap : translate raw = none) :
    ¬ Checked raw ∧ ¬ AccessSafe raw ∧ ¬ Clean raw := by
  simp [Checked,AccessSafe,Clean,gap]

end ThorSource
