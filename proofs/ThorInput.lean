import ThorFrontLex

/-
Independent reader for a closed assignment and early-return grammar. The only
inputs are bytes, including trivia. There are no producer-supplied types,
token boundaries, declaration keys or expression trees. Offset zero is the
first byte. Names in the trace designate declaration slots, not spellings.

Terms denote syntax and types, not an evaluation schedule. In particular
a signed index in Thor is not interchangeable with the same Odin spelling.
-/
namespace ThorInput

-- Keep the initial cursor arguments of the scalar readers. In particular
-- package headers start at an absolute byte offset after the active tags.
def scan (raw : Bytes) (p : Nat) (w : Bytes) (ts : Tokens) :=
  ThorFrontLex.lex raw p w ts .code

theorem packetScan (raw : Bytes) (p : Nat) : scan raw p [] [] = ThorFrontLex.scan raw p := rfl


-- Match multi-byte operators only at adjacent positions. Reject Odin
-- increment/decrement and the uninitialized marker, outside this grammar.
def op (a b : Nat) : Tokens → Option Tokens
  | x::y::ts => if x.text == [a] && y.text == [b] && x.pos+1 == y.pos then some ts else none
  | _ => none

def pop (s : Bytes) : Tokens → Option Tokens
  | t::ts => if t.text == s then some ts else none
  | [] => none

inductive Ty where
  | int | slice | cell
  deriving DecidableEq, Repr

structure Local where
  name : Bytes
  id : Nat
  ty : Ty
  writable : Bool
  frame : Nat
  position : Nat
  localBinding : Bool
  deriving Repr

abbrev Env := List Local
def resolve (n : Bytes) : Env → Option Local
  | [] => none
  | x::xs => if x.name == n then some x else resolve n xs

theorem nearest (n : Bytes) (x : Local) (xs : Env) (h : x.name = n) :
    resolve n (x::xs) = some x := by simp [resolve,h]

theorem declared {n : Bytes} {x : Local} {xs : Env} (h : resolve n xs = some x) :
    x ∈ xs ∧ x.name = n := by
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    simp only [resolve] at h
    split at h
    · cases h; simp_all
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

-- Keep uses and source offsets for diagnostics even when normalized
-- operations on opposite sides of the translation use different spans.
inductive Term where
  | literal (digits : Bytes)
  | localRef (id : Nat)
  | neg (operand : Term)
  | subscript (id : Nat) (index : Term)
  | call (name : Bytes) (operand : Term)
  | replace (name : Bytes) (cell value : Nat)
  deriving DecidableEq, Repr

structure Expr where
  tree : Term
  locations : List Nat
  deriving Repr

-- No signatures come from the compiler. A call can only reference
-- a previously parsed top-level body of one of these two shapes.
structure Signatures where
  scalar : List Bytes
  writer : List Bytes
  deriving Repr

def sourceSlice (env : Env) (id : Nat) : Bool :=
  env.any fun x => x.id == id && x.writable && x.ty == .slice

def replaceable (env : Env) (id : Nat) : Bool :=
  env.any fun x => x.id == id && x.localBinding && x.writable && x.ty == .slice

def readInt (native : Bool) (env : Env) (calls : Signatures) :
    Nat → Tokens → Option (Expr × Tokens)
  | 0, _ | _, [] => none
  | fuel+1, t::ts => do
    if t.text == [40] then
      let (e,r) ← readInt native env calls fuel ts
      return (e, ← pop [41] r)
    if t.text == [45] then
      guard ((op 45 45 (t::ts)).isNone)
      let (e,r) ← readInt native env calls fuel ts
      return (⟨.neg e.tree,t.pos::e.locations⟩,r)
    if t.text.all digit then
      guard (!t.text.isEmpty && t.text.length ≤ 9 && (t.text.length == 1 || t.text.head? != some 48))
      return (⟨.literal t.text,[t.pos]⟩,ts)
    if let some x := resolve t.text env then
      if x.ty == .int then return (⟨.localRef x.id,[t.pos]⟩,ts)
      guard (x.ty == .slice)
      let (idx,r) ← readInt native env calls fuel (← pop [91] ts)
      -- Native syntax is equivalent for this direct form only when
      -- normalization cannot change the selected element.
      if native then
        let .literal _ := idx.tree | none
      return (⟨.subscript x.id idx.tree,t.pos::idx.locations⟩, ← pop [93] r)
    if calls.writer.contains t.text then
      let x::comma::y::r ← pop [38] (← pop [40] ts) | none
      guard (comma.text == [44])
      let a ← resolve x.text env
      let b ← resolve y.text env
      guard (replaceable env a.id && sourceSlice env b.id)
      return (⟨.replace t.text a.id b.id,[t.pos,x.pos,y.pos]⟩, ← pop [41] r)
    guard (calls.scalar.contains t.text)
    let (arg,r) ← readInt native env calls fuel (← pop [40] ts)
    return (⟨.call t.text arg.tree,t.pos::arg.locations⟩, ← pop [41] r)

-- Independent typing judgment on the operand tree. A slot is visible only
-- if looking up its name now would reach that very declaration. Presence
-- in the surrounding stack alone would wrongly admit a shadowed binding.
def visible (env : Env) (ty : Ty) (id : Nat) : Bool :=
  env.any fun x => x.id == id && x.ty == ty &&
    (resolve x.name env).any (·.id == id)

inductive Integer (env : Env) (calls : Signatures) : Term → Prop where
  | literal {ds} : ds ≠ [] → (∀ c ∈ ds, digit c = true) → Integer env calls (.literal ds)
  | scalar {i} : visible env .int i = true → Integer env calls (.localRef i)
  | neg {e} : Integer env calls e → Integer env calls (.neg e)
  | subscript {i e} : visible env .slice i = true → Integer env calls e →
      Integer env calls (.subscript i e)
  | call {f e} : f ∈ calls.scalar → resolve f env = none → Integer env calls e →
      Integer env calls (.call f e)
  | replace {f i j} : f ∈ calls.writer → resolve f env = none →
      visible env .slice i = true → replaceable env i = true →
      visible env .slice j = true → sourceSlice env j = true →
      Integer env calls (.replace f i j)

def integer (env : Env) (calls : Signatures) : Term → Bool
  | .literal ds => !ds.isEmpty && ds.all digit
  | .localRef i => visible env .int i
  | .neg e => integer env calls e
  | .subscript i e => visible env .slice i && integer env calls e
  | .call f e => calls.scalar.contains f && (resolve f env).isNone && integer env calls e

  | .replace f i j => calls.writer.contains f && (resolve f env).isNone &&
      visible env .slice i && replaceable env i && visible env .slice j && sourceSlice env j

theorem integer_sound {env calls t} (ok : integer env calls t = true) : Integer env calls t := by
  induction t with
  | literal ds =>
    simp [integer,List.all_eq_true] at ok
    exact .literal ok.1 ok.2
  | localRef i => exact .scalar ok
  | neg _ ih => exact .neg (ih ok)
  | subscript _ _ ih =>
    simp only [integer, Bool.and_eq_true] at ok
    exact .subscript ok.1 (ih ok.2)
  | call _ _ ih =>
    simp [integer] at ok
    exact .call ok.1.1 ok.1.2 (ih ok.2)
  | replace _ _ _ =>
    simp [integer] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
    exact .replace a b c d e f

def writable (env : Env) : Term → Bool
  | .localRef i => env.any fun x => x.id == i && x.writable && x.ty == .int
  | .subscript i _ => env.any fun x => x.id == i && x.writable && x.ty == .slice
  | _ => false

theorem write_slot (env : Env) (t : Term) (h : writable env t = true) :
    ∃ x ∈ env, x.writable = true ∧
      ((t = .localRef x.id ∧ x.ty = .int) ∨ (∃ e, t = .subscript x.id e ∧ x.ty = .slice)) := by
  cases t <;> simp [writable, List.any_eq_true] at h
  all_goals
    obtain ⟨x,hx,⟨rfl,hw⟩,ht⟩ := h
    exact ⟨x,hx,hw,by simp [ht]⟩

def exprs (native : Bool) (env : Env) (calls : Signatures) :
    Nat → Tokens → Option (List Expr × Tokens)
  | 0, _ => none
  | n+1, ts => do
    let (e,rest) ← readInt native env calls (n+1) ts
    if let some tail := pop [44] rest then
      let (es,r) ← exprs native env calls n tail
      return (e::es,r)
    return ([e],rest)

-- Short-circuit chains use Thor/Odin precedence. Keep the equality
-- operands in source order for both type checking and edit locations.
inductive Test where
  | equal (a b : Term)
  | both (a b : Test)
  | either (a b : Test)
  deriving DecidableEq, Repr

def Test.terms : Test → List Term
  | .equal a b => [a,b]
  | .both a b | .either a b => a.terms ++ b.terms

structure Condition where
  tree : Test
  positions : List Nat

def compareTerms (native : Bool) (env : Env) (calls : Signatures) (fuel : Nat)
    (ts : Tokens) : Option (Condition × Tokens) := do
  let (a,r) ← readInt native env calls fuel ts
  let (b,r) ← readInt native env calls fuel (← op 61 61 r)
  return (⟨.equal a.tree b.tree,a.locations ++ b.locations⟩,r)

def chain (atom : Tokens → Option (Condition × Tokens)) (sym : Nat)
    (join : Test → Test → Test) : Nat → Tokens → Option (Condition × Tokens)
  | 0, _ => none
  | n+1, ts => do
    let (a,r) ← atom ts
    if let some rest := op sym sym r then
      let (b,tail) ← chain atom sym join n rest
      return (⟨join a.tree b.tree,a.positions ++ b.positions⟩,tail)
    return (a,r)

def condition (native : Bool) (env : Env) (calls : Signatures) (fuel : Nat) :=
  let conjunction := chain (compareTerms native env calls fuel) 38 Test.both fuel
  chain conjunction 124 Test.either fuel

def immediate : Term → Bool
  | .literal _ => true
  | _ => false

def rangeBounds (native : Bool) (env : Env) (calls : Signatures)
    (fuel : Nat) (ts : Tokens) : Option (Option Term × Option Term × Tokens) := do
  let r ← pop [91] ts
  let (lo,r) ← if let some tail := pop [58] r then some (none,tail) else do
    let (e,tail) ← readInt native env calls fuel r
    some (some e.tree,← pop [58] tail)
  let (hi,r) ← if let some tail := pop [93] r then some (none,tail) else do
    let (e,tail) ← readInt native env calls fuel r
    some (some e.tree,← pop [93] tail)
  guard (!native || (lo.all immediate && hi.all immediate))
  return (lo,hi,r)

inductive Operation where
  | param (name : Bytes) (ty : Ty)
  | init (name : Bytes) (id : Nat) (e : Term)
  | constantSlice (name : Bytes) (slot : Nat) (values : List Bytes)
  | copySlice (name : Bytes) (slot src : Nat)
  | sectionOf (name : Bytes) (slot src : Nat) (lo hi : Option Term)
  | early (test : Test) (result : Term)
  | storeHeader (cell src : Nat)
  | assign (lhs rhs : List Term)
  | result (e : Term)
  | enter | leave
  deriving DecidableEq, Repr

structure Event where
  op : Operation
  positions : List Nat
  locals : Env
  calls : Signatures
  deriving Repr

def params (native : Bool) : Nat → Tokens → Env → List Token → Option (Env × Tokens)
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | n+1, t::ts, env, waiting => do
    if t.text == [41] then
      guard waiting.isEmpty
      return (env,ts)
    let marker := t.text == [35]
    let (ro, name, rest) ← if marker then do
      guard (!native && waiting.isEmpty)
      let m::name::rest := ts | none
      guard (m.pos == t.pos + 1 && (m.text == word "ro" || m.text == word "mut"))
      pure (m.text == word "ro", name, rest)
    else pure (false,t,ts)
    guard (identifier name.text && (resolve name.text env).isNone &&
           !waiting.any (·.text == name.text))
    if let some r := pop [44] rest then
      guard (!marker)
      return ← params native n r env (name::waiting)
    let tail ← pop [58] rest
    let ptr := pop [94] tail
    let tail := ptr.getD tail
    let (slice,tail) ← if let some a := pop [91] tail then do
      pure (true, ← pop [93] a)
    else pure (false,tail)
    guard ((!marker || slice) && (!ptr.isSome || (slice && !marker)))
    let r ← pop (word "int") tail
    let next := (name::waiting).reverse.foldl (fun acc x =>
       ⟨x.text,acc.length,if ptr.isSome then .cell else if slice then .slice else .int,
        slice && !ro,0,x.pos,false⟩::acc) env
    if let some more := pop [44] r then
      return ← params native n more next []
    return (next, ← pop [41] r)

def afterStmt : Tokens → Option Tokens
  | [] => none
  | t::ts => if t.text == [59] then some ts else
    if t.text == [125] then some (t::ts) else none

def emitAssignment (env : Env) (calls : Signatures) (xs ys : List Expr) (r : Tokens) :
    Option (Event × Tokens) :=
  let lhs := xs.map Expr.tree
  let rhs := ys.map Expr.tree
  if lhs.all (writable env) && lhs.length == rhs.length then
    some (⟨.assign lhs rhs, (xs ++ ys).flatMap Expr.locations,env,calls⟩,r)
  else none

def assignment (native : Bool) (env : Env) (calls : Signatures) (fuel : Nat) (ts : Tokens) :
    Option (Event × Tokens) := do
  let (xs,r) ← exprs native env calls fuel ts
  let (ys,r) ← exprs native env calls fuel (← pop [61] r)
  emitAssignment env calls xs ys (← afterStmt r)

theorem assigned {nat env calls fuel ts e rest lhs rhs}
    (h : assignment nat env calls fuel ts = some (e,rest)) (he : e.op = .assign lhs rhs) :
    lhs.length = rhs.length ∧ ∀ t ∈ lhs, writable env t = true := by
  unfold assignment at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs,_,r,_,ys,_,endTs,_,h⟩ := h
  unfold emitAssignment at h
  simp only at h
  split at h
  · rename_i ha
    cases h; cases he
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
    exact ha.symm
  · contradiction

-- Read every element. Existing bindings and computed initializers cannot
-- acquire static storage through this production.
def elements : Tokens → Option (Tokens × Tokens)
  | d::sep::ts => do
    guard (!d.text.isEmpty && d.text.all digit && d.text.length ≤ 9 &&
      (d.text.length == 1 || d.text.head? != some 48))
    if sep.text == [125] then return ([d],ts)
    guard (sep.text == [44])
    if let some tail := pop [125] ts then return ([d],tail)
    let (more,tail) ← elements ts
    return (d::more,tail)
  | _ => none

def constantData (ts : Tokens) : Option (Tokens × Tokens) := do
  elements (← pop [123] (← pop (word "int") (← pop [93] (← pop [91] ts))))

-- Each inner block receives a fresh range of slots. Only its slot counter
-- (never its bindings) survives on return to the enclosing frame.
def body (native : Bool) (calls : Signatures) (hasResult : Bool) :
    Nat → Tokens → Env → Nat → Nat → Option (List Event × Tokens × Nat)
  | 0, _, _, _, _ | _, [], _, _, _ => none
  | n+1, t::ts, env, frame, next => do
    if t.text == [125] then
      guard (!hasResult)
      return ([],ts,next)
    if t.text == word "if" then
      guard hasResult
      let (test,r) ← condition native env calls n ts
      let (val,r) ← readInt native env calls n (← pop (word "return") (← pop [123] r))
      let close ← pop [125] (← afterStmt r)
      let (tail,r,k) ← body native calls hasResult n (← afterStmt close) env frame next
      let row := Event.mk (.early test.tree val.tree) (test.positions ++ val.locations) env calls
      return (row::tail,r,k)
    if t.text == word "return" then
      guard hasResult
      let (e,r) ← readInt native env calls n ts
      return ([⟨.result e.tree,t.pos::e.locations,env,calls⟩],← pop [125] (← afterStmt r),next)
    if t.text == [123] then
      let (es,r,k) ← body native calls false n ts env (frame+1) next
      let close ← ts[ts.length - r.length - 1]?
      guard (close.text == [125])
      let (tail,r,k) ← body native calls hasResult n (← afterStmt r) env frame k
      return (⟨.enter,[t.pos],env,calls⟩::es ++ ⟨.leave,[close.pos],env,calls⟩::tail,r,k)
    if let some dest := resolve t.text env then
      if dest.ty == .cell && (pop [94] ts).isSome then
        let y::r ← pop [61] (← pop [94] ts) | none
        let src ← resolve y.text env
        guard (sourceSlice env src.id)
        let (tail,r,k) ← body native calls hasResult n (← afterStmt r) env frame next
        return (⟨.storeHeader dest.id src.id,[t.pos,y.pos],env,calls⟩::tail,r,k)
    let mutableDecl := op 58 61 ts
    let fixedDecl := op 58 62 ts
    if let some rest := mutableDecl <|> fixedDecl then
      guard ((mutableDecl.isSome || !native) && identifier t.text &&
        !(env.any fun x => x.frame == frame && x.name == t.text))
      if fixedDecl.isSome && (pop [91] rest).isSome then
        let (values,r) ← constantData rest
        let row := ⟨t.text,next,Ty.slice,false,frame,t.pos,true⟩
        let (tail,r,k) ← body native calls hasResult n (← afterStmt r) (row::env) frame (next+1)
        let val := Operation.constantSlice t.text next (values.map Token.text)
        return (⟨val,t.pos::values.map Token.pos,env,calls⟩::tail,r,k)
      if let y::r := rest then
        if let some src := resolve y.text env then
          if src.ty == .slice then
            if let some (lo,hi,rest) := rangeBounds native env calls n r then
              guard (!mutableDecl.isSome || src.writable)
              let row := ⟨t.text,next,Ty.slice,mutableDecl.isSome,frame,t.pos,true⟩
              let (tail,r,k) ← body native calls hasResult n (← afterStmt rest) (row::env) frame (next+1)
              let a := Operation.sectionOf t.text next src.id lo hi
              return (⟨a,[t.pos,y.pos],env,calls⟩::tail,r,k)
          if src.ty == .slice && (afterStmt r).isSome then
            guard (!mutableDecl.isSome || src.writable)
            let row := ⟨t.text,next,Ty.slice,mutableDecl.isSome,frame,t.pos,true⟩
            let (tail,r,k) ← body native calls hasResult n (← afterStmt r) (row::env) frame (next+1)
            return (⟨.copySlice t.text next src.id,[t.pos,y.pos],env,calls⟩::tail,r,k)
      let (e,r) ← readInt native env calls n rest
      let row := ⟨t.text,next,Ty.int,mutableDecl.isSome,frame,t.pos,true⟩
      let (tail,r,k) ← body native calls hasResult n (← afterStmt r) (row::env) frame (next+1)
      return (⟨.init t.text next e.tree,t.pos::e.locations,env,calls⟩::tail,r,k)
    let (e,r) ← assignment native env calls n (t::ts)
    let (tail,r,k) ← body native calls hasResult n r env frame next
    return (e::tail,r,k)

structure Procedure where
  name : Bytes
  position : Nat
  opening : Nat
  hasResult : Bool
  events : List Event
  deriving Repr

def declarations (native : Bool) (globals : List Token) :
    Nat → Tokens → List Bytes → Signatures → Option (List Procedure)
  | _, [], _, _ => some []
  | 0, _::_, _, _ => none
  | n+1, t::ts, names, calls => do
    guard (identifier t.text && !names.contains t.text)
    let r ← pop (word "proc") (← op 58 58 ts)
    let (env,r) ← params native n (← pop [40] r) [] []
    let arrow := op 45 62 r
    let rest ← if let some rem := arrow then pop (word "int") rem else some r
    let brace::_ := rest | none
    let data := globals.zipIdx.map fun (x,i) =>
      Local.mk x.text (env.length + i) .slice false 0 x.pos false
    let (es,r,_) ← body native calls arrow.isSome n (← pop [123] rest)
      (env ++ data) 0 (env.length + data.length)
    let shape := env.reverse.map Local.ty
    let available := if !arrow.isSome then calls else
      if shape == [.int] then { calls with scalar := t.text::calls.scalar }
      else if shape == [.cell,.slice] then { calls with writer := t.text::calls.writer }
      else calls
    let header := env.reverse.map fun x => Event.mk (.param x.name x.ty) [x.position] env calls
    let more ← declarations native globals n (← pop [59] r) (t.text::names)
      available
    return (⟨t.text,t.pos,brace.pos,arrow.isSome,header ++ es⟩::more)

def parseFile (native : Bool) (raw : Bytes) : Option (List Procedure) := do
  let ts ← scan raw 0 [] []
  let ts ← pop [59] (← pop (word "main") (← pop (word "package") ts))
  guard (!ts.isEmpty && !(ts.any fun t => t.text == word "type_of" || t.text == word "len" ||
    (word "__thor_").isPrefixOf t.text))
  declarations native [] (ts.length+1) ts [] ⟨[],[]⟩

def operands : Operation → List Term
  | .init _ _ e | .result e => [e]
  | .early c val => c.terms ++ [val]
  | .sectionOf _ _ _ lo hi => lo.toList ++ hi.toList
  | .assign left right => left ++ right
  | _ => []

def checkedEvent (ev : Event) : Bool :=
  (operands ev.op).all (integer ev.locals ev.calls) &&
    match ev.op with
    | .storeHeader i j =>
      visible ev.locals .cell i && visible ev.locals .slice j && sourceSlice ev.locals j
    | .copySlice _ _ j | .sectionOf _ _ j .. => visible ev.locals .slice j
    | .assign left right =>
      !left.isEmpty && left.length == right.length && left.all (writable ev.locals)
    | _ => true

def checkedFile (ps : List Procedure) := ps.all (fun p => p.events.all checkedEvent)

def derive (native : Bool) (raw : Bytes) : Option (List Procedure) := do
  let ps ← parseFile native raw
  if checkedFile ps then return ps else none

theorem event_checked {native raw ps p e}
    (read : derive native raw = some ps) (member : p ∈ ps) (present : e ∈ p.events) :
    checkedEvent e = true := by
  simp only [derive,bind,Option.bind_eq_some_iff] at read
  obtain ⟨units,_,ok⟩ := read
  split at ok
  · rename_i valid
    cases ok
    exact List.all_eq_true.mp (List.all_eq_true.mp valid p member) e present
  · contradiction

theorem operands_typed {native raw ps p e}
    (read : derive native raw = some ps) (member : p ∈ ps) (present : e ∈ p.events) :
    ∀ t ∈ operands e.op, Integer e.locals e.calls t := by
  have ok := event_checked read member present
  simp only [checkedEvent,Bool.and_eq_true,List.all_eq_true] at ok
  exact fun t ht => integer_sound (ok.1 t ht)

theorem destinations {native raw ps p e left right}
    (read : derive native raw = some ps) (member : p ∈ ps) (present : e ∈ p.events)
    (writes : e.op = .assign left right) :
    left ≠ [] ∧ left.length = right.length ∧ ∀ t ∈ left, writable e.locals t = true := by
  have ok := event_checked read member present
  simp [checkedEvent,writes,List.all_eq_true] at ok
  exact ⟨ok.2.1.1,ok.2.1.2,ok.2.2⟩

def operations (units : List Procedure) : List (Bytes × Bool × List Operation) :=
  units.map fun p => (p.name,p.hasResult,p.events.map Event.op)

def accepts (src dst : Bytes) : Bool :=
  match derive false src, derive true dst with
  | some a, some b => decide (operations a = operations b)
  | _, _ => false

theorem paired {src dst} (h : accepts src dst = true) :
    ∃ a b, derive false src = some a ∧ derive true dst = some b ∧
      operations a = operations b := by
  unfold accepts at h
  split at h
  · rename_i a b ha hb
    exact ⟨a,b,ha,hb,of_decide_eq_true h⟩
  · contradiction

theorem determined {src dst a b} (h : accepts src dst = true)
    (ha : derive false src = some a) (hb : derive true dst = some b) :
    operations a = operations b := by
  obtain ⟨u,v,hu,hv,e⟩ := paired h
  rw [ha] at hu
  rw [hb] at hv
  cases hu; cases hv; exact e


-- A second target production covers the generated address and load forms.
-- It is a relation on *all* output bytes. The generated prefix is the only
-- witness. It is fresh by construction (reserved in derive). Source byte
-- positions, capture paths, access modes and call targets come from parsing.
structure Edit where
  start : Nat
  stop : Nat
  replacement : Bytes
  deriving Repr

def applyEdits : Bytes → Nat → List Edit → Option Bytes
  | bs, _, [] => some bs
  | bs, offset, x::xs => do
    guard (offset ≤ x.start && x.start ≤ x.stop && x.stop ≤ bs.length + offset)
    let next ← applyEdits (bs.drop (x.stop-offset)) x.stop xs
    return bs.take (x.start-offset) ++ x.replacement ++ next

def eraseMarkers : Tokens → List Edit
  | a::b::rest =>
    if a.text == [35] then ⟨a.pos,b.pos + b.text.length,[]⟩::eraseMarkers rest
    else if a.text == [58] && b.text == [62] then
      ⟨b.pos,b.pos+1,[61]⟩::eraseMarkers rest
    else eraseMarkers (b::rest)
  | _ => []

def leaves : Term → Nat
  | .literal _ | .localRef _ => 1
  | .replace _ _ _ => 3
  | .neg e | .call _ e | .subscript _ e => 1 + leaves e

structure Use where
  pos : Nat
  address : Bool
  byRef : Bool
  indexRef : Bool
  index : Term
  deriving Repr

-- An unrecognized computed access prevents reconstruction. In particular
-- the fallback case cannot equate signed Thor indexing with a raw Odin [].
def uses (env : Env) : List Term → List Nat → Bool → Option (List Use × List Nat)
  | [], ps, _ => some ([],ps)
  | e::rest, ps, addr => do
    let p::_ := ps | none
    let (tail,r) ← uses env rest (ps.drop (leaves e)) addr
    match e with
    | .subscript _ (.literal _) => return (tail,r)
    | .subscript id idx =>
      let localSlot := fun i => env.any fun x => x.id == i && x.localBinding
      let ref := match idx with
        | .localRef i | .neg (.localRef i) | .call _ (.localRef i) => localSlot i
        | _ => false
      return (⟨p,addr,localSlot id,ref,idx⟩::tail,r)
    | _ =>
      guard (plain e)
      return (tail,r)
where
  plain : Term → Bool
    | .subscript _ (.literal _) => true
    | .subscript _ _ => false
    | .call _ e | .neg e => plain e
    | _ => true

def accesses (e : Event) : Option (List Use) := do
  match e.op with
  | .early c val =>
    let (items,rest) ← uses e.locals (c.terms ++ [val]) e.positions false
    guard rest.isEmpty
    return items
  | .sectionOf _ _ _ lo hi =>
    guard (lo.all immediate && hi.all immediate)
    return []
  | .assign lhs rhs =>
    let (left,ps) ← uses e.locals lhs e.positions true
    let (right,r) ← uses e.locals rhs ps false
    guard r.isEmpty
    return left ++ right
  | .init _ _ a | .result a => return (← uses e.locals [a] e.positions.tail false).1
  | _ => return []

def decimal (n : Nat) : Bytes := word (toString n)

-- The kernel must reduce this comparison even for several validators.
-- Order is bytewise (for instance 100 precedes 90), not source order.
def before : Bytes → Bytes → Bool
  | [], _ => true
  | _::_, [] => false
  | a::xs, b::ys => if a == b then before xs ys else a < b

def insertText (item : Bytes × Bytes) : List (Bytes × Bytes) → List (Bytes × Bytes)
  | [] => [item]
  | x::xs => if before item.1 x.1 then item::x::xs else x::insertText item xs

def orderedText (xs : List (Bytes × Bytes)) := xs.foldr insertText []

-- Slice helpers share the element helper's base convention. Deduplicate
-- captures only. Repeated calls using the same argument still run twice.
abbrev Captures := List (Bytes × Bool)

def sourceInfo (src path owner : Bytes) (pos : Nat) : Bytes :=
  let text := src.take pos
  let line := 1 + text.count 10
  let col := 1 + (text.reverse.takeWhile (· != 10)).length
  word "{\"" ++ path ++ word "\"," ++ decimal line ++ [44] ++ decimal col ++
    word ",\"" ++ owner ++ word "\"}"

def endpointText (pre : Bytes) (selected : List (Bytes × Bytes)) (env : Env)
    (ts : Tokens) (arg : Option Term) (caps : Captures) :
    Option (Tokens × Captures × Option (Nat × Bytes)) := do
  let some e := arg | return (ts,caps,none)
  let first::_ := ts | none
  let (arg,rest,head,tail) ← match e with
    | .literal ds => do
      some (none, ← pop ds ts,ds,[])
    | .neg (.literal ds) => do
      some (none, ← pop ds (← pop [45] ts),45::ds,[])
    | .localRef x => some (some (x,first),ts.tail,[],[])
    | .neg (.localRef x) => do
      let a::more ← pop [45] ts | none
      some (some (x,a),more,[45],[])
    | .call f (.localRef x) => do
      let a::more ← pop [40] (← pop f ts) | none
      let name := match selected.lookup f with
        | some alias => alias ++ [46] ++ f
        | none => f
      some (some (x,a),← pop [41] more,name ++ [40],[41])
    | _ => none
  let some (id,a) := arg | return (rest,caps,some (first.pos,head))
  let x ← resolve a.text env
  guard (id == x.id)
  let n := caps.findIdx (fun entry => entry.1 == a.text)
  let next := if n == caps.length then caps ++ [(a.text,x.localBinding)] else caps
  let value := [40] ++ pre ++ word "capture_" ++ decimal n ++
    (if x.localBinding then [94] else []) ++ [41]
  return (rest,next,some (first.pos,head ++ value ++ tail))

def sectionHelper (src path pre owner : Bytes) (selected : List (Bytes × Bytes))
    (ts : Tokens) (e : Event) (lo hi : Option Term) : Option (Edit × Bytes) := do
  let [_,pos] := e.positions | none
  let base::bracket::more := ts.dropWhile (·.pos < pos) | none
  guard (base.pos == pos && bracket.text == [91])
  let x ← resolve base.text e.locals
  let (r,caps,a) ← endpointText pre selected e.locals more lo [(base.text,x.localBinding)]
  let (r,caps,b) ← endpointText pre selected e.locals (← pop [58] r) hi caps
  let close::_ := r | none
  guard (close.text == [93])
  let stem := pre ++ word "access_" ++ decimal pos
  let title := stem ++ [95] ++ decimal (close.pos+1)
  let saved := stem ++ word "_base"
  let params := caps.zipIdx.flatMap fun (_,i) =>
    pre ++ word "capture_" ++ decimal i ++ word ": $" ++ pre ++ word "Capture_" ++ decimal i ++ [44,32]
  let result := pre ++ word "Result"
  let head := title ++ word " :: proc \"odin\"(" ++ params ++ [36] ++
    result ++ word ": typeid) -> " ++ result ++ word " {\n" ++ saved ++ word " := (" ++
    pre ++ word "capture_0" ++ (if x.localBinding then [94] else []) ++ [41,10]
  let format := fun (k : Nat) (item : Option (Nat × Bytes)) => match item with
    | none => ([],[])
    | some (start,formula) =>
      let var := stem ++ word "_bound_" ++ decimal k
      (var ++ word " := " ++ formula ++ [10],
       pre ++ word "sequence.normalize(len(" ++ saved ++ word ")," ++ var ++ [44] ++
       sourceInfo src path owner start ++ word ",checked=true)")
  let (bindL,l) := format 0 a
  let (bindR,h) := format 1 b
  let text := head ++ bindL ++ bindR ++ word "return (" ++ saved ++ word ")[" ++
    l ++ [58] ++ h ++ [93,10,125,10]
  let args := caps.flatMap fun (name,ref) =>
    (if ref then [38,40] ++ name ++ [41] else name) ++ [44,32]
  let call := title ++ [40] ++ args ++ word "type_of(" ++ pre ++ word "default_value((" ++
    base.text ++ word ")[:0])))"
  return (⟨pos,close.pos+1,call⟩,text)

def needsDefault (ps : List Procedure) : Bool :=
  ps.any fun p => p.events.any fun e => match e.op with
    | .sectionOf _ _ _ a b => !(a.all immediate && b.all immediate)
    | _ => false

def defaultText (pre : Bytes) (ps : List Procedure) : Bytes :=
  if needsDefault ps then word "\n@(private=\"file\")\n" ++ pre ++
    word "default_value :: proc \"contextless\" (value: $T) -> T { return value }\n" else []

def helper (src path pre owner : Bytes) (selected : List (Bytes × Bytes)) (ts : Tokens) (use : Use) : Option (Edit × Bytes) := do
  let base::bracket::idx::tail := ts.dropWhile (·.pos < use.pos) | none
  guard (base.pos == use.pos && bracket.text == [91])
  let c0 := pre ++ word "capture_0"
  let c1 := pre ++ word "capture_1"
  let cap := [40] ++ c1 ++ (if use.indexRef then [94] else []) ++ [41]
  let (arg,formula,close) ← match use.index,tail with
    | .localRef _,stop::_ => some (some idx, cap, stop)
    | .neg (.localRef _),a::stop::_ => do
        guard (idx.text == [45])
        some (some a, 45::cap, stop)
    | .neg (.literal ds),a::stop::_ => do
        guard (idx.text == [45] && a.text == ds)
        some (none, 45::ds, stop)
    | .call f (.localRef _),l::a::r::stop::_ => do
        guard (idx.text == f && l.text == [40] && r.text == [41])
        let name := match selected.lookup f with
          | some alias => alias ++ [46] ++ f
          | none => f
        some (some a, name ++ [40] ++ cap ++ [41], stop)
    | _,_ => none
  guard (close.text == [93] && identifier base.text && (arg.all fun t => identifier t.text))
  let seq := pre ++ word "sequence"
  let nums := decimal use.pos
  let ht := pre ++ word (if use.address then "address_" else "access_") ++
            nums ++ [95] ++ decimal (close.pos+1)
  let stem := pre ++ word "access_" ++ nums
  let b := stem ++ word "_base"
  let i := stem ++ word "_bound_0"
  let r := pre ++ word "Result"
  let formal := if arg.isSome then
    c1 ++ word ": $" ++ pre ++ word "Capture_1, " else []
  let head := ht ++ word " :: proc \"odin\"(" ++ c0 ++ word ": $" ++ pre ++
    word "Capture_0, " ++ formal ++ [36] ++
    r ++ word ": typeid) -> " ++ r ++ word " {\n"
  let dead := if use.address then word "when false { return " ++ pre ++ word "expression_error_" ++
      nums ++ word "_0_end} else {" else []
  let info := sourceInfo src path owner idx.pos
  let capture := if use.byRef then c0 ++ [94] else c0
  let supplied := if use.byRef then [38,40] ++ base.text ++ [41] else base.text
  let bodyText := dead ++ b ++ word " := (" ++ capture ++ word ")\n" ++ i ++ word " := " ++
      formula ++ word "\nreturn " ++ (if use.address then [38] else []) ++ [40] ++ b ++
      word ")[" ++ seq ++ word ".normalize(len(" ++ b ++ word ")," ++ i ++ [44] ++ info ++
      word ",checked=true)]" ++ (if use.address then [125] else []) ++ word "\n}\n"
  let actual := match arg with
    | some a => (if use.indexRef then [38,40] ++ a.text ++ [41] else a.text) ++ [44,32]
    | none => []
  let args := ht ++ [40] ++ supplied ++ [44,32] ++ actual ++
      (if use.address then [94] else []) ++ word "type_of(" ++ seq ++
      word ".element(" ++ base.text ++ [41,41,41]
  let call := if use.address then [40] ++ args ++ [41,94] else args
  return (⟨use.pos,close.pos+1,call⟩, head ++ bodyText)

def directOnly (p : Procedure) : Bool :=
  p.events.all fun e => (accesses e).any List.isEmpty

def edits (src path pre : Bytes) (selected : List (Bytes × Bytes)) (ts : Tokens) (p : Procedure) : Option (List Edit) := do
  let parts ← p.events.mapM fun e => do
    if let .sectionOf _ _ _ a b := e.op then
      if !(a.all immediate && b.all immediate) then
        return [← sectionHelper src path pre p.name selected ts e a b]
    (← accesses e).mapM (helper src path pre p.name selected ts)
  let pairs := parts.flatten
  if pairs.isEmpty then return []
  let defs := (orderedText (pairs.map fun p => (p.2,p.2))).flatMap (fun pair => [10] ++ pair.2)
  return ⟨p.opening+1,p.opening+1,defs⟩::pairs.map Prod.fst

-- Two already ordered lists. applyEdits refuses overlapping ranges.
def combine : Nat → List Edit → List Edit → List Edit
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | n+1, x::xs, y::ys =>
    if x.start < y.start then x::combine n xs (y::ys)
    else y::combine n (x::xs) ys

def callsProc : Term → Bool
  | .replace .. | .call .. => true
  | .subscript _ idx | .neg idx => callsProc idx
  | _ => false

def promotions (ps : List Procedure) : List Edit :=
  ps.flatMap fun p => p.events.filterMap fun e =>
    match e.op, e.positions with
    | .constantSlice .., pos::_ => some ⟨pos,pos,word "@(static, rodata)\n"⟩
    | _, _ => none

def needsMeta (p : Procedure) : Bool :=
  p.events.any fun e => match e.op with
    | .constantSlice .. => true
    | _ => (operands e.op).any callsProc

def image (src path salt : Bytes) (ps : List Procedure) : Option Bytes := do
  guard (salt.length == 12 && salt.all (fun c => digit c || (97 ≤ c && c ≤ 102)))
  guard (!path.isEmpty && path.all (fun c => 32 ≤ c && c ≤ 126 && c != 34 && c != 92))
  let ts ← scan src 0 [] []
  let pre := word "__thor_" ++ salt ++ [95]
  let patches := (← ps.mapM (edits src path pre [] ts)).flatten
  let statics := promotions ps
  guard (!patches.isEmpty || !statics.isEmpty || ps.any needsMeta)
  let simple := combine ts.length statics (eraseMarkers ts)
  let out ← applyEdits src 0 (combine (simple.length+patches.length) patches simple)
  let imports := if ps.any needsMeta then
    word "\nimport " ++ pre ++ word "meta \"base:intrinsics\"\n" else []
  return out ++ defaultText pre ps ++ imports ++ if patches.isEmpty then [] else word "\nimport " ++ pre ++ word "sequence \"__thor_runtime:sequence\"\n"

def generated (src dst path salt : Bytes) : Bool :=
  match derive false src with
  | some ps => decide (image src path salt ps = some dst)
  | none => false

theorem reconstructed {src dst path salt} (h : generated src dst path salt = true) :
    ∃ ps, derive false src = some ps ∧ image src path salt ps = some dst := by
  unfold generated at h
  split at h
  · rename_i ps hp
    exact ⟨ps,hp,of_decide_eq_true h⟩
  · contradiction

end ThorInput
