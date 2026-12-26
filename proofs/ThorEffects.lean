import ThorTypes
import ThorRepeat
import OdinReplay
/- Read the effects of a finite first-order fn graph from the original bytes.
   Specialization keys supply types and closed callback environments. No path,
   place, argument, cleanup schedule or call link comes from the proposed body. -/
deriving instance DecidableEq for VetFn.Link
deriving instance DecidableEq for VetFn.Actions
deriving instance DecidableEq for VetFn.Result
deriving instance DecidableEq for VetFn.Routes

namespace ThorEffects
open ThorSource VetFn ThorTypes

inductive Value where
  | scalar (ty : Option Elem) -- literals can take either scalar type
  | buffer (p : Place) (ty : Elem)
  | dynamic (p : Place)
  | rows (p : Place)
  | direct (offset : Nat)
  | formal (i : Nat)

abbrev Env := List (Word × Value)
structure Context where
  globals : ThorBindings.Tokens
  owner : Key
  keys : List Key
  raw : List Nat

structure State where
  vars : Env := []
  next : Nat := 0
  -- A reversed list of action constructors makes appending constant time.
  rev : List (Actions → Actions) := []
  result : Option Result := none
  named : Option Word := none
  saved : Option Result := none
  slots : List ((Place × Nat) × Place) := []

def actions (s : State) := s.rev.foldl (fun a f => f a) Actions.done
def push (s : State) (op : Actions → Actions) : State := {s with rev := op::s.rev}
def freshOwner (s : State) (ty : Elem) : Value × State :=
  (.buffer (.owned s.next) ty,{s with next := s.next+1})
def get (ctx : Context) (s : State) (name : Word) : Option Value :=
  (s.vars.lookup name).orElse fun _ => (ctx.globals.lookup name).map (Value.direct ·)

def place (s : State) (name : Word) : Option Place := do
  match ← s.vars.lookup name with
  | .buffer p _ | .dynamic p | .rows p => return p
  | _ => none

def ordinary : List Value → List (Bool × Option Elem)
  | [] => []
  | .buffer _ t :: vs => (true,some t)::ordinary vs
  | .scalar t :: vs => (false,t)::ordinary vs
  | _::vs => ordinary vs

def accepts (k : Key) (args : List Value) : Bool :=
  let shapes := ordinary args
  shapes.length == k.signature.params.length &&
    (shapes.zip k.signature.params).all (fun ((slice,t),(want,elem)) =>
      slice == want && (t.isNone || t == some elem))

def group (k : Key) (ty : Tokens) :
    List Word → State → Nat → Nat → Option (State × Nat × Nat)
  | [], s, i, j => some (s,i,j)
  | name::names, s, i, j => do
    let (v,u,w) := match typeOf k ty with
      | some (true,t,_) => (Value.buffer (.input i) t,i+1,j)
      | some (false,t,_) => (Value.scalar (some t),i,j)
      | none => (Value.formal j,i,j+1)
    group k ty names {s with vars := (name,v)::s.vars} u w

def parameters (k : Key) :
    Nat → Tokens → List Word → State → Nat → Nat → Option (State × Tokens)
  | 0, _, _, _, _, _ => none
  | fuel+1, ts, pending, s, i, j => do
    let name::rest := ts | none
    if name == [41] then
      guard (pending.isEmpty && j == k.callbacks.length &&
             accepts k (s.vars.reverse.map Prod.snd))
      return (s,rest)
    let sep::ty := rest | none
    if sep == [44] then return ← parameters k fuel ty (name::pending) s i j
    guard (sep == [58])
    let (t,u,w) ← group k ty (name::pending).reverse s i j
    let tail ← endType ty 0
    let more := if tail.head? == some [44] then tail.drop 1 else tail
    parameters k fuel more [] t u w

-- A direct callback argument selects a declaration, whereas a forwarded
-- parameter keeps its entire incoming set, even if only one path uses it.
def matchesArgs (owner : Key) (k : Key) (args : List Value) : Bool :=
  let alternatives := args.filterMap fun v => match v with
    | .direct p => some (fun ts : List Target => ts.map Prod.fst == [p])
    | .formal i => some (fun ts => owner.callbacks[i]? == some ts)
    | _ => none
  accepts k args &&
    alternatives.length == k.callbacks.length &&
    (alternatives.zip k.callbacks).all (fun p => p.1 p.2)

def compatible (ctx : Context) (args : List Value) (k : Key) : Bool := Id.run do
  if !matchesArgs ctx.owner k args then return false
  let some (_,params) := ThorBindings.locate k.declaration (ThorBindings.lex ctx.raw 0 [] [])
    | return false
  let mask := args.map fun v => match v with | .formal _ | .direct _ => true | _ => false
  return layout (scan ctx.raw [] []) ctx.keys k (params.map Prod.fst) == some mask

def call (ctx : Context) (s : State) (f : Value) (args : List Value) :
    Option (Value × State) := do
  let keys := ctx.keys.filter (compatible ctx args)
  let (via,targets) ← match f with
    | .formal i => do
      let options ← ctx.owner.callbacks[i]?
      let selected ← options.mapM fun t => do
        let [k] := keys.filter (fun k => k.target == t) | none
        pure k
      pure (some i,selected)
    | .direct p => do
      let [k] := keys.filter (fun k => k.declaration == p) | none
      pure (none,[k])
    | _ => none
  let k::_ := targets | none
  let places := args.filterMap fun v => match v with | .buffer p _ => some p | _ => none
  let forwards := args.filterMap fun v => match v with
    | .direct _ => some none | .formal i => some (some i) | _ => none
  let t := push s (.call ⟨via,targets,k.signature,places,forwards⟩)
  return if k.signature.owns then freshOwner t k.signature.result
    else (.scalar (some k.signature.result),t)

abbrev Expr := State → Tokens → Option (Value × State × Tokens)

def argsOf (read : Expr) : Nat → State → Tokens → List Value → Option (List Value × State × Tokens)
  | 0, _, _, _ => none
  | fuel+1, s, ts, acc => do
    if let [41]::tail := ts then return (acc.reverse,s,tail)
    let (v,t,sep::rest) ← read s ts | none
    if sep == [41] then return ((v::acc).reverse,t,rest)
    guard (sep == [44])
    argsOf read fuel t rest (v::acc)

def scalarAtom (s : State) (t : Word) : Option (Option Elem) := do
  if (number t).isSome then return none
  let .scalar ty ← s.vars.lookup t | none
  return ty

def expr (ctx : Context) : Nat → Expr
  | 0 => fun _ _ => none
  | fuel+1 => fun s ts => do
    let name::tail := ts | none
    if name == kw "make" then
      let fresh := push {s with next := s.next+1} .alloc
      if let [40]::[91]::dyn::[93]::ty::[44]::n::[44]::cap::[41]::rest := tail then
        guard (dyn == kw "dynamic" && ty == kw "int")
        let size ← number cap
        guard (size > 0 && (← number n) <= size)
        return (.dynamic (.owned s.next),fresh,rest)
      if let [40]::[91]::[93]::[91]::[93]::ty::[44]::n::[41]::rest := tail then
        guard (ty == kw "int" && (← number n) > 0)
        return (.rows (.owned s.next),fresh,rest)
      let [40]::[91]::[93]::ty::[44]::n::[41]::rest := tail | none
      guard ((← number n) > 0)
      let (v,t) := freshOwner (push s .alloc) (← elementOf ctx.owner ty)
      return (v,t,rest)
    if name == kw "len" then
      let [40]::x::[41]::rest := tail | none
      let _ ← place s x
      return (.scalar (some .word),s,rest)
    if let [91]::more := tail then
      let v ← s.vars.lookup name
      let p ← place s name
      let t := push s (.use p false)
      if let .rows _ := v then
        let i::[93]::rest := more | none
        let stored ← s.slots.lookup (p,← number i)
        if let [91]::j::[93]::after := rest then
          let _ ← number j
          return (.scalar (some .word),push t (.use stored false),after)
        return (.buffer stored .word,t,rest)
      let ty ← match v with
        | .dynamic _ => some Elem.word
        | .buffer _ ty => some ty
        | _ => none
      if let i::[93]::rest := more then
        if (number i).isSome then return (.scalar (some (if ty == .text then .byte else ty)),t,rest)
      let (_,_,rest) ← sliceBounds more
      return (.buffer (.part p) ty,t,rest)
    if let [40]::more := tail then
      let (args,t,rest) ← argsOf (expr ctx fuel) 1024 s more []
      let (v,u) ← call ctx t (← get ctx s name) args
      return (v,u,rest)
    if let op::b::rest := tail then
      if op == [43] || op == [45] || op == [42] then
        let left ← scalarAtom s name
        let right ← scalarAtom s b
        guard (left.isNone || right.isNone || left == right)
        return (.scalar (left.orElse fun _ => right),s,rest)
    if (number name).isSome then return (.scalar none,s,tail)
    return (← get ctx s name,s,tail)

def statement (sig : Signature) (read : Expr) (s : State) (ts : Tokens) : Option (State × Tokens) := do
  let x::tail := ts | none
  if x == kw "append" then
    let [40]::[38]::name::[44]::rhs := tail | none
    let .dynamic p ← s.vars.lookup name | none
    let (.scalar ty,t,[41]::rest) ← read s rhs | none
    guard (ty.isNone || ty == some .word)
    let u := push (push (push t (.use p true)) (.free p)) .alloc
    return ({u with next := u.next+1, vars := (name,.dynamic (.owned u.next))::u.vars},rest)
  if x == kw "delete" then
    if let [40]::name::[91]::i::[93]::[41]::rest := tail then
      let .rows p ← s.vars.lookup name | none
      let inner ← s.slots.lookup (p,← number i)
      return (push (push s (.use p false)) (.free inner),rest)
  if x == kw "defer" || x == kw "delete" then
    let later := x == kw "defer"
    let del::[40]::name::[41]::rest := (if later then tail else ts) | none
    guard (del == kw "delete")
    let p ← place s name
    return (push s (if later then .later p else .free p),rest)
  if let [91]::i::[93]::[61]::rhs := tail then
    let idx ← number i
    let (v,t,rest) ← read s rhs
    let p ← place s x
    let u := push t (.use p true)
    match ← s.vars.lookup x with
    | .rows _ =>
      let .buffer inner .word := v | none
      return ({u with slots := ((p,idx),inner)::u.slots},rest)
    | .buffer _ ty =>
      let .scalar elem := v | none
      guard (ty != .text && (elem.isNone || elem == some ty))
      return (u,rest)
    | .dynamic _ =>
      let .scalar elem := v | none
      guard (elem.isNone || elem == some .word)
      return (u,rest)
    | _ => failure
  if let [95]::[61]::rhs := ts then
    let (.scalar _,t,rest) ← read s rhs | none
    return (t,rest)
  let auto := tail.head? == some [126]
  if let [58]::op::rhs := (if auto then tail.drop 1 else tail) then
    guard (op == [61] || op == [62])
    let (v,t,rest) ← read s rhs
    let localState := {t with vars := (x,v)::t.vars}
    if auto then
      let p ← place localState x
      return (push localState (.later p),rest)
    return (localState,rest)
  if x == kw "return" && endStmt tail then
    return ({s with result := some (← s.saved)},tail)
  let assign := s.named == some x && tail.head? == some [61]
  let rhs := if assign then tail.drop 1 else if x == kw "return" then tail else ts
  let (v,t,rest) ← read s rhs
  guard (assign || x == kw "return" || (skip rest).isEmpty)
  let result ← match v with
    | .buffer p ty => if sig.owns && ty == sig.result then some (Result.give p) else none
    | .scalar ty => if !sig.owns && (ty.isNone || ty == some sig.result) then some Result.scalar else none
    | _ => none
  if assign then
    guard t.saved.isNone
    return ({t with saved := some result},rest)
  return ({t with result := some result},rest)

abbrev Paths := State → Tokens → Option (List State)

def enter (run : Paths) (s : State) (body : Tokens) : Option (List State) := do
  let paths ← run {s with rev := []} body
  return paths.map fun t =>
    {t with vars := s.vars, rev := Actions.block (actions t)::s.rev}

def traversal (s : State) (ts : Tokens) : Option (State × Tokens) := do
  let idx::op::[48]::[46]::[46]::[60]::f::[40]::xs::[41]::tail := ts | none
  guard (op == kw "in" && f == kw "len" && (s.vars.lookup idx).isNone)
  let _ ← place s xs
  let (body,rest) ← braced tail
  let dst::left := skip body | none
  let rhs ← if dst == [95] then some left else do
    let [91]::j::[93]::more := left | none
    guard (idx == j)
    pure more
  let [61]::src::[91]::j::[93]::endTs := rhs | none
  guard (idx == j && (skip endTs).isEmpty)
  let .buffer p ty ← s.vars.lookup src | none
  let writes ← if dst == [95] then some [] else do
    let .buffer q elem ← s.vars.lookup dst | none
    guard (elem == ty)
    pure [(q,true)]
  return (push s (.block (ThorRepeat.visit ((p,false)::writes))),rest)

-- A recursive call is only folded when it is the whole return, before
-- any local effects, and definitely recurs on the same slice and n-1.
def countdown (ctx : Context) (s : State) (ts : Tokens) : Option (State × Tokens) := do
  let [(xs,.buffer p _),(n,.scalar (some .word))] := s.vars.reverse | none
  let test::count::[62]::[48]::tail := skip ts | none
  guard (test == kw "if" && count == n)
  let (body,rest) ← braced tail
  let ret::f::[40]::a::[44]::b::[45]::[49]::[41]::more := skip body | none
  guard (ret == kw "return" && a == xs && b == n && (skip more).isEmpty &&
    ctx.globals.lookup f == some ctx.owner.declaration && endStmt rest)
  return (push s (.block (ThorRepeat.visit [(p,false)])),rest)

def execute (sig : Signature) (read : Expr) : Nat → Paths
  | 0 => fun _ _ => none
  | fuel+1 => fun s ts => do
    let input := skip ts
    if input.isEmpty || s.result.isSome then return [s]
    let x::tail := input | none
    let run := execute sig read fuel
    let (choices,rest) ←
      if x == kw "for" then do
        let (t,rest) ← traversal s tail
        pure ([t],rest)
      else if x == kw "if" then do
        let (.scalar _,t,op) ← read s tail | none
        let (left,after) ← braced (← compareEnd op)
        let yes ← enter run t left
        if let e::more := after then
          if e == kw "else" then
            let (right,rest) ← braced more
            pure (yes ++ (← enter run t right),rest)
          else pure (yes ++ [t],after)
        else pure (yes ++ [t],after)
      else if x == [123] then do
        let (body,rest) ← braced input
        pure (← enter run s body,rest)
      else do
        let (t,rest) ← statement sig read s input
        pure ([t],rest)
    guard (endStmt rest)
    let out := (← choices.mapM fun t => run t rest).flatten
    guard (out.length <= 32)
    return out

def branches : List State → Option Routes
  | [] => none
  | s::ss => do
    let path := Routes.path (actions s) (← s.result)
    if ss.isEmpty then return path
    return .branch path (← branches ss)

def translateTokens (raw : List Nat) (ctx : Context) (ts : Tokens) : Option Routes := do
  let f::[40]::args := ts | none
  guard (f == kw "fn")
  let _ ← layout (scan raw [] []) ctx.keys ctx.owner args
  let (s,rest) ← parameters ctx.owner 1024 args [] {} 0 0
  let [45]::[62]::ty := rest | none
  let (named,ty) := match ty with
    | [40]::x::[58]::t => (some x,t)
    | _ => (none,ty)
  let (owned,elem,after) ← typeOf ctx.owner ty
  let more ← if named.isSome then do
    let [41]::tail := after | none
    pure tail
    else some after
  guard (elem != .text && owned == ctx.owner.signature.owns && elem == ctx.owner.signature.result)
  let (body,tail) ← braced more
  guard tail.isEmpty
  let run := execute ctx.owner.signature (expr ctx 1024) 1024
  let start : Paths := fun t ts =>
    let (u,more) := (countdown ctx t ts).getD (t,ts)
    run u more
  branches (← enter start {s with named := named} body)

def translate (raw : List Nat) (ctx : Context) (stop : Nat) : Option Routes :=
  let pos := ctx.owner.declaration
  translateTokens raw ctx (scan ((raw.drop pos).take (stop-pos)) [] [])

def lowered (out : Word) (key : Key) : Option Routes := do
  let ts ← OdinReplay.project (scan out [] []) [] []
  translateTokens out ⟨[],key,[key],out⟩ ts

theorem promoted_leaf {out : Word} {e : Entry} (ok : Verified [e])
    (same : lowered out e.key = some e.body) :
    ∃ r, lowered out e.key = some r ∧ ∀ c : Caller, r.Pre c :=
  ⟨e.body,same,(member_safe ok (List.mem_cons_self ..)).1.2⟩

def readEntry (raw : List Nat) (graph : List Entry) (rs : List ThorBindings.Record)
    (k : Key) : Option Routes := do
  -- Binding edges point to the name, while graph keys point to the fn token.
  let ts := ThorBindings.lex raw 0 [] []
  let globals ← rs.mapM fun r => do
    let ((name,_),_) ← ThorBindings.locate r.start ts
    pure (name,r.start)
  let r ← rs.find? (fun r => r.start == k.declaration)
  translate raw ⟨globals,k,graph.map Entry.key,raw⟩ r.stop

def checks (raw : List Nat) (graph : List Entry) (rs : List ThorBindings.Record) : Bool :=
  graph.all fun e => decide (readEntry raw graph rs e.key = some e.body)

theorem replay {raw graph rs} (ok : checks raw graph rs = true)
    (cert : Verified graph) (e : Entry) (member : e ∈ graph) :
    ∃ r, readEntry raw graph rs e.key = some r ∧ ∀ c : Caller, r.Pre c := by
  simp only [checks,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨e.body,ok e member,(member_safe cert member).1.2⟩

end ThorEffects
