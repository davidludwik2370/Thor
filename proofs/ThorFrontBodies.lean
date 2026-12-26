import ThorFrontExpr

namespace ThorFrontBodies
open ThorInput (Tokens Token identifier)
open ThorFrontRead (tok str nextTo)
open ThorFrontFiles ThorFrontInfer ThorFrontDispatch ThorFrontCatalog ThorFrontApply ThorFrontExpr

def initial (ctx : Context) : Option Env := do
  let fs := ctx.body.fields
  let ps ← fs.mapM fun (_,f) => do
    let t ← substitute ctx.key.env f.ty
    pure (f.name,if f.mode == .variadic then Ty.wrap "[]" t else t)
  let handlers ← ctx.body.handlers.mapM fun (n,h) => do
    let (pos,_) ← fs.find? (fun f => f.2.name == n)
    let cb ← ThorFrontCallable.specialize ctx.key.env h
    return (pos,cb)
  let os ← ThorFrontResults.instantiate ctx.key.env ctx.body.results
  let named := os.filterMap fun o => o.label.map fun n => (str n,n.pos,o.ty)
  return ⟨⟨[],ps ++ named.map fun x => (x.1,x.2.2)⟩,
    (fs.map fun (i,f) => (f.name,i)) ++ (named.map fun x => (x.1,x.2.1)),handlers,[]⟩

def evaluate (ctx : Context) (env : Env) (ts : Tokens) :=
  expr ctx env (ts.length+1) 0 ts

-- Read every RHS in the old frame. Flatten its slots only for a
-- declaration, assignment or return. Keep one trace per expression.
def values (ctx : Context) (env : Env) : Nat → Tokens → Option (List Value × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (v,tail) ← evaluate ctx env ts
    if let sep::more := tail then
      if tok sep "," then
        let (xs,r) ← values ctx env n more
        return (v::xs,r)
    return ([v],tail)

abbrev Slot := Ty × Option ThorFrontCallable.Handler

def slots (v : Value) : List Slot :=
  (v.ty,v.callback.map Prod.fst) :: v.extra.map fun t => (t,none)

theorem slotOrder (xs : List Value) :
    (xs.flatMap slots).map Prod.fst = xs.flatMap (fun v => v.ty :: v.extra) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.map_append,ih]
    simp [slots,Function.comp_def]

def returns (expected : List Output) (rhs : List Value) :=
  ThorFrontResults.compatible expected ((rhs.flatMap slots).map Prod.fst)

theorem orderedReturn {expected rhs} (ok : returns expected rhs = true) :
    let actual := rhs.flatMap (fun v => v.ty :: v.extra)
    expected.length = actual.length ∧ ∀ (i : Nat) (o : Output) (t : Ty),
      expected[i]? = some o → actual[i]? = some t → (concrete o.ty t).isSome := by
  unfold returns at ok
  rw [slotOrder] at ok
  exact ThorFrontResults.ordered ok

def targets : Tokens → Option (List Token × Bool × Bool × Tokens)
  | t::sep::tail => do
    guard (identifier t.text || tok t "_")
    if tok sep "," then
      let (ns,fresh,immutable,r) ← targets tail
      return (t::ns,fresh,immutable,r)
    if tok sep "=" then
      guard (!tail.head?.any (tok · "="))
      return ([t],false,false,tail)
    let eq::r := tail | none
    guard (tok sep ":" && nextTo sep eq && (tok eq "=" || tok eq ">"))
    return ([t],true,tok eq ">",r)
  | _ => none

def assign (file : Nat) (env : Env) (newName : Bool) :
    List Token → List Slot → Option (Env × Trace)
  | [],[] => some (env,{})
  | n::ns,(t,cb)::ts => do
    guard (t != .atom "void" false)
    if tok n "_" then return ← assign file env newName ns ts
    if newName then
      let inner ← bindLocal env n t
      let bound := match cb with
        | some h => {inner with handlers := (n.pos,h)::inner.handlers}
        | none => inner
      return ← assign file bound true ns ts
    let pos ← env.sites.lookup (str n)
    let ty ← ThorFrontScope.resolve env.scope (str n)
    -- A write must preserve the full declared interface. Keep its site
    -- unchanged through joins, loops and simultaneous assignments.
    guard (!env.frozen.contains pos && (concrete ty t).isSome &&
      match env.handlers.lookup pos,cb with
      | some a,some b => ThorFrontCallable.sameInterface a b
      | none,none => true
      | _,_ => false)
    let (e,tr) ← assign file env false ns ts
    return (e,{tr with refs := (n.pos,(file,pos))::tr.refs})
  | _,_ => none

theorem callbackWrite {file env n ns t cb ts result}
    (named : tok n "_" = false)
    (ok : assign file env false (n::ns) ((t,some cb)::ts) = some result) :
    ∃ pos prior, env.sites.lookup (str n) = some pos ∧ pos ∉ env.frozen ∧
      env.handlers.lookup pos = some prior ∧ ThorFrontCallable.sameInterface prior cb := by
  simp [assign,named,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,pos,h,_,_,⟨free,_,compatible⟩,_⟩ := ok
  cases e : env.handlers.lookup pos with
  | none => simp [e] at compatible
  | some prior => exact ⟨pos,prior,h,free,e,by simpa [e] using compatible⟩

-- Discarding a slot must not shift the correspondence of later bindings.
theorem assignArity {file env fresh ns xs result}
    (ok : assign file env fresh ns xs = some result) : ns.length = xs.length := by
  induction ns generalizing env fresh xs result with
  | nil => cases xs <;> simp_all [assign]
  | cons n ns ih =>
    cases xs with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨t,cb⟩ := x
      simp only [assign,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,more⟩ := ok
      simp only [List.length_cons,Nat.succ.injEq]
      split at more
      · exact ih more
      split at more
      · simp only [Option.bind_eq_some_iff] at more
        obtain ⟨_,_,rest⟩ := more
        exact ih rest
      simp only [Option.bind_eq_some_iff] at more
      obtain ⟨_,_,_,_,_,_,_,rest,_⟩ := more
      exact ih rest

def localSites (file : Nat) (names : List Token) : Trace :=
  {refs := names.filterMap fun n => if tok n "_" then none else some (n.pos,(file,n.pos))}

-- Declaration right sides (including all the slots of a call) see the
-- incoming frame. A typed declaration keeps the declared type at later uses.
def boundary (t : Token) := tok t ";" || tok t "}" || tok t "case"
def bodyStart (t : Token) := tok t "{" || tok t "do"

def typed (ctx : Context) (env : Env) (names : List Token) (ts : Tokens) :
    Option (Trace × Env × Tokens) := do
  if let c::v::r := ts then
    if tok c ":" then
      guard (names.length == 1 && (v.text.all ThorInput.digit || (ThorFrontRead.boolean v).isSome))
      let (value,_) ← evaluate ctx env [v]
      let [name] := names | none
      -- Named scalar constants retain their literal category for overload ranking.
      let scope ← ThorFrontScope.declare env.scope (str name) value.ty
      let e := {env with scope := scope, sites := (str name,name.pos)::env.sites, frozen := name.pos::env.frozen}
      return (localSites ctx.key.proc.1 names,e,r)
  let (ty,tr,_,tail) ← writtenType ctx env ts
  let immutable := tail.head?.any (tok · ">")
  let (rhs,rest) ← if immutable || tail.head?.any (tok · "=") then do
      let (vs,r) ← values ctx env tail.length tail.tail
      let xs := vs.flatMap slots
      guard (names.length == xs.length && xs.all fun (t,h) => h.isNone && (concrete ty t).isSome)
      pure (vs.foldr (fun v z => join v.trace z) {},r)
    else some ({},tail)
  let (e,_) ← assign ctx.key.proc.1 env true names (names.map fun _ => (ty,none))
  let later := if immutable then {e with frozen := names.map (·.pos) ++ e.frozen} else e
  return (join (localSites ctx.key.proc.1 names) (join tr rhs),later,rest)

-- Recognize contiguous compound operators only. A comparison such as
-- x == y is never an assignment introducer in a control header.
def updateOp (ts : Tokens) : Option (String × Tokens) := do
  let (op,_,eq::tail) ← ThorFrontConstant.operator ts | none
  guard (tok eq "=" && ["+","-","*","/","%","%%","|","~","&","&~","<<",">>"].contains op)
  let t::_ := ts | none
  guard (t.pos + op.length == eq.pos)
  return (op,tail)

def update (ctx : Context) (env : Env) (x : Token) (op : String) (ts : Tokens) :
    Option (Trace × Env × Tokens) := do
  let pos ← env.sites.lookup (str x)
  guard (!env.frozen.contains pos)
  let (a,[]) ← evaluate ctx env [x] | none
  let (b,r) ← evaluate ctx env ts
  let out ← resultType op a b
  guard ((concrete a.ty out).isSome)
  return (join a.trace b.trace,env,r)

-- Indexed destinations are expressions with their own reads, facts and
-- call sites. Parse the address before consuming an assignment separator.
-- Keep callback-valued stores outside this projection until their per-element
-- flow can be represented.
def indexedPlaces (ctx : Context) (env : Env) :
    Nat → Tokens → Option (List Value × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let x::l::_ := ts | none
    guard (tok l "[")
    let pos ← env.sites.lookup (str x)
    guard (!env.frozen.contains pos)
    let (v,rest) ← expr ctx env (ts.length+1) 8 ts
    guard (v.callback.isNone && single v && v.trace.facts.any fun fact =>
      fact.lo == x.pos && fact.hi == v.hi && fact.kind == "Index")
    if rest.head?.any (tok · ",") then
      let (more,r) ← indexedPlaces ctx env n rest.tail
      return (v::more,r)
    return ([v],rest)

def indexedWrite (ctx : Context) (env : Env) (ts : Tokens) :
    Option (Trace × Env × Tokens) := do
  let (places,sep) ← indexedPlaces ctx env ts.length ts
  let tr := places.foldr (fun v rest => join v.trace rest) {}
  if let some (op,tail) := updateOp sep then
    let [p] := places | none
    let (v,r) ← evaluate ctx env tail
    let ty ← resultType op p v
    guard ((concrete p.ty ty).isSome)
    return (join tr v.trace,env,r)
  let eq::rest := sep | none
  guard (tok eq "=" && !rest.head?.any (tok · "="))
  let (rhs,r) ← values ctx env rest.length rest
  let vs := rhs.flatMap slots
  guard (places.length == vs.length && (places.zip vs).all fun (p,t,h) =>
    h.isNone && (concrete p.ty t).isSome)
  return (join tr (rhs.foldr (fun v more => join v.trace more) {}),env,r)

def statement (ctx : Context) (header : Bool) (env : Env) (t : Token) (ts : Tokens) :
    Option (Trace × Env × Tokens) := do
  let atEnd := fun xs : Tokens => xs.head?.any (fun a => boundary a || (header && bodyStart a))
  if tok t "return" && atEnd ts then
    guard (ctx.body.results.all (·.label.isSome))
    return ({flow := .done},env,ts)
  let lhs := targets (t::ts)
  if lhs.isNone then
    if ts.head?.any (tok · "[") then
      if let some out := indexedWrite ctx env (t::ts) then
        guard (atEnd out.2.2)
        return out
    if let some (names,start) := together (t::ts) then
      let out ← typed ctx env names start
      guard (atEnd out.2.2)
      return out
    if let some (op,tail) := updateOp ts then
      let out ← update ctx env t op tail
      guard (atEnd out.2.2)
      return out
  let start := if tok t "return" || tok t "defer" then ts else
    (lhs.map (·.2.2.2)).getD (t::ts)
  let (rhs,rest) ← values ctx env (start.length+1) start
  guard (atEnd rest)
  let tr := rhs.foldr (fun v rest => join v.trace rest) {}
  let outputs := rhs.flatMap slots
  if let some (ns,isNew,immutable,_) := lhs then
    -- Blanks consume slots but cannot introduce a declaration by themselves.
    guard (!isNew || ns.any fun n => !tok n "_")
    let (later,links) ← assign ctx.key.proc.1 env isNew ns outputs
    let links := if isNew then localSites ctx.key.proc.1 ns else links
    let laterEnv := if immutable then {later with frozen := ns.map (·.pos) ++ later.frozen} else later
    -- Index the flattened result slots, including blanks and the extra
    -- slots of an earlier multi-result call. Resolve every RHS before writes.
    let srcs := rhs.flatMap fun v => v.callback.map Prod.snd :: v.extra.map (fun _ => none)
    let mut ws : ThorFrontFlow.Writes := []
    for (n,source) in ns.zip srcs do
      if tok n "_" then continue
      if let some src := source then
        let pos ← later.sites.lookup (str n)
        guard (!ws.any (·.1 == .localAt (ctx.key.proc.1,pos)))
        ws := (.localAt (ctx.key.proc.1,pos),src)::ws
    return (recordFlow (join links tr) ws,laterEnv,rest)
  -- Only an explicit return may list several expressions. The implicit
  -- form accepts a single expression with any number of result slots.
  guard (tok t "return" || rhs.length == 1)
  let final := match rest.dropWhile (tok · ";") with
    | [close] => tok close "}"
    | _ => false
  if tok t "return" || (ctx.body.owner.payload.head?.any (tok · "fn") &&
      !tok t "defer" && final) then
    let expected ← ThorFrontResults.instantiate ctx.key.env ctx.body.results
    guard (returns expected rhs)
  if tok t "return" then
    return ({tr with flow := ThorFrontFlow.thenDo tr.flow .done},env,rest)
  if tok t "defer" && tr.flow != .skip then
    return ({tr with flow := .unsupported},env,rest)
  return (tr,env,rest)

-- The apparent name of a reference iterator starts one byte after its
-- declaration site. The iterable sees no iterator bindings, even when the
-- binder shadows a local with exactly the same spelling.
structure Iterator where
  name : Token
  amp : Option Token

def iterator : Tokens → Option (Iterator × Tokens)
  | amp::x::tail => do
    if tok amp "&" then
      guard (identifier x.text && !tok x "_")
      return (⟨x,some amp⟩,tail)
    guard (identifier amp.text || tok amp "_")
    return (⟨amp,none⟩,x::tail)
  | _ => none

structure BindingSpec where
  it : Iterator
  annotation : Option (Ty × Trace) := none

-- Both annotations see the incoming scope. The second binder requires
-- parentheses to distinguish it from a tuple of typed names.
def bindingSpec (ctx : Context) (env : Env) (index : Bool) (ts : Tokens) :
    Option (BindingSpec × Tokens) := do
  let grouped := ts.head?.any (tok · "(")
  let (it,rest) ← iterator (if grouped then ts.tail else ts)
  if !rest.head?.any (tok · ":") then
    guard (!grouped)
    return (⟨it,none⟩,rest)
  guard ((!index || grouped) && it.amp.isNone)
  let (ty,tr,_,r) ← writtenType ctx env rest.tail
  if grouped then guard (r.head?.any (tok · ")"))
  return (⟨it,some (ty,tr)⟩,if grouped then r.tail else r)

def rangeStart (ctx : Context) (env : Env) (ts : Tokens) :
    Option (BindingSpec × Option BindingSpec × Tokens) := do
  let (x,t::tail) ← bindingSpec ctx env false ts | none
  if tok t "in" then return (x,none,tail)
  guard (tok t ",")
  let (y,k::r) ← bindingSpec ctx env true tail | none
  guard (tok k "in")
  return (x,some y,r)

def introduce (file : Nat) (env : Env) (it : Iterator) (ty : Ty) (reference : Bool) :
    Option (Trace × Env) := do
  if tok it.name "_" then return ({},env)
  let some amp := it.amp | return (localSites file [it.name],← bindLocal env it.name ty)
  guard reference
  let declared := {it.name with pos := amp.pos}
  let facts := [Fact.mk amp.pos (stop it.name) "Unary" "&" (render (.wrap "^" ty))]
  let tr : Trace := {facts := facts, refs := [(it.name.pos,(file,amp.pos))]}
  return (tr,← bindLocal env declared ty)

def installBinder (file : Nat) (env : Env) (b : BindingSpec) (ty : Ty) (reference : Bool) :
    Option (Trace × Env) := do
  let some (given,tr) := b.annotation | return ← introduce file env b.it ty reference
  guard (number given && number ty && !tok b.it.name "_")
  -- The native packet represents a typed name by FieldValue. Its field
  -- is a label, so only the type expression contributes lexical uses.
  return (tr,← bindLocal env b.it.name given)

def rangeValue (ctx : Context) (env : Env) (start : Tokens) : Option (Value × Bool × Tokens) := do
  let (v,tail) ← evaluate ctx env start
  guard (single v)
  if let a::b::c::more := tail then
    if tok a "." && tok b "." && nextTo a b && nextTo b c && (tok c "<" || tok c "=") then
      guard (number v.ty)
      let (upper,rest) ← evaluate ctx env more
      guard (number upper.ty)
      return (← binary (".." ++ str c) v upper,true,rest)
  return (v,false,tail)

def traversal (ctx : Context) (env : Env) (x : BindingSpec) (y : Option BindingSpec) (ts : Tokens) :
    Option (Trace × Env × Tokens) := do
  let (v,interval,tail) ← rangeValue ctx env ts
  let file := ctx.key.proc.1
  if interval then
    guard y.isNone
    if let some (given,_) := x.annotation then guard (concrete given v.ty).isSome
    let (decl,head) ← installBinder file env x v.ty false
    return (join decl v.trace,head,tail)
  guard x.annotation.isNone
  let (first,second,byRef) ← (do
    if let .mapOf key value := underlying v.ty then
      guard (!y.any (·.annotation.isSome))
      return (key,value,false)
    let source := match underlying v.ty with
      | .wrap "^" t => t
      | t => t
    return (← elem source,Ty.atom "int" false,true))
  let (tx,e) ← installBinder file env x first byRef
  let (ty,h) ← match y with
    | none => some ({},e)
    | some j => do
      if let some (ty,_) := j.annotation then guard (intTy ty)
      let (tr,body) ← installBinder file e j second false
      pure (tr,if j.annotation.isSome then {body with frozen := j.it.name.pos::body.frozen} else body)
  return (join tx (join ty v.trace),h,tail)

theorem typedBinding {file env it ty given tr ref trace e}
    (ok : installBinder file env ⟨it,some (given,tr)⟩ ty ref = some (trace,e)) :
    trace = tr ∧ ThorFrontScope.resolve e.scope (str it.name) = some (localType given) ∧
    e.sites.lookup (str it.name) = some it.name.pos := by
  simp [installBinder,Option.bind_eq_some_iff] at ok
  exact ⟨ok.2.2.symm,fresh ok.2.1⟩

theorem iteratorBinding {file env t ty ref tr e}
    (ok : introduce file env ⟨t,none⟩ ty ref = some (tr,e)) (named : tok t "_" = false) :
    ThorFrontScope.resolve e.scope (str t) = some (localType ty) ∧
    e.sites.lookup (str t) = some t.pos := by
  simp [introduce,named,Option.bind_eq_some_iff] at ok
  exact fresh ok.1

structure Header where
  init : Trace := {}
  test : Trace := {}
  post : Trace := {}
  env : Env
  subject : Ty := booleanTy
  body : Tokens

def header (ctx : Context) (env : Env) (kind : String) (ts : Tokens) : Option Header := do
  let loop := kind == "for"
  let switch := kind == "switch"
  let scope := enter env
  if loop then
    if let some (x,y,start) := rangeStart ctx scope ts then
      let (tr,h,r) ← traversal ctx scope x y start
      return {init := tr,env := h,body := r}
  let first::rest := ts | none
  let (init,h,condTokens,hasInit) ← (do
    if loop && tok first ";" then return (Trace.mk [] [] [] [] .skip,scope,rest,true)
    if (targets ts).isSome || (together ts).isSome || (updateOp rest).isSome then
      let (tr,e,sep::after) ← statement ctx true scope first rest | none
      guard (tok sep ";")
      return (tr,e,after,true)
    return ({},scope,ts,false))
  let c::_ := condTokens | none
  if (switch || (loop && !hasInit)) && bodyStart c then
    return {init := init,env := h,body := condTokens}
  let (cond,subject,tail) ← (do
    if loop && hasInit && tok c ";" then return (Trace.mk [] [] [] [] .skip,booleanTy,condTokens)
    let (v,r) ← evaluate ctx h condTokens
    guard (single v && (switch || isBool v.ty))
    return (v.trace,v.ty,r))
  if loop && hasInit then
    let semi::t::r := tail | none
    guard (tok semi ";")
    if bodyStart t then return {init := init,test := cond,env := h,body := t::r}
    guard (((targets (t::r)).any fun (_,fresh,_,_) => !fresh) || (updateOp r).isSome)
    let (post,_,body) ← statement ctx true h t r
    return {init := init,test := cond,post := post,env := h,body := body}
  return {init := init,test := cond,env := h,subject := subject,body := tail}

inductive Region where
  | block
  | one
  | arm
  | cases (subject : Ty) (fallback : Bool)
  deriving DecidableEq

structure Control where
  loop : Bool := false
  arm : Bool := false
  deferred : Bool := false

abbrev Result := Option (Trace × Env × Tokens)
abbrev Reader := Region → Control → Env → Tokens → Result

def readBranch (sub : Reader) (ctrl : Control) (e : Env) : Tokens → Result
  | t::ts => do
    if tok t "{" then return ← sub .block ctrl (enter e) ts
    guard (tok t "do")
    return ← sub .one ctrl (enter e) ts
  | [] => none

-- Each label is read before its own block. Comma-separated comparisons
-- may skip remaining labels. Their callback observations are conditional.
def labels (ctx : Context) (env : Env) (subject : Ty) :
    Nat → Tokens → Option (Trace × Tokens)
  | 0,_ | _,[] => none
  | n+1,t::ts => do
    let cmp := (ThorFrontConstant.operator (t::ts)).filter fun (op,_,_) =>
      ["<",">","<=",">="].contains op
    let start := (cmp.map (·.2.2)).getD (t::ts)
    let (v,range,d::rest) ← rangeValue ctx env start | none
    guard (!range || cmp.isNone)
    guard (single v && (combine subject v.ty).isSome)
    if tok d ":" then return (v.trace,rest)
    guard (tok d ",")
    let (more,r) ← labels ctx env subject n rest
    let tr := join v.trace more
    return ({tr with flow := .branch v.trace.flow tr.flow},r)

def casesAt (sub : Reader) (ctx : Context) (ctrl : Control) (env : Env) (subject : Ty)
    (fallback : Bool) (t : Token) (ts : Tokens) : Result := do
  if tok t "}" then return ({},env,ts)
  if tok t ";" then return ← sub (.cases subject fallback) ctrl env ts
  guard (tok t "case")
  let other := ts.head?.any (tok · ":")
  guard (!(other && fallback))
  let (checks,body) ← if other then some ({},ts.tail) else labels ctx env subject ts.length ts
  let (arm,_,tail) ← sub .arm {ctrl with arm := true} (enter env) body
  let (later,_,r) ← sub (.cases subject (fallback || other)) ctrl env tail
  let tr := join checks (join arm later)
  -- A default may occur before other labels. Overapproximate both paths.
  let flow := ThorFrontFlow.thenDo checks.flow (.branch arm.flow later.flow)
  return ({tr with flow := flow},env,r)

-- A runtime control header, each arm and each nested block are private to
-- that statement. Only the selected compile-time block can export locals.
def privateFrame (e : Env) (child : Result) : Result := do
  let (tr,_,tail) ← child
  return (tr,e,tail)

theorem restored {e child tr inner tail} (ok : privateFrame e child = some (tr,inner,tail)) :
    inner = e ∧ ∃ localEnv, child = some (tr,localEnv,tail) := by
  simp [privateFrame,Option.bind_eq_some_iff] at ok
  obtain ⟨a,b,c,h,rfl,rfl,rfl⟩ := ok
  exact ⟨rfl,b,h⟩


def chooseFrame (active : Bool) (yes no : Env) := if active then yes else no

theorem selectedFrame (b : Bool) (a c : Env) (name : String) :
    (chooseFrame b a c).sites.lookup name =
    (if b then a.sites.lookup name else c.sites.lookup name) := by cases b <;> rfl

-- Native traversal still reports operators and uses in an inactive arm.
-- Its declarations do not enter the resolver. A later inactive use may
-- see an earlier active binding in the same transparent frame.
def inactive (file : Nat) (code : Tokens) (visible : Env) (tr : Trace) : Trace :=
  let localDefs := tr.refs.filterMap fun (atUse,f,site) =>
    if f == file && atUse == site then some site else none
  let refs := tr.refs.filterMap fun (atUse,f,site) => do
    if f != file || !localDefs.contains site then return (atUse,f,site)
    let name ← code.find? (·.pos == site)
    let prev ← visible.sites.lookup (str name)
    guard (prev < atUse)
    return (atUse,file,prev)
  {tr with refs := refs, flow := .skip}

def conditionalFrame (file : Nat) (code : Tokens) (base : Env) (active : Bool)
    (yes no : Trace) (a b : Env) : Trace × Env :=
  let t := if active then join yes (inactive file code a no)
    else join (inactive file code base yes) no
  (t,chooseFrame active a b)

theorem conditionalFlow (file code base active yes no a b) :
    (conditionalFrame file code base active yes no a b).1.flow =
      if active then yes.flow else no.flow := by
  cases active <;> cases h : yes.flow <;> simp [conditionalFrame,join,inactive,h,ThorFrontFlow.thenDo]

def oneAt (sub : Reader) (ctx : Context) (ctrl : Control) (env : Env)
    (t : Token) (ts : Tokens) : Result := do
  if tok t "break" || tok t "continue" then
    let leave := tok t "break"
    guard (ts.head?.any boundary && (ctrl.loop || (leave && ctrl.arm)))
    -- Switch-local exits must never escape to an enclosing loop. Decline
    -- callback target analysis when it would need a distinct break handler.
    let how := if !leave then ThorFrontFlow.Code.again else if ctrl.arm then .unsupported else .leave
    return ({flow := how},env,ts)
  if tok t "{" then return ← privateFrame env (sub .block ctrl (enter env) ts)
  if tok t "defer" then
    let (tr,_,r) ← sub .one {deferred := true} (enter env) ts
    return ({tr with flow := if tr.flow == .skip then .skip else .unsupported},env,r)
  if tok t "when" then
    let (c,l::start) ← ThorFrontRead.condition ts | none
    let active ← ThorFrontFiles.value ctx.world.catalog.flags c
    guard (tok l "{")
    let (yes,a,tail) ← sub .block ctrl env start
    let (no,b,rest) ← (do
      if let e::k::r := tail then
        if tok e "else" then
          if tok k "when" then return ← sub .one ctrl env (k::r)
          guard (tok k "{")
          return ← sub .block ctrl env r
      return ({},env,tail))
    let (tr,chosen) := conditionalFrame ctx.key.proc.1 ctx.body.code env active yes no a b
    return (tr,chosen,rest)
  if tok t "if" || tok t "for" || tok t "switch" then
    let h ← header ctx env (str t) ts
    if tok t "switch" then
      let l::start := h.body | none
      guard (tok l "{")
      let (cases,_,r) ← sub (.cases h.subject false) ctrl h.env start
      return (join h.init (join h.test cases),env,r)
    let loop := tok t "for"
    let bodyCtrl := if loop then {ctrl with loop := true,arm := false} else ctrl
    let (yes,_,tail) ← readBranch sub bodyCtrl h.env h.body
    let (no,_,rest) ← (do
      if let e::l::r := tail then
        if !loop && tok e "else" then
          if tok l "if" then return ← sub .one ctrl h.env (l::r)
          return ← readBranch sub ctrl h.env (l::r)
      return ({},h.env,tail))
    -- Packet order visits the post clause before the body. At runtime
    -- continue executes the post clause too. Only inert callback effects
    -- in post are modeled here, so never reorder a callback write.
    let tr := join h.init (join h.test (join h.post (join yes no)))
    let flow := if loop then
        if h.post.flow != .skip then ThorFrontFlow.Code.unsupported else
          .loop (ThorFrontFlow.thenDo h.test.flow (.branch yes.flow .leave))
      else ThorFrontFlow.thenDo h.test.flow (.branch yes.flow no.flow)
    return ({tr with flow := ThorFrontFlow.thenDo h.init.flow flow},env,rest)
  guard (!(ctrl.deferred && tok t "return"))
  statement ctx false env t ts

def regionAt (ctx : Context) : Nat → Reader
  | 0,_,_,_,_ | _,_,_,_,[] => none
  | n+1,mode,ctrl,env,t::ts => do
    let sub := regionAt ctx n
    if let .cases ty fallback := mode then
      return ← casesAt sub ctx ctrl env ty fallback t ts
    if mode == .arm && (tok t "case" || tok t "}") then return ({},env,t::ts)
    if tok t "}" then
      guard (mode == .block)
      return ({},env,ts)
    if tok t ";" then
      guard (mode != .one)
      return ← sub mode ctrl env ts
    let (tr,e,tail) ← oneAt sub ctx ctrl env t ts
    if mode == .one then return (tr,e,tail)
    let (later,out,r) ← sub mode ctrl e tail
    return (join tr later,out,r)

def statements (ctx : Context) (n : Nat) (env : Env) (ts : Tokens) :
    Option (Trace × Tokens) := do
  let (tr,_,tail) ← regionAt ctx n .block {} (enter env) ts
  return (tr,tail)


-- Inherit type bindings only. The caller's value frame must never be
-- passed to the lifted body, even for a default overridden at every call.
def readDefault (ctx : Context) (lit : ThorFrontCallable.Lift) : Option Trace := do
  let h ← ThorFrontCallable.specialize ctx.key.env lit.handler
  guard (lit.params.length == h.inputs.length)
  let locals := lit.params.zip h.inputs ++ h.outputs.filterMap fun o => o.label.map (·,o.ty)
  let frame := ThorFrontCallable.frame (locals.map fun (t,ty) => (str t,ty))
  let env := Env.mk frame (locals.map fun (t,_) => (str t,t.pos)) [] []
  let owner := {ctx.body.owner with payload := lit.keyword::lit.body}
  let body := {ctx.body with owner := owner, results := h.outputs, fields := [], valueNames := [], captures := [], code := lit.body}
  let (tr,[]) ← statements {ctx with body := body} (lit.body.length+1) env lit.body | none
  return tr

def defaultFact (env : Bindings) (f : Fallback) : Option Fact := do
  let t ← substitute env f.ty
  let v ← ThorFrontConstant.eval env f.term
  guard (ThorFrontConstant.fits t v)
  return ⟨f.lo,f.hi,"Default","",ThorFrontConstant.display v⟩

theorem evaluatedDefault {env f fact} (ok : defaultFact env f = some fact) :
    ∃ t v, substitute env f.ty = some t ∧ ThorFrontConstant.eval env f.term = some v ∧
      ThorFrontConstant.fits t v ∧ fact = ⟨f.lo,f.hi,"Default","",ThorFrontConstant.display v⟩ := by
  simp [defaultFact,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,h,v,e,a,rfl⟩ := ok
  exact ⟨t,v,h,e,a,rfl⟩

def readBody (ctx : Context) (env : Env) : Option (Trace × Tokens) := do
  let os ← ThorFrontResults.instantiate ctx.key.env ctx.body.results
  let facts ← ctx.body.fallbacks.mapM (defaultFact ctx.key.env)
  let defaults ← ctx.body.captures.mapM (readDefault ctx)
  let (main,r) ← statements ctx (ctx.body.code.length+1) env ctx.body.code
  let tr := defaults.foldr join main
  let ws : ThorFrontFlow.Writes := env.handlers.map fun (i,_) =>
    (.localAt (ctx.key.proc.1,i),.value (.formal (ctx.key.proc.1,i)))
  let start := if ws.isEmpty then main.flow else ThorFrontFlow.thenDo (.write ws) main.flow
  -- A lifted default runs in a separate invocation, never as a prefix
  -- that could return before the enclosing procedure starts.
  let flow := defaults.foldr (fun d tail => ThorFrontFlow.Code.branch d.flow tail) start
  return ({tr with flow := flow, facts := resultsAt "Returns" ctx.body.start.2 os ++ (facts ++ tr.facts)},r)

def roots (w : World) := w.bodies.filterMap fun b =>
  if b.names.isEmpty then some (Key.mk b.start []) else none

def analyze (w : World) (k : Key) : Option Trace := do
  let b ← w.bodies.find? (·.start == k.proc)
  guard (admitted b k.env)
  let ctx := Context.mk w b k
  let env ← initial ctx
  let (tr,[]) ← readBody ctx env | none
  guard (tr.uses.all fun u => decide (dispatch w b.owner k u.call = some u))
  return tr

theorem checked {w k tr} (ok : analyze w k = some tr) :
    ∃ b ∈ w.bodies, b.start = k.proc ∧ admitted b k.env ∧
      ∃ env, initial ⟨w,b,k⟩ = some env ∧
      readBody ⟨w,b,k⟩ env = some (tr,[]) ∧
      ∀ u ∈ tr.uses, dispatch w b.owner k u.call = some u := by
  simp [analyze,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨b,seen,allowed,env,params,out,rest,parsed,h⟩ := ok
  cases rest with
  | cons => contradiction
  | nil =>
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨every,rfl⟩ := h
    exact ⟨b,List.mem_of_find?_eq_some seen,by simpa using List.find?_some seen,
      allowed,env,params,parsed,every⟩

theorem mappedMember {α β : Type} {xs : List α} {ys : List β} {fn : α → Option β} {x}
    (ok : xs.mapM fn = some ys) (mem : x ∈ xs) : ∃ y ∈ ys, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,rest,t,eq⟩ := ok
    cases eq
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ⟨v,by simp,h⟩
    · obtain ⟨y,found,r⟩ := ih t inside
      exact ⟨y,List.mem_cons_of_mem _ found,r⟩

theorem checkedDefaults {w k tr} (ok : analyze w k = some tr) :
    ∃ b ∈ w.bodies, b.start = k.proc ∧ admitted b k.env ∧
      ∀ f ∈ b.fallbacks, ∃ fact ∈ tr.facts, defaultFact k.env f = some fact := by
  obtain ⟨b,mem,pos,allowed,_,_,body,_⟩ := checked ok
  simp only [readBody,bind,Option.bind_eq_some_iff] at body
  obtain ⟨_,_,facts,found,_,_,⟨_,_⟩,_,eq⟩ := body
  cases eq
  refine ⟨b,mem,pos,allowed,?_⟩
  intro f h
  obtain ⟨fact,included,computed⟩ := mappedMember found h
  exact ⟨fact,List.mem_append_right _ (List.mem_append_left _ included),computed⟩

theorem checkedResults {w k tr} (ok : analyze w k = some tr) :
    ∃ b ∈ w.bodies, b.start = k.proc ∧ ∃ os tail,
      ThorFrontResults.instantiate k.env b.results = some os ∧
      tr.facts = resultsAt "Returns" b.start.2 os ++ tail ∧
      ∀ (i : Nat) (o : Output), b.results[i]? = some o →
        ∃ y : Output, os[i]? = some y ∧ y.label = o.label ∧ substitute k.env o.ty = some y.ty := by
  obtain ⟨b,mem,pos,_,_,_,body,_⟩ := checked ok
  simp only [readBody,bind,Option.bind_eq_some_iff] at body
  obtain ⟨os,slots,facts,_,defs,_,⟨main,rs⟩,_,eq⟩ := body
  cases eq
  exact ⟨b,mem,pos,os,facts ++ (defs.foldr join main).facts,slots,rfl,(ThorFrontResults.slot slots).2⟩

-- The supplied row count is only fuel. Neither the proposed keys nor
-- their order, substitutions, body facts or successor edges drive discovery.
abbrev Nodes := List (Key × Trace)

def successors (k : Key) (tr : Trace) := tr.uses.map (next k)

def walk (w : World) : Nat → List Key → Nodes → Option Nodes
  | 0,_,_ => none
  | fuel+1,todo,seen => do
    match todo.find? (!(seen.map Prod.fst).contains ·) with
    | none => return seen
    | some k =>
      let tr ← analyze w k
      walk w fuel (todo ++ successors k tr) (seen ++ [(k,tr)])

inductive Reached (w : World) : Key → Prop
  | root {k} : k ∈ roots w → Reached w k
  | edge {k tr u} : Reached w k → analyze w k = some tr →
      u ∈ tr.uses → Reached w (next k u)

def Closed (w : World) (ns : Nodes) := ∀ k t, (k,t) ∈ ns →
  analyze w k = some t ∧ ∀ u ∈ t.uses, next k u ∈ ns.map Prod.fst

theorem invariant {w n todo seen out} (ok : walk w n todo seen = some out)
    (pending : ∀ k ∈ todo, Reached w k)
    (prior : ∀ k ∈ seen.map Prod.fst, Reached w k)
    (distinct : (seen.map Prod.fst).Nodup)
    (checkedNodes : ∀ k t, (k,t) ∈ seen → analyze w k = some t ∧
        ∀ u ∈ t.uses, next k u ∈ todo) :
    (out.map Prod.fst).Nodup ∧ (∀ k ∈ out.map Prod.fst, Reached w k) ∧
      (∀ k ∈ todo, k ∈ out.map Prod.fst) ∧ Closed w out := by
  induction n generalizing todo seen with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · rename_i done
      replace ok := Option.some.inj ok
      subst out
      have all : ∀ k ∈ todo, k ∈ seen.map Prod.fst := by simpa using List.find?_eq_none.mp done
      refine ⟨distinct,prior,all,?_⟩
      intro k t h
      obtain ⟨a,b⟩ := checkedNodes k t h
      exact ⟨a,fun u m => all _ (b u m)⟩
    · rename_i k found
      obtain ⟨tr,res,more⟩ := Option.bind_eq_some_iff.mp ok
      have reach := pending k (List.mem_of_find?_eq_some found)
      have fresh : k ∉ seen.map Prod.fst := by simpa using List.find?_some found
      have all : ∀ q ∈ todo ++ successors k tr, Reached w q := by
        intro q mem
        rcases List.mem_append.mp mem with old|step
        · exact pending _ old
        obtain ⟨u,h,rfl⟩ := List.mem_map.mp step
        exact .edge reach res h
      have prev : ∀ q ∈ (seen ++ [(k,tr)]).map Prod.fst, Reached w q := by
        simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton]
        rintro q (h|rfl)
        · exact prior q h
        · exact reach
      have nd : ((seen ++ [(k,tr)]).map Prod.fst).Nodup := by
        simp only [List.map_append,List.map_cons,List.map_nil]
        exact List.nodup_append.mpr ⟨distinct,by simp,by
          intro a ha b hb eq
          cases List.mem_singleton.mp hb
          exact fresh (eq ▸ ha)⟩
      have recur := ih more all prev nd
      have updated : ∀ a t, (a,t) ∈ seen ++ [(k,tr)] → analyze w a = some t ∧
          ∀ u ∈ t.uses, next a u ∈ todo ++ successors k tr := by
        intro a t h
        rcases List.mem_append.mp h with old|new
        · obtain ⟨x,y⟩ := checkedNodes a t old
          exact ⟨x,fun u m => List.mem_append_left _ (y u m)⟩
        simp at new
        obtain ⟨rfl,rfl⟩ := new
        exact ⟨res,fun u m => List.mem_append_right _ (List.mem_map.mpr ⟨u,m,rfl⟩)⟩
      obtain ⟨d,r,s,c⟩ := recur updated
      exact ⟨d,r,fun q m => s _ (List.mem_append_left _ m),c⟩

theorem exactKeys {w n out} (ok : walk w n (roots w) [] = some out) :
    (out.map Prod.fst).Nodup ∧ Closed w out ∧
      ∀ k, k ∈ out.map Prod.fst ↔ Reached w k := by
  obtain ⟨nd,reach,all,c⟩ := invariant ok (fun _ m => .root m) (by simp) (by simp) (by simp)
  refine ⟨nd,c,fun k => ⟨reach k,?_⟩⟩
  intro path
  induction path with
  | root mem => exact all _ mem
  | edge _ checkedBody edge ih =>
    obtain ⟨⟨k,t⟩,mem,eq⟩ := List.mem_map.mp ih
    cases eq
    obtain ⟨same,steps⟩ := c k t mem
    rw [same] at checkedBody
    cases checkedBody
    exact steps _ edge

end ThorFrontBodies
