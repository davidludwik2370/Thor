import ThorStructured

/- Specialization from declarations, not from evidence supplied by an emitter.
   Concrete cells in this fragment are signed 64-bit int and signed i32.
   A binding is the declaration's offset, never just a procedure signature. -/
namespace ThorCalls
open ThorInput (Bytes word)

inductive Kind where
  | wide | narrow
  deriving DecidableEq, Repr

inductive Ref where
  | fixed (ty : Kind) | param | dependent
  deriving DecidableEq, Repr

abbrev Slots := List (Bytes × Kind)

inductive Constraint where
  | types (allowed : List Kind)
  | values (allowed : List Int)
  | interval (lo hi : Int) (inclusive : Bool)

def holds (t : Kind) (n : Int) : Constraint → Bool
  | .types xs => xs.contains t
  | .values xs => xs.contains n
  | .interval l h closed => decide (l ≤ n) && (if closed then decide (n ≤ h) else decide (n < h))

def comparisons (t : Kind) (n : Int) : Constraint → Bool
  | .types xs => xs.foldr (fun k b => (t == k) || b) false
  | .values xs => xs.foldr (fun k b => (n == k) || b) false
  | .interval l h closed => !(decide (n < l) || (if closed then decide (h < n) else decide (h ≤ n)))

theorem filtering (t n c) : comparisons t n c = holds t n c := by
  cases c with
  | types xs => induction xs with
    | nil => rfl
    | cons x xs ih => simp [comparisons,holds] at *; rw [ih]; apply Bool.eq_iff_iff.mpr; simp
  | values xs => induction xs with
    | nil => rfl
    | cons x xs ih => simp [comparisons,holds] at *; rw [ih]; apply Bool.eq_iff_iff.mpr; simp
  | interval l h b => apply Bool.eq_iff_iff.mpr; cases b <;> simp [comparisons,holds] <;> omega

inductive Extra where
  | single
  | second (name : Bytes) (ty : Kind)
  | handler (name : Bytes) (checkedFn : Bool) (fallback : Option Nat)
  deriving DecidableEq, Repr

inductive Arg where
  | omitted
  | given (label name : Bytes)
  | overrideType (name : Bytes) (ty : Kind)
  deriving DecidableEq, Repr

structure Span where
  start : Nat
  argStart : Nat
  argEnd : Nat
  close : Nat
  deriving DecidableEq, Repr

inductive Expr where
  | localVar (name : Bytes)
  | small (n : Nat)
  | convert (ty : Kind) (e : Expr)
  | binary (minus : Bool) (a b : Expr)
  | pack (a b : Expr)
  | ifZero (name : Bytes) (yes no : Expr)
  | invoke (site : Span) (name : Bytes) (arg : Expr) (extra : Arg)
  deriving DecidableEq, Repr

structure Decl where
  id : Nat
  name : Bytes
  param : Bytes
  input : Ref
  results : List (Bytes × Ref)
  body : Expr
  pureFn : Bool := false
  extra : Extra := .single
  accepts : Option (List Kind) := none
  metadata : Option Bytes := none
  typeDefault : Bool := false
  deriving Repr

structure Program where
  defs : List Decl
  groups : List (Bytes × List Bytes) := []
  deriving Repr

-- None means no callback parameter. Some none is a checked nil alternative.
structure Key where
  id : Nat
  input : Kind
  second : Option Kind
  callback : Option (Option Nat)
  dependent : Option Kind
  results : Slots
  pureFn : Bool
  deriving DecidableEq, Repr

structure Site where
  owner : Key
  span : Span
  selected : Option Key
  results : Slots
  argc : Nat
  lifted : Option Nat := none
  indirect : Bool := false
  deriving DecidableEq, Repr

inductive Plan where
  | fetch (i : Nat)
  | number (n : Nat)
  | convert (t : Kind) (a : Plan)
  | binary (t : Kind) (minus : Bool) (a b : Plan)
  | pack (a b : Plan)
  | ifZero (yes no : Plan)
  | enter (site : Site) (arguments : Plan)
  deriving DecidableEq, Repr

def uses : Plan → List Site
  | .fetch _ | .number _ => []
  | .convert _ a => uses a
  | .binary _ _ a b | .pack a b | .ifZero a b => uses a ++ uses b
  | .enter s a => uses a ++ [s]

def resolveType (t : Kind) (dep : Option Kind) : Ref → Option Kind
  | .fixed k => some k
  | .param => some t
  | .dependent => dep

-- The single dependent slot comes after the callback. No default expression
-- is present in the returned plan. The argument to the query is type-only.
def query (k : Key) : Option Kind :=
  match k.results with
  | [(_,t)] => some t
  | _ => none

def outputs (d : Decl) (t : Kind) (dep : Option Kind) : Option Slots :=
  d.results.mapM fun (n,r) => do return (n, ← resolveType t dep r)

def acceptsInput (d : Decl) (t : Kind) :=
  resolveType t none d.input == some t &&
    d.accepts.all (fun ts => holds t 0 (.types ts))

def basic (d : Decl) (t : Kind) : Option Key := do
  guard (d.extra == .single && !d.typeDefault && acceptsInput d t)
  return ⟨d.id,t,none,none,none,← outputs d t none,d.pureFn⟩

def unary (p : Program) (t : Kind) (i : Nat) : Option Key := do
  let d ← p.defs.find? (·.id == i)
  guard d.metadata.isNone
  basic d t

def instanceOf (p : Program) (d : Decl) (t : Kind) (cb : Option Nat) : Option Key := do
  guard (acceptsInput d t)
  match d.extra with
  | .single => basic d t
  | .second _ u =>
    guard (!d.typeDefault)
    return ⟨d.id,t,some u,none,none,← outputs d t none,d.pureFn⟩
  | .handler _ checkedFn _ =>
    let result ← (do
      if let some i := cb then
        let k ← unary p t i
        guard (!checkedFn || k.pureFn)
        query k
      else
        guard (checkedFn && !d.typeDefault)
        return t)
    guard (result == t)
    let dep := if d.typeDefault then some result else none
    return ⟨d.id,t,none,some cb,dep,← outputs d t dep,d.pureFn⟩

def unique {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

theorem sole {α : Type} {xs : List α} {x} (h : unique xs = some x) : xs = [x] := by
  match xs with
  | [] | _::_::_ => contradiction
  | [_] => simp [unique] at h; rw [h]

def candidates (p : Program) (name : Bytes) : List Decl :=
  let names := (p.groups.lookup name).getD [name]
  p.defs.filter fun d => names.contains d.name

def localSlot (d : Decl) (k : Key) (name : Bytes) : Option (Nat × Kind) := do
  if name == d.param then return (0,k.input)
  let .second n t := d.extra | none
  guard (n == name)
  return (1,t)

def callback (p : Program) (d : Decl) (k : Key) (t : Kind) (name : Bytes) :
    Option (Option Nat) := do
  if name == word "nil" then return none
  if let .handler f _ _ := d.extra then
    if name == f then
      guard (k.input == t)
      k.callback
    else global name
  else global name
where
  global (n : Bytes) := do
    let u ← unique ((candidates p n).filterMap fun f => unary p t f.id)
    return some u.id

structure Match where
  key : Key
  other : Option Nat := none
  lifted : Option Nat := none

def matchArgs (p : Program) (d : Decl) (k : Key) (t : Kind) (a : Arg) (f : Decl) :
    Option Match := do
  guard (!k.pureFn || f.pureFn)
  match f.extra,a with
  | .single,.omitted => return { key := ← basic f t }
  | .second n u,.given label v =>
    guard (label.isEmpty || label == n)
    let (slot,w) ← localSlot d k v
    guard (u == w)
    return { key := ← instanceOf p f t none, other := some slot }
  | .handler _ _ (some i),.omitted =>
    return { key := ← instanceOf p f t (some i), lifted := some i }
  | .handler n _ _,.given label v =>
    guard (label.isEmpty || label == n)
    let cb ← callback p d k t v
    return { key := ← instanceOf p f t cb }
  | .handler _ _ _,.overrideType v ty =>
    guard (f.typeDefault && t == ty)
    let cb ← callback p d k t v
    return { key := ← instanceOf p f t cb }
  | _,_ => none

def select (p : Program) (d : Decl) (k : Key) (s : Span) (n : Bytes) (t : Kind) (a : Arg) :
    Option (Site × Option Nat) := do
  if let .handler f _ _ := d.extra then
    if f == n then
      guard (a == .omitted && k.input == t)
      let cb ← k.callback
      let callee ← cb.mapM (unary p t)
      let slots := (callee.map Key.results).getD [([],t)]
      return ({ owner := k, span := s, selected := callee, results := slots,
                argc := 1, indirect := true },none)
  let m ← unique ((candidates p n).filterMap (matchArgs p d k t a))
  return ({ owner := k, span := s, selected := some m.key, results := m.key.results,
            argc := if m.other.isSome then 2 else 1, lifted := m.lifted },m.other)

abbrev Typed := List Kind × Plan

def derive (p : Program) (d : Decl) (k : Key) : Expr → Option Typed
  | .localVar n => do
    let (slot,t) ← localSlot d k n
    return ([t],.fetch slot)
  | .small n => some ([.wide],.number n)
  | .convert t x => do
    let ([_],a) ← derive p d k x | none
    return ([t],.convert t a)
  | .binary sub x y => do
    let ([t],a) ← derive p d k x | none
    let ([u],b) ← derive p d k y | none
    guard (t == u || (match y with | .small _ => true | _ => false))
    return ([t],.binary t sub a b)
  | .pack x y => do
    let ([t],a) ← derive p d k x | none
    let ([u],b) ← derive p d k y | none
    return ([t,u],.pack a b)
  | .ifZero n yes no => do
    guard (n == d.param)
    let (ts,a) ← derive p d k yes
    let (us,b) ← derive p d k no
    guard (ts == us)
    return (ts,.ifZero a b)
  | .invoke s name x a => do
    let ([t],arg) ← derive p d k x | none
    let (site,other) ← select p d k s name t a
    let args := other.elim arg fun i => Plan.pack arg (.fetch i)
    return (site.results.map Prod.snd,.enter site args)

-- Enumerate the type and callback domain, never the runtime call tree.
def keys (p : Program) (d : Decl) : List Key :=
  let choices := match d.extra with
    | .handler .. => none :: p.defs.map (fun (f : Decl) => some f.id)
    | _ => [none]
  [Kind.wide,.narrow].flatMap fun t => choices.filterMap (instanceOf p d t)

abbrev Graph := List (Key × Plan)

def includes (g : Graph) (s : Site) : Bool :=
  match s.selected with
  | none => s.indirect && s.owner.callback == some none
  | some k => (g.lookup k).isSome && k.results == s.results &&
              (!s.owner.pureFn || k.pureFn)

def bound (s : Site) : Bool :=
  !s.indirect || s.owner.callback == some (s.selected.map Key.id)

def closed (g : Graph) :=
  g.all fun (k,b) => (uses b).all fun s => s.owner == k && includes g s && bound s

def elaborate (p : Program) : Option Graph := do
  guard ((p.defs.map Decl.id).eraseDups.length == p.defs.length)
  let g ← p.defs.mapM fun d => do
    let ks := keys p d
    guard (!ks.isEmpty)
    ks.mapM fun k => do
      let (ts,b) ← derive p d k d.body
      guard (ts == k.results.map Prod.snd)
      return (k,b)
  guard (closed g.flatten)
  return g.flatten

theorem every_edge {g : Graph} (ok : closed g = true) {k b s}
    (node : (k,b) ∈ g) (edge : s ∈ uses b) :
    (s.owner = k ∧ includes g s) ∧ bound s := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok _ node) s edge
  simpa using h

theorem linked {g : Graph} {s : Site} {k} (ok : includes g s = true)
    (target : s.selected = some k) :
    ∃ b, g.lookup k = some b ∧ k.results = s.results ∧ (s.owner.pureFn → k.pureFn) := by
  simp only [includes,target,Bool.and_eq_true,Option.isSome_iff_exists,beq_iff_eq] at ok
  obtain ⟨⟨⟨b,h⟩,hr⟩,hp⟩ := ok
  exact ⟨b,h,hr,by intro pure; simp [pure] at hp; exact hp⟩

def evidence (g : Graph) := g.flatMap fun (_,b) => uses b

def replay (g : Graph) (sites : List Site) := decide (evidence g = sites)

theorem exact_sites {g e} (ok : replay g e = true) : evidence g = e := of_decide_eq_true ok

theorem no_reuse {g e} {i : Nat} {s a : Site} (ok : replay g e = true)
    (origin : (evidence g)[i]? = some s) (claim : e[i]? = some a) :
    s.owner = a.owner ∧ s.span = a.span ∧ s.selected = a.selected ∧ s.results = a.results := by
  rw [exact_sites ok,claim] at origin
  cases origin
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem complete {p g} (ok : elaborate p = some g) : closed g := by
  unfold elaborate at ok
  simp only [guard, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,xs,_,_,h,rfl⟩ := ok
  split at h
  · assumption
  · contradiction

theorem identity_at_dispatch {s : Site} (binding : bound s = true)
    (indirect : s.indirect = true) :
    s.owner.callback = some (s.selected.map Key.id) := by
  simpa [bound,indirect] using binding

-- Instantiating a dependent result uses the selected callback's output,
-- after checking that it agrees with the input of the unary endomorphism.
theorem inferred_result {p} {d : Decl} {t i} {k : Key} (dep : d.typeDefault = true)
    (inst : instanceOf p d t (some i) = some k) :
    ∃ cb, unary p t i = some cb ∧ query cb = some t ∧
      k.dependent = some t ∧ k.callback = some (some i) := by
  unfold instanceOf at inst
  cases ex : d.extra <;>
    simp [ex,dep,basic,guard,Option.bind_eq_some_iff] at inst
  obtain ⟨_,v,⟨cb,h,_,q⟩,eq,slots,_,hk⟩ := inst
  subst v
  subst k
  exact ⟨cb,h,q,rfl,rfl⟩

end ThorCalls
