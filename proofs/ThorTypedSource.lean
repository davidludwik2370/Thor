import ThorTyped

/- Resolved Thor expressions, including expression regions with statements.
   'missing' can only stand for an omitted slice endpoint. A place cannot
   cross the public boundary. -/
namespace ThorTyped
namespace Source

structure Alternative where
  op : ThorTranslation.Rel
  bound : Key
  transform : Option (Site × Key)
  arm : Nat
  deriving DecidableEq

def legal (c : Config) (h : Interface) (a : Alternative) :=
  c.fits a.arm && h.lookup a.bound == some .int &&
  match a.transform with
  | none => true
  | some (p,k) => p.ok && h.effects.calls && h.imports.contains k

inductive Expr where
  | selection (selector : Expr) (alts : List Alternative) (fallback : Nat)
  | fixed (p : Site) (address : Bool) (base : Key) (size : Nat) (index : Int)
  | integer (n : Int)
  | flag (b : Bool)
  | missing
  | use (key : Key)
  | neg (x : Expr)
  | interval (closed invert : Bool) (x lo hi : Expr)
  | choose (cond yes no : Expr)
  | call (p : Site) (k : Key) (arg : Expr)
  | index (p : Site) (address : Bool) (base key : Expr)
  | slice (p : Site) (base lo hi : Expr)
  | set (p : Site) (dest rhs : Expr)
  | check (p : Site) (test : Expr)
  | seq (first rest : Expr)
  | early (value : Expr)
  deriving DecidableEq

structure Program where
  api : Interface
  body : Expr

-- Infer from syntax and the enclosing signature, including both branches
-- and elided assertions. No reference to an Odin term or to a run.
def infer (c : Config) (h : Interface) : Expr → Option TypeOf
  | .selection x alts fallback =>
    if infer c h x == some .int && alts.all (legal c h) && c.fits fallback
    then some .int else none
  | .fixed p addr k size n => do
    let .view w ← h.lookup k | none
    guard (p.ok && h.extent k == some size)
    let j := if c.fromEnd then ThorSemantics.offset size n else n
    guard (decide (0 ≤ j ∧ j < size))
    guard (if addr then w && h.effects.writes else h.effects.reads)
    return if addr then .place else .int
  | .integer n => if c.fits n then some .int else none
  | .flag _ => some .flag
  | .missing => some .absent
  | .use key => h.lookup key
  | .neg x => if infer c h x == some .int then some .int else none
  | .interval _ _ x l r =>
    if [infer c h x,infer c h l,infer c h r] == [some .int,some .int,some .int] then
      some .flag else none
  | .choose b x y => do
    guard (infer c h b == some .flag)
    let t ← infer c h x
    guard (t != .absent && infer c h y == some t)
    return t
  | .call p k x =>
    if p.ok && h.effects.calls && h.imports.contains k && infer c h x == some .int
    then some .int else none
  | .index p address a i => do
    let .view w ← infer c h a | none
    guard (p.ok && infer c h i == some .int)
    guard (if address then w && h.effects.writes else h.effects.reads)
    return if address then .place else .int
  | .slice p a l r => do
    let .view w ← infer c h a | none
    let lo ← infer c h l
    let hi ← infer c h r
    guard (p.ok && (lo == .int || lo == .absent) && (hi == .int || hi == .absent))
    return .view w
  | .set p d x =>
    if p.ok && h.effects.writes && infer c h d == some .place && infer c h x == some .int
    then some .unit else none
  | .check p x => if p.ok && infer c h x == some .flag then some .unit else none
  | .seq x y => do
    guard (infer c h x == some .unit)
    let t ← infer c h y
    guard (t != .absent)
    return t
  | .early x => if infer c h x == some h.result then some .unit else none

def valid (c : Config) (p : Program) : Bool :=
  p.api.ok c && infer c p.api p.body == some p.api.result

def atIndex (c : Config) (p : Site) (address : Bool) (base key : Value) : Action :=
  match base,key with
  | .slice v, .num n =>
    let loc := if c.fromEnd then ThorSemantics.locate v n address
      else ThorTranslation.nativeLocation v n address
    access c.checked p (ThorSemantics.bind loc (fetch v address))
  | _,_ => bad

def endpoint (d : Int) : Value → Option Int
  | .absent => some d
  | .num n => some n
  | _ => none

def subview (c : Config) (p : Site) (a l r : Value) : Action :=
  match a with
  | .slice v =>
    match endpoint 0 l, endpoint v.size r with
    | some x, some y =>
      let op := if c.fromEnd then ThorSemantics.project v x y else ThorTranslation.nativeSlice v x y
      access c.checked p (ThorSemantics.bind op (fun u => ThorSemantics.done (.slice u)))
    | _,_ => bad
  | _ => bad

def testRange (closed invert : Bool) (a l r : Value) : Action :=
  match a,l,r with
  | .num x, .num y, .num z => pureValue (.bit (ThorTranslation.inside closed invert x y z))
  | _,_,_ => bad

def first (c : Config) (i : Input) (v : Value) (fallback : Nat) : List Alternative → Action
  | [] => pureValue (.num fallback)
  | a :: rest =>
    let y := argumentValue i a.bound
    let read := match a.transform with
      | none => y
      | some (p,k) => bind y (invoke c i p k)
    bind read fun b => match v,b with
    | .num x,.num n =>
      if ThorTranslation.holds a.op x n then pureValue (.num a.arm)
      else first c i v fallback rest
    | _,_ => bad

def fixedAccess (c : Config) (p : Site) (addr : Bool) (size : Nat) (n : Int) : Value → Action
  | .slice v => if v.size = size then atIndex c p addr (.slice v) (.num n) else bad
  | _ => bad

def eval (c : Config) (i : Input) : Expr → Action
  | .selection x alts fallback => bind (eval c i x) (fun v => first c i v fallback alts)
  | .fixed p addr k size n => bind (argumentValue i k) (fixedAccess c p addr size n)
  | .integer n => pureValue (.num n)
  | .flag b => pureValue (.bit b)
  | .missing => pureValue .absent
  | .use k => argumentValue i k
  | .neg x => bind (eval c i x) fun
    | .num n => pureValue (.num (c.wrap (-n)))
    | _ => bad
  | .interval closed invert x l r =>
    bind (eval c i x) fun v => bind (eval c i l) fun low =>
      bind (eval c i r) (testRange closed invert v low)
  | .choose b x y => bind (eval c i b) fun
    | .bit true => eval c i x
    | .bit false => eval c i y
    | _ => bad
  | .call p k x => bind (eval c i x) (invoke c i p k)
  | .index p addr a x => bind (eval c i a) fun v => bind (eval c i x) (atIndex c p addr v)
  | .slice p a l r => bind (eval c i a) fun v => bind (eval c i l) fun low =>
      bind (eval c i r) (subview c p v low)
  | .set p d x => bind (eval c i d) fun place => bind (eval c i x) (store p place)
  | .check p x => if c.assertions then bind (eval c i x) fun
      | .bit true => pureValue .unit
      | .bit false => failAt p .assertion
      | _ => bad
    else pureValue .unit
  | .seq x y => bind (eval c i x) (fun _ => eval c i y)
  | .early x => bind (eval c i x) (fun v s => ⟨.returned v,s⟩)

def run (c : Config) (s : Program) (i : Input) :=
  eval c i s.body ⟨i.memory,[]⟩

def meaning : ThorBoundary.Meaning Program Config Input Interface Observation where
  valid c s := valid c s = true
  api _ s := s.api
  permits c s i := accepts c s.api i = true
  observes c s i o := run c s i = o

end Source
end ThorTyped
