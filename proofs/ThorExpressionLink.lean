import ThorExpressionOps

/- Compose with the typed call/index family of 8.2. Target leaves are
   independently typed Odin terms. External reads, calls and intrinsics
   use their resolved site, argument pack and result pack. -/
namespace ThorExpressionLink
open ThorFrontInfer (Ty)
open ThorCompositionPilot (World word Bridge Emitter)
open ThorExpressions
open ThorExpressionOps (Op)
open ThorLocalTyping (boolean Expr)
open ThorTyped (Input Interface Config)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {I W : Type}

-- A source-only check. It never runs a lowering, an Odin type checker
-- or either evaluator. It yields a derivation for arbitrary nesting.
def requireEq (x y : Shape) (r : Shape) : Option Shape :=
  if x == y then some r else none

def shape (s : I → Sig) : Source I → Option Shape
  | .values xs => some (xs.map Value.ty)
  | .pair x y => do return (← shape s x) ++ (← shape s y)
  | .apply i x => do requireEq (← shape s x) (s i).args (s i).results
  | .choose g x y => do
    let t ← shape s x
    requireEq (← shape s g) [boolean] (← requireEq (← shape s y) t t)
  | .short _ g y => do
    requireEq (← shape s g) [boolean] (← requireEq (← shape s y) [boolean] [boolean])
  | .recover p x y => do
    let ts ← shape s y
    requireEq (← shape s x) (ts ++ [p.status]) ts

theorem derived {s : I → Sig} {x ts} (ok : shape s x = some ts) : Well s x ts := by
  induction x generalizing ts with
  | values xs => simp [shape] at ok; subst ts; exact .values xs
  | pair x y ix iy =>
    simp [shape,Option.bind_eq_some_iff] at ok
    obtain ⟨_,a,_,b,rfl⟩ := ok
    exact .pair (ix a) (iy b)
  | apply i x ix =>
    simp [shape,Option.bind_eq_some_iff,requireEq] at ok
    obtain ⟨_,a,rfl,rfl⟩ := ok
    exact .apply i (ix a)
  | choose g x y ig ix iy =>
    simp [shape,Option.bind_eq_some_iff,requireEq] at ok
    obtain ⟨_,a,_,b,_,c,⟨rfl,rfl⟩,rfl⟩ := ok
    exact .choose (ig b) (ix a) (iy c)
  | short skip g y ig iy =>
    simp [shape,Option.bind_eq_some_iff,requireEq] at ok
    obtain ⟨_,a,_,b,⟨rfl,rfl⟩,rfl⟩ := ok
    exact .short skip (ig a) (iy b)
  | recover p x y ix iy =>
    simp [shape,Option.bind_eq_some_iff,requireEq] at ok
    obtain ⟨_,a,_,b,rfl,rfl⟩ := ok
    exact .recover p (ix b) (iy a)

theorem complete {s : I → Sig} {x ts} (ok : Well s x ts) : shape s x = some ts := by
  induction ok <;> simp_all [shape,requireEq]

def observe (r : ThorTyped.Observation) : Out World :=
  let u : World := ⟨r.state,some r.result⟩
  match r.result with
  | .normal (.num n) => .ok ⟨r.state,none⟩ [⟨word,[n]⟩]
  | .normal _ => .leave 0 u
  | .stopped .. => .leave 1 u
  | .returned _ => .leave 2 u
  | .diverges _ => .diverge u

def sigOf (t : Option ThorTyped.TypeOf) : Sig :=
  if t == some .int then ⟨[],[word]⟩ else ⟨[],[]⟩

def leaf {A : Type} (infer : A → Option ThorTyped.TypeOf)
    (eval : A → ThorTyped.State → ThorTyped.Observation) : Engine World A where
  signatureOf i := sigOf (infer i)
  run i _ w := if infer i == some .int then observe (eval i w.state) else .leave 0 w

def inputEngine (c : Config) (h : Interface) (a : Input) :=
  leaf (ThorTyped.Source.infer c h) (ThorTyped.Source.eval c a)
def outputEngine (c : Config) (h : Interface) (a : Input) :=
  leaf (ThorTyped.Odin.infer c h) (ThorTyped.Odin.eval c a)

theorem leafLink {c emit} (h : Interface) (a : Input) (p : Bridge c emit) :
    Link (inputEngine c h a) (outputEngine c h a) emit := by
  constructor
  · simp [inputEngine,outputEngine,leaf,p.types]
  · intro i xs w _ u vs eq
    simp only [inputEngine,leaf,sigOf] at eq ⊢
    split at eq
    · rename_i good
      rw [ite_eq_left good]
      unfold observe at eq
      split at eq <;> cases eq
      rfl
    · contradiction
  · simp [inputEngine,outputEngine,leaf,p.types,p.actions]

structure Port where
  atSite : ThorTyped.Site
  key : ThorTyped.Key
  sig : Sig

-- The ABI must implement its signature but need not return, terminate,
-- avoid effects, or give the same answer twice in a row.
structure ABI where
  call : Port → Pack → World → Out World
  correct : ∀ p xs w, xs.map Value.ty = p.sig.args → Has p.sig.results (call p xs w)

def abiEngine (a : ABI) : Engine World Port := ⟨Port.sig,a.call⟩
theorem abiLink (a : ABI) : Link (abiEngine a) (abiEngine a) id :=
  ⟨fun _ => rfl,a.correct,fun _ _ _ => rfl⟩

abbrev Inputs := Sum Op (Sum ThorTyped.Source.Expr Port)
abbrev Outputs := Sum Op (Sum ThorTyped.Odin.Term Port)

structure Context where
  cfg : Config
  api : Interface
  input : Input
  lib : ThorValues.MathPow
  abi : ABI
  exit : Signal World

def front (c : Context) :=
  extend (ThorExpressionOps.engine World false c.cfg.word c.lib)
    (extend (inputEngine c.cfg c.api c.input) (abiEngine c.abi))
def back (c : Context) :=
  extend (ThorExpressionOps.engine World true c.cfg.word c.lib)
    (extend (outputEngine c.cfg c.api c.input) (abiEngine c.abi))
def translate (emit : Emitter) : Inputs → Outputs := Sum.map id (Sum.map emit id)

theorem link {emit} (c : Context) (p : Bridge c.cfg emit) :
    Link (front c) (back c) (translate emit) :=
  combine (ThorExpressionOps.linked ..) (combine (leafLink _ _ p) (abiLink _))

end ThorExpressionLink
