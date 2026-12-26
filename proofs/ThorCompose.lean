import ThorNested
import ThorDispatch

/- Composition after resolution. An action includes the resulting world even
   on a failed operand. Use a typed continuation to name a saved result so
   that using it twice never entails evaluating its producer twice. -/
namespace ThorCompose
open ThorSemantics
abbrev Values := List Int
open ThorSets (Keys Algebra tableOf members dedup algebra lookupBoth set_operation)

-- The arity is the statically resolved result count, including discarded
-- positions. Do not take a prefix of a longer result.
def expand : Nat → Values → Action Values
  | 0, [] => done []
  | n+1, x::xs => ThorSemantics.bind (expand n xs) (fun ys => done (x::ys))
  | _, _ => stop .rejected

def unpack (n : Nat) (xs : Values) : Action Values :=
  if xs.length = n then done xs else stop .rejected

theorem expanded (n : Nat) (xs : Values) : expand n xs = unpack n xs := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [expand,unpack]
  | succ n ih =>
    cases xs with
    | nil => simp [expand,unpack]
    | cons x xs =>
      rw [expand,ih]
      by_cases h : xs.length = n <;> simp [unpack,h] <;> rfl

-- An optional error uses nil for success, independently of the payload.
inductive Status where
  | ok (flag : Bool)
  | err (code : Option Int)

def success : Status → Prop
  | .ok b => b = true
  | .err e => e = none

instance (s : Status) : Decidable (success s) := by cases s <;> unfold success <;> infer_instance

def failed : Status → Bool
  | .ok b => !b
  | .err e => e.isSome

def select (result : Values × Status) (miss : Status → Action Values) :=
  if success result.2 then done result.1 else miss result.2

def dispatch (result : Values × Status) (miss : Status → Action Values) :=
  if failed result.2 then miss result.2 else done result.1

theorem select_once (v : Values × Status) (f : Status → Action Values) :
    dispatch v f = select v f := by
  rcases v with ⟨vs,b|e⟩
  · cases b <;> rfl
  · cases e <;> rfl

-- A range iterator's continuation is a separate command. This includes
-- the case where it transfers control again. The step counter is fuel
-- for guards, not a bound on the size of the index type.
def resumeAt (label : Nat) (body next : Cmd) : Cmd := fun s =>
  match body s with
  | (.ok (),t) => next t
  | (.error (.brk k),t) => if k = label then (.ok (),t) else (.error (.brk k),t)
  | (.error (.cont k),t) => if k = label then next t else (.error (.cont k),t)
  | out => out

def loweredLoop (label : Nat) (test : Action Bool) (work post : Cmd) : Nat → Cmd
  | 0 => stop .limit
  | fuel+1 => ThorSemantics.bind test fun b =>
    if b then resumeAt label work (seq post (loweredLoop label test work post fuel)) else done ()

theorem loop_steps (label fuel : Nat) (g : Action Bool) (work post : Cmd) :
    loweredLoop label g work post fuel = loop label g work post fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih => rw [loweredLoop,ih,loop]; rfl

-- A sequence index has a nonnegative domain. The resolved capacity is
-- the number of nonnegative values (one fewer bit for a signed type).
def visit (bits : Nat) (body : Nat → Cmd) (i : Nat) : Cmd :=
  if i < 2^bits then body i else stop .trap

def indexed (label count : Nat) (body : Nat → Cmd) : Nat → Cmd
  | 0 => done ()
  | n+1 => resumeAt label (body (count - (n+1))) (indexed label count body n)

theorem indices (label count bits : Nat) (body : Nat → Cmd) :
    indexed label count (fun i => ThorExpr.narrow bits i body) count =
    indexed label count (visit bits body) count := by
  rw [show (fun i => ThorExpr.narrow bits i body) = visit bits body from
      funext (fun i => ThorExpr.visited bits i body)]

-- Operand plans are recursive, including inside a guard, subscript, arm,
-- default, comprehension or deferred command. An inherited action must
-- denote the same resolved operation on both sides.
inductive Plan : Type → Type 1 where
  | shared {α} (action : Action α) : Plan α
  | letIn {α β} (value : Plan α) (next : α → Plan β) : Plan β
  | branch {α} (test : Plan Bool) (yes no : Plan α) : Plan α
  | scalar (e : ThorNested.Env) (x : ThorNested.Expr) : Plan Values
  | ordered {α} (items : Nat → Plan α) (order : List Nat) : Plan (List α)
  | apply (op : ThorExpr.Op) (w : Nat) (args : Plan (List Values)) : Plan Values
  | power (m : ThorCore.Machine) (x n : Plan Int) : Plan Int
  | fields (op : ThorCore.Bin) (layout : ThorFields.Layout) (x y : Plan Values) : Plan Values
  | range (closed neg : Bool) (x lo hi : Plan Int) : Plan Bool
  | slice (base : Plan View) (lo hi : Plan Int) : Plan View
  | index (base : Plan View) (i : Plan Int) : Plan Int
  | chooseArm (tag : Plan Int) (bound : Nat → Plan Int)
      (cases : List ThorTranslation.Case) (fallback : Nat) : Plan ThorTranslation.Result
  | attempt (call : Plan (Values × Status)) (miss : Status → Plan Values) : Plan Values
  | tail (expr : Plan Values) : Plan Unit
  | deferDo (body cleanup : Plan Unit) : Plan Unit
  | named (mode : Delivery) (slot : Nat) (ty : Ty) (body : Plan Unit) : Plan Scalar
  | repeatWhile (label fuel : Nat) (test : Plan Bool) (body post : Plan Unit) : Plan Unit
  | each (label bits : Nat) (count : Plan Nat) (body : Nat → Plan Unit) : Plan Unit
  | collect (items : Plan Values) (keep : Int → Plan Bool) (elem : Int → Plan Int) : Plan Values
  | unpacked (arity : Nat) (items : Plan Values) : Plan Values
  | literal (items : Plan Values) : Plan Keys
  | combine (op : Algebra) (a b : Plan Keys) : Plan Keys

def Plan.run (dst : Bool) : {α : Type} → Plan α → Action α
  | _, .shared a => a
  | _, .letIn a k => ThorSemantics.bind (a.run dst) (fun x => (k x).run dst)
  | _, .branch g a b => if dst then ThorSemantics.bind (g.run dst)
        (fun flag => if flag then a.run dst else b.run dst)
      else choose (g.run dst) (a.run dst) (b.run dst)
  | _, .scalar e x => if dst then ThorNested.target e x else ThorNested.source e x
  | _, .ordered f ids => let eval := fun i => (f i).run dst
      if dst then ThorExpr.push eval [] ids else ThorExpr.values eval ids
  | _, .apply op w args => ThorSemantics.bind (args.run dst) (fun args => ThorExpr.applyOp dst w op args)
  | _, .power m x n => ThorSemantics.bind (x.run dst) fun a =>
      ThorSemantics.bind (n.run dst) (fun b => ThorNumeric.power m dst a b)
  | _, .fields op layout x y => ThorSemantics.bind (x.run dst) fun a =>
      ThorSemantics.bind (y.run dst) (fun b => (if dst then ThorFields.construct else ThorFields.pointwise) op layout a b)
  | _, .range c n x lo hi => ThorSemantics.bind (x.run dst) fun v =>
      ThorSemantics.bind (lo.run dst) fun a => ThorSemantics.bind (hi.run dst) fun b =>
      done (if dst then ThorTranslation.predicate (ThorTranslation.upperOp c) n v a b
            else ThorTranslation.inside c n v a b)
  | _, .slice base lo hi => ThorSemantics.bind (base.run dst) fun v =>
      ThorSemantics.bind (lo.run dst) fun a => ThorSemantics.bind (hi.run dst) fun b =>
      if dst then ThorTranslation.nativeSlice v (ThorTranslation.widen v.size a) (ThorTranslation.widen v.size b)
      else project v a b
  | _, .index base i => ThorSemantics.bind (base.run dst) fun v =>
      ThorSemantics.bind (i.run dst) fun j =>
      if dst then ThorCore.nativeRead v (ThorTranslation.widen v.size j) else readAt v j
  | _, .chooseArm tag bound cs k =>
      let inputs : ThorTranslation.Inputs := ⟨fun i => (bound i).run dst, fun _ => stop .rejected⟩
      ThorSemantics.bind (tag.run dst) fun x =>
        if dst then ThorTranslation.branches inputs x k cs else ThorTranslation.first inputs x k cs
  | _, .attempt p miss => ThorSemantics.bind (p.run dst)
      (fun v => (if dst then dispatch else select) v (fun s => (miss s).run dst))
  | _, .tail x => if dst then fun s => match x.run dst s with
      | (.ok vs,t) => (.error (.returned (vs.map Scalar.num)),t)
      | (.error e,t) => (.error e,t)
    else ThorSemantics.bind (x.run dst) (fun vs => stop (.returned (vs.map Scalar.num)))
  | _, .deferDo b c => if dst then ThorStorage.deferred (b.run dst) (c.run dst)
      else scope (b.run dst) (c.run dst)
  | _, .named mode slot ty b => deliver mode slot ty (b.run dst)
  | _, .repeatWhile label fuel g b p =>
      (if dst then loweredLoop else loop) label (g.run dst) (b.run dst) (p.run dst) fuel
  | _, .each label bits n b => ThorSemantics.bind (n.run dst) fun len =>
      indexed label len (if dst then (fun i => ThorExpr.narrow bits i (fun j => (b j).run dst))
                         else visit bits (fun j => (b j).run dst)) len
  | _, .collect xs guard elem => ThorSemantics.bind (xs.run dst) fun vs =>
      let f := ThorControl.select (fun x => (guard x).run dst) (fun x => (elem x).run dst)
      if dst then ThorControl.builder f [] vs else ThorControl.comprehension f vs
  | _, .unpacked n xs => ThorSemantics.bind (xs.run dst) (fun vs => if dst then expand n vs else unpack n vs)
  | _, .literal xs => ThorSemantics.bind (xs.run dst) (fun vs => done (if dst then tableOf vs else members vs))
  | _, .combine op a b => ThorSemantics.bind (a.run dst) fun x =>
      ThorSemantics.bind (b.run dst) fun y => done ((if dst then lookupBoth else algebra) op x y)

theorem compose (p : Plan α) : p.run true = p.run false := by
  induction p <;> simp_all only [Plan.run,ite_true,Bool.false_eq_true,ite_false,choose,
    ThorNested.compose,ThorExpr.ordered,ThorExpr.sameOp,ThorNumeric.integer_power,ThorFields.fields,
    ThorTranslation.endpoints,ThorTranslation.slicing,ThorCore.normalized,ThorTranslation.first_match,
    select_once,ThorStorage.lexical,loop_steps,indices,ThorControl.finished,expanded,dedup,set_operation]

  case tail x _ =>
    funext s
    simp only [ThorSemantics.bind]
    rcases x.run false s with ⟨r,t⟩
    cases r <;> rfl

end ThorCompose

namespace ThorCompose
open ThorSemantics

-- A missed arm still evaluates the location. Neither a skipped store nor
-- an error during dispatch evaluates a payload.
def switchStore (location : Plan Nat) (which : Plan ThorTranslation.Result)
    (arm : Nat → Option (Plan Values)) (store : Nat → Values → Plan Unit) : Plan Unit :=
  .letIn location fun j => .letIn which fun r =>
    match r with
    | .arm n => match arm n with
      | some expr => .letIn expr (store j)
      | none => .shared (done ())
    | _ => .shared (stop .rejected)

-- A discarded default is not a placeholder action. It has no evaluation
-- site. Successful calls still evaluate all result-producing expressions.
def defaults (keep : List Bool) (arg : Nat → Plan Int) : Plan Values :=
  .ordered arg ((List.range keep.length).filter (fun j => keep[j]?.getD false))

def fallback (call : Plan (Values × Status)) (keep : List Bool)
    (arg : Nat → Plan Int) : Plan Values :=
  .letIn call fun (vs,s) =>
    if vs.length != keep.length then .shared (stop .rejected) else
    .attempt (.shared (done (((vs.zip keep).filterMap (fun (x,b) => if b then some x else none)), s)))
      (fun _ => defaults keep arg)

-- The resolved failure continuation supplies the exact returned tuple,
-- including default-initialized named values, or the location diagnostic.
def propagate (call : Plan (Values × Status)) (returns : Status → List Scalar) : Plan Values :=
  .attempt call (fun s => .shared (stop (.returned (returns s))))

def orPanic (call : Plan (Values × Status)) (report : Status → Plan Unit) : Plan Values :=
  .attempt call (fun s => .letIn (report s) (fun _ => .shared (stop .trap)))

theorem captured_write (v : View) (i val : Int) (j : Nat) (s : World)
    (ok : locate v i true s = (.ok j,s)) :
    let t := (writeAt v i val s).2
    (Plan.index (.shared (done v)) (.shared (ThorSemantics.bind (writeAt v i val)
      (fun _ => done i)))).run true s = (.ok val,t) := by
  rw [compose]
  have wrote : writeAt v i val s = (.ok (), (writeAt v i val s).2) := by
    simp [writeAt,ThorSemantics.bind,ok]
  simp only [Plan.run,Bool.false_eq_true,ite_false,ThorSemantics.bind,done]
  generalize h : writeAt v i val s = r at *
  rcases r with ⟨u,t⟩
  cases wrote
  simpa only [h] using write_read v s i val j ok

-- This connects erasure to checked restrictions. Completeness of the
-- recovered write/transfer graph is a separate source-reader obligation.
theorem admitted (g : ThorAccess.Graph) (marked : List String) (p : Plan α)
    (ok : ThorAccess.check g marked) :
    (∀ x ∈ g.writes, ¬ ThorAccess.Restricted g x) ∧ p.run true = p.run false :=
  ⟨fun _ h => ThorAccess.write_allowed ok h, compose p⟩

-- Nonnegative typed range bounds with a known representation. The two
-- endpoint conversions are checked independently of whether the body runs.
structure Range where
  off : Nat
  label : String
  var : String
  ty : String
  bits : Nat
  lo : Nat
  hi : Nat
  diagnostic : String

def Range.helperName (r : Range) := "__loop_bound_" ++ toString r.off
def Range.helper (r : Range) : ThorAccounting.Part :=
  ⟨.generated,"typed-bound",[r.helperName,"::","proc","\"contextless\"","(","$","T",":","typeid",
   ",","value",":","T",")","->","T","{","return","value",";","}",";"]⟩

def Range.tokens (dst : Bool) (r : Range) : List String :=
  let head := (if r.label == "" then [] else [r.label,":"]) ++ ["for",r.var]
  let test := ["(","__meta",".","type_is_integer","(",r.ty,")","||","__meta",".",
               "type_is_float","(",r.ty,")",")"]
  let bound := fun n : Nat => [r.helperName,"(",r.ty,",",toString n,")"]
  if dst then ["{","#","assert","("] ++ test ++ [",",r.diagnostic,")",";","when"] ++ test ++
    ["{"] ++ head ++ ["in"] ++ bound r.lo ++ ["..<"] ++ bound r.hi ++ ["{"]
  else head ++ [":",r.ty,"in",toString r.lo,"..<",toString r.hi,"{"]

def counted (label last : Nat) (body : Nat → Cmd) : Nat → Nat → Cmd
  | _, 0 => stop .limit
  | i, fuel+1 => if i < last then
      resumeAt label (body i) (counted label last body (i+1) fuel)
    else done ()

def Range.run (dst : Bool) (r : Range) (slot label fuel : Nat) (body : Cmd) : Cmd :=
  if r.lo < 2^r.bits ∧ r.hi < 2^r.bits then
    let cast := fun n => if dst then n % 2^r.bits else n
    let lo := cast r.lo
    let hi := cast r.hi
    counted label hi (fun i => ThorCore.block [slot] (ThorSemantics.seq
      (assign slot .integer (.num i)) body)) lo fuel
  else stop .rejected

theorem range_preserved (r : Range) (slot label fuel : Nat) (body : Cmd) :
    r.run true slot label fuel body = r.run false slot label fuel body := by
  unfold Range.run
  split
  · rename_i h
    simp [Nat.mod_eq_of_lt h.left,Nat.mod_eq_of_lt h.right]
  · rfl

end ThorCompose
