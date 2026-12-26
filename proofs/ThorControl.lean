import ThorSets
namespace ThorControl
open ThorSemantics

-- A builder saves each retained value before visiting the next element.
-- Failed filters and producers propagate their own state and never retry.
abbrev Visit := Int → Action (Option Int)
def select (keep : Int → Action Bool) (produce : Int → Action Int) : Visit :=
  fun x => choose (keep x) (ThorSemantics.bind (produce x) (fun v => done (some v))) (done none)

def comprehension (f : Visit) : List Int → Action (List Int)
  | [] => done []
  | v::vs => ThorSemantics.bind (f v) fun x =>
    ThorSemantics.bind (comprehension f vs) fun tail => done (x.toList ++ tail)

def builder (f : Visit) (rev : List Int) : List Int → Action (List Int)
  | [] => done rev.reverse
  | v::vs => ThorSemantics.bind (f v) fun x =>
    builder f (match x with | none => rev | some y => y::rev) vs

theorem build (f : Visit) (rev vs : List Int) :
    builder f rev vs = ThorSemantics.bind (comprehension f vs) (fun xs => done (rev.reverse ++ xs)) := by
  induction vs generalizing rev with
  | nil => funext s; simp [builder,comprehension,ThorSemantics.bind,done]
  | cons v vs ih =>
    funext s
    simp only [builder,comprehension,ih,ThorSemantics.bind,done]
    cases f v s with
    | mk r t =>
      cases r with
      | error => rfl
      | ok a =>
        cases h : comprehension f vs t with
        | mk result _ => cases result <;> cases a <;> simp [h]

theorem finished (f : Visit) (vs : List Int) : builder f [] vs = comprehension f vs := by
  rw [build]
  funext s
  simp only [ThorSemantics.bind,done]
  cases comprehension f vs s with | mk r t => cases r <;> rfl

-- Loop replacement works for every observation budget, with arbitrary labels.
-- The body may register defers and propagate a break to an outer loop.
theorem loop_context (label fuel : Nat) (g : Action Bool) (a b post : Cmd)
    (h : Same a b) : loop label g a post fuel = loop label g b post fuel := by
  rw [funext h]

abbrev Arm := Nat × Option Nat
structure Env where
  inputs : ThorTranslation.Inputs
  attempt : Nat → Action (Option (List Int))
  use : List Int → Cmd
  input : Nat → Action (List Int)
  keep : Nat → Int → Action Bool
  produce : Nat → Int → Action Int
  location : Nat → Action Nat
  store : Nat → List Int → Cmd
  command : Nat → Cmd
  -- The enclosing signature supplies the failure result tuple. It may
  -- include values previously assigned to named results.
  failure : Nat → Action (List Scalar) := fun _ => stop .rejected

-- A break arm has no store at all. A real break/continue from an
-- operand is propagated by bind and is never encoded as an empty arm.
def arm (e : Env) (use : List Int → Cmd) (arms : List Arm) (k : ThorTranslation.Result) : Cmd :=
  match k with
  | .arm n => match arms.lookup n with
    | some (some x) => ThorSemantics.bind (e.input x) use
    | some none => done ()
    | none => stop .rejected
  | _ => stop .rejected

def deliver (e : Env) (dst : Option Nat) (dispatch : Action ThorTranslation.Result) (arms : List Arm) :=
  match dst with
  | none => ThorSemantics.bind dispatch (arm e e.use arms)
  | some x => ThorSemantics.bind (e.location x) fun j =>
    ThorSemantics.bind dispatch (arm e (e.store j) arms)

theorem skip (e : Env) (x j n : Nat) (arms : List Arm) (s t : World)
    (loc : e.location x s = (.ok j,t)) (selected : arms.lookup n = some none) :
    deliver e (some x) (done (.arm n)) arms s = (.ok (),t) := by
  simp [deliver,arm,ThorSemantics.bind,done,loc,selected]

def fallback (e : Env) : Option (List Nat) → Action (List Int)
  | none => stop .trap
  | some ids => ThorExpr.values e.inputs.integer ids

def optional (e : Env) (x : Nat) (defaults : Option (List Nat)) : Cmd :=
  ThorSemantics.bind (e.attempt x) fun result =>
    match result with
    | some vs => e.use vs
    | none => ThorSemantics.bind (fallback e defaults) e.use

def checked (e : Env) (x : Nat) (defaults : Option (List Nat)) : Cmd :=
  ThorSemantics.bind (ThorSemantics.bind (e.attempt x) fun result =>
    match result with
    | some vs => done vs
    | none => match defaults with
      | none => stop .trap
      | some ids => ThorExpr.push e.inputs.integer [] ids) e.use

theorem lazy_defaults (e : Env) (x : Nat) (ids : Option (List Nat)) :
    checked e x ids = optional e x ids := by
  unfold checked optional
  rw [funext (associate _ _ _)]
  congr 1
  funext r
  cases r <;> cases ids <;> simp [fallback, ThorExpr.ordered] <;> rfl

-- Register only reached defers. The most recent one runs first.
def registered (e : Env) (body : Cmd) : List Nat → Cmd
  | [] => body
  | x::xs => scope (registered e body xs) (e.command x)

def unwindStack (e : Env) (body : Cmd) (stack : List Nat) :=
  stack.foldl (fun b x => scope b (e.command x)) body

theorem lifo (e : Env) (body : Cmd) (xs : List Nat) :
    unwindStack e body xs.reverse = registered e body xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [registered,unwindStack,List.foldl_append] at ih ⊢; rw [ih]

def propagate (e : Env) (site : Nat) : Cmd :=
  ThorSemantics.bind (e.attempt site) fun r => match r with
    | some vs => e.use vs
    | none => ThorSemantics.bind (e.failure site) fun vs => stop (.returned vs)

def forwarded (e : Env) (site : Nat) : Cmd := fun s =>
  match e.attempt site s with
  | (.error err,t) => (.error err,t)
  | (.ok (some vs),t) => e.use vs t
  | (.ok none,t) => match e.failure site t with
    | (.error err,u) => (.error err,u)
    | (.ok vs,u) => (.error (.returned vs),u)

theorem early (e : Env) (site : Nat) : forwarded e site = propagate e site := by
  funext s
  simp only [forwarded,propagate,ThorSemantics.bind]
  rcases e.attempt site s with ⟨r,t⟩
  cases r with
  | error => rfl
  | ok v =>
    cases v with
    | some => rfl
    | none => simp only [ThorSemantics.bind]; rcases e.failure site t with ⟨r,u⟩; cases r <;> rfl

inductive Source where
  | propagate (site : Nat)
  | attempt (site : Nat) (defaults : Option (List Nat))
  | collect (xs guard elem : Nat)
  | selectArm (dst : Option Nat) (tag : Nat) (cs : List ThorTranslation.Case) (d : Nat) (arms : List Arm)
  | tail (x : Nat)
  | deferred (body : Nat) (registered : List Nat)
inductive Target where
  | forwarded (site : Nat)
  | guard (site : Nat) (lazyArgs : Option (List Nat))
  | append (xs guard elem : Nat)
  | dispatch (dst : Option Nat) (tag : Nat) (cs : List ThorTranslation.Case) (d : Nat) (arms : List Arm)
  | ret (x : Nat)
  | run (stack : List Nat) (body : Nat)
  deriving DecidableEq

def lower : Source → Target
  | .propagate site => .forwarded site
  | .attempt x ids => .guard x ids
  | .collect xs g y => .append xs g y
  | .selectArm dst x cs d arms => .dispatch dst x cs d arms
  | .tail x => .ret x
  | .deferred body ids => .run ids.reverse body

def source (e : Env) : Source → Cmd
  | .propagate site => propagate e site
  | .attempt x ids => optional e x ids
  | .collect xs g y => ThorSemantics.bind (e.input xs) fun vs =>
    ThorSemantics.bind (comprehension (select (e.keep g) (e.produce y)) vs) e.use
  | .selectArm dst x cs d arms =>
    deliver e dst (ThorTranslation.source e.inputs (.selection x cs d)) arms
  | .tail x => ThorSemantics.bind (e.inputs.integer x) fun n => stop (.returned [.num n])
  | .deferred body ids => registered e (e.command body) ids

def target (e : Env) : Target → Cmd
  | .forwarded site => forwarded e site
  | .guard x ids => checked e x ids
  | .append xs g y => ThorSemantics.bind (e.input xs) fun vs =>
    ThorSemantics.bind (builder (select (e.keep g) (e.produce y)) [] vs) e.use
  | .dispatch dst x cs d arms =>
    deliver e dst (ThorTranslation.target e.inputs (.dispatch x cs d)) arms
  | .ret x => ThorSemantics.bind (e.inputs.integer x) fun n => stop (.returned [.num n])
  | .run stack body => unwindStack e (e.command body) stack

def Sound (s : Source) (t : Target) := ∀ e, target e t = source e s
theorem replay (s : Source) (t : Target) (h : lower s = t) : Sound s t := by
  subst t
  intro e
  cases s with
  | selectArm dst x cs d arms =>
    exact congrArg (fun op => deliver e dst op arms) (ThorTranslation.preserves e.inputs (.selection x cs d))
  | tail => rfl
  | _ => simp only [lower,target,source,early,lazy_defaults,finished,lifo]

end ThorControl
