import ThorRegionSwitch

/- Finite observations of potentially unbounded loops. A boundary is
   reported at the next guard, never as fallthrough or a trap. -/
namespace ThorRegionLoops
open ThorRegionExit
open ThorTyped (Site)
open ThorCompositionPilot (World)
open ThorExpressions (Out Pack bit)
open ThorRegionSwitch (Eval)
variable {E F : Type}

def stopped (id : Nat) (r : Result) : Result :=
  match r.exit with
  | .jump .stop k _ => if k == id then pass r.world else r
  | _ => r

def follow (id : Nat) (r : Result) (next : Run) : Result :=
  match r.exit with
  | .jump .fall k _ => if k == id then next r.world else r
  | _ => stopped id r

-- Fallthrough enters the next physical arm. In particular it never
-- evaluates another predicate and it can enter a default in the middle.
def casesFrom (p : Site) (id : Nat) (arm : Nat → Run) : Nat → Nat → Run
  | 0,_ => fail p .malformed
  | n+1,i => fun w => follow id (arm i w) (casesFrom p id arm n (i+1))

def jumpTable (p : Site) (id : Nat) (arm : Nat → Run) : Nat → Nat → Run
  | 0,_ => fail p .malformed
  | n+1,i => fun w =>
    let r := arm i w
    match r.exit with
    | .jump .stop k _ => if k == id then pass r.world else r
    | .jump .fall k _ => if k == id then jumpTable p id arm n (i+1) r.world else r
    | _ => r

theorem fallthrough (p id arm n i) : jumpTable p id arm n i = casesFrom p id arm n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    funext w
    simp only [jumpTable,casesFrom,follow,stopped,ih]
    cases (arm i w).exit with
    | jump k => cases k <;> rfl
    | _ => rfl

def condition (b : Bool) (env : Env) (p : Site) (out : Out World)
    (yes no : Run) : Result :=
  bindOut b env out fun xs u =>
    if xs == [bit true] then yes u
    else if xs == [bit false] then no u
    else fail p .malformed u

theorem conditionSame (env p out yes no) :
    condition true env p out yes no = condition false env p out yes no := bindSame ..

-- The runtime index guard is independent of assertion and bounds flags.
-- Reference/value binding and advancement can also be supplied by the
-- resolved header, body and post statement.
structure Counter where
  site : Site
  ty : ThorFrontInfer.Ty
  install : ThorExpressions.Value → Run

def visit (b : Bool) (env : Env) (counter : Option Counter) (i : Nat) : Run :=
  match counter with
  | none => pass
  | some d =>
    match ThorScalarOps.width env.cfg.word d.ty with
    | none => fail d.site .malformed
    | some m =>
      match ThorScalarOps.contextual b m.machine i with
      | none => fail d.site .panic
      | some j => d.install ⟨d.ty,[j]⟩

theorem indexSame (env counter i) :
    visit true env counter i = visit false env counter i := by
  simp only [visit,ThorScalarOps.conversion]

theorem checkedVisit {env : Env} {d : Counter} {m}
    (kind : ThorScalarOps.width env.cfg.word d.ty = some m) (i : Nat) :
    visit true env (some d) i =
      if ThorScalarOps.inside m.machine i then d.install ⟨d.ty,[i]⟩
      else fail d.site .panic := by
  rw [indexSame]
  by_cases h : ThorScalarOps.inside m.machine i <;> simp [visit,kind,ThorScalarOps.contextual,h]

structure Loop where
  site : Site
  label : Nat
  counter : Option Counter := none

def resume (id : Nat) (r : Result) (post : Run) : Result :=
  match r.exit with
  | .normal => post r.world
  | .jump .again k _ => if k == id then post r.world else r
  | _ => stopped id r

-- Source loop, counting visits from zero. A post expression cannot
-- consume or redirect a return or a transfer to an enclosing label.
def loop (env : Env) (l : Loop) (guard : Nat → Run → Run → Run)
    (body post : Run) : Nat → Nat → Run
  | 0,_ => fun w => ⟨.pending l.site,w⟩
  | n+1,i => guard i (fun w =>
      let r := thenRun (visit false env l.counter i w) body
      resume l.label r (fun u => thenRun (post u) (loop env l guard body post n (i+1)))) pass

def guardAt (env : Env) (p : Site) (ev : Eval E) (test : Nat → E) (i : Nat)
    (yes no : Run) : Run := fun w => condition false env p (ev (test i) w) yes no

-- Target loop uses separate test, dispatch and continuation points.
def backEdge (id : Nat) (post next : Run) (r : Result) : Result :=
  let go := fun w => thenRun (post w) next
  match r.exit with
  | .jump .stop k _ => if k == id then pass r.world else r
  | .jump .again k _ => if k == id then go r.world else r
  | .normal => go r.world
  | _ => r

theorem route (id post next r) :
    backEdge id post next r = resume id r (fun u => thenRun (post u) next) := by
  unfold backEdge resume stopped
  cases r.exit with
  | jump k => cases k <;> rfl
  | _ => rfl

def cycle (env : Env) (l : Loop) (run : Eval F) (test : Nat → F)
    (body post : Run) : Nat → Nat → Run
  | 0,_ => fun w => ⟨.pending l.site,w⟩
  | n+1,i => fun w =>
    condition true env l.site (run (test i) w)
      (fun u => backEdge l.label post (cycle env l run test body post n (i+1))
        (thenRun (visit true env l.counter i u) body)) pass

theorem iteration {ev : Eval E} {run : Eval F} {g : E → F}
    (same : ∀ e, run (g e) = ev e) (env l test body post n i) :
    cycle env l run (fun j => g (test j)) body post n i =
      loop env l (guardAt env l.site ev test) body post n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    funext w
    simp only [cycle,loop,guardAt,conditionSame,indexSame,route,ih,same]

theorem matchingContinue (id p w post next) :
    backEdge id post next (jump .again id p w) = thenRun (post w) next := by
  simp [backEdge,jump]

theorem matchingBreak (id p w post next) :
    backEdge id post next (jump .stop id p w) = pass w := by
  simp [backEdge,jump]

theorem outerJump (kind id label p w post next) (ne : id ≠ label) :
    backEdge id post next (jump kind label p w) = jump kind label p w := by
  cases kind <;> simp [backEdge,jump,Ne.symm ne]

theorem noVisit {env l ev test i w u} (body post n)
    (done : ev (test i) w = .ok u [bit false]) :
    loop env l (guardAt env l.site (ev : Eval E) test) body post (n+1) i w = pass u := by
  simp [loop,guardAt,done,condition,bindOut,bit]

end ThorRegionLoops
