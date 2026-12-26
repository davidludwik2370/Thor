import ThorPlaceComposition

/- Core 8.5. A lexical exit is distinct from an abort and from a finite
   observation of a computation which has not exited. Preserve the original
   site even through a stack of cleanups. -/
namespace ThorRegionExit
open ThorCompositionPilot (World)
open ThorTyped (Site Fault Config)
open ThorExpressions (Value Pack Out Signal)
open ThorAssignments (Saved sourceStores targetStores)
open ThorPlaceMemory (current load)

inductive Jump where
  | stop | again | fall
  deriving DecidableEq, Repr

inductive Exit where
  | normal
  | jump (kind : Jump) (label : Nat) (site : Site)
  | send (site : Site) (values : Pack)
  | promote (site : Site)
  | abort (code : Nat)
  | diverged
  | pending (loop : Site)
  deriving DecidableEq, Repr

structure Result where
  exit : Exit
  world : World

abbrev Run := World → Result
def pass : Run := fun w => ⟨.normal,w⟩
def jump (k : Jump) (n : Nat) (p : Site) : Run := fun w => ⟨.jump k n p,w⟩
def fail (p : Site) (f : Fault) : Run :=
  fun w => ⟨.abort 1,{w with exit := some (.stopped p f)}⟩

def thenRun (r : Result) (f : Run) :=
  match r.exit with
  | .normal => f r.world
  | _ => r

def clean : Exit → Bool
  | .normal | .jump .. | .send .. | .promote .. => true
  | .abort .. | .diverged | .pending .. => false

-- A lexical fallthrough has a statically resolved exit site. A transfer
-- carries its own location through each intervening cleanup.
def trigger (endSite : Site) : Exit → Site
  | .jump _ _ p | .send p _ | .promote p => p
  | _ => endSite

-- The source uses a lexical wrapper around the suffix after a defer.
def protect (r : Result) (f : Run) : Result :=
  if clean r.exit then
    let u := f r.world
    match u.exit with
    | .normal => ⟨r.exit,u.world⟩
    | _ => u
  else r

-- Target code pushes on entry and pops only when the region is left.
def drain : List Run → Result → Result
  | [],r => r
  | f::fs,r =>
    if clean r.exit then
      match f r.world with
      | ⟨.normal,w⟩ => drain fs ⟨r.exit,w⟩
      | u => drain fs u
    else r

-- Target dispatches on the pending transfer before any boundary consumes
-- it. Substituting the registration site here would change #branch_location.
def invokeAt (endSite : Site) (action : Site → Run) (fs : List Run) (r : Result) :=
  match r.exit with
  | .normal => drain (action endSite::fs) r
  | .jump _ _ p | .send p _ | .promote p => drain (action p::fs) r
  | _ => r

theorem noCleanup (fs) {r : Result} (h : clean r.exit = false) :
    drain fs r = r := by cases fs <;> simp [drain,h]

theorem unwind (fs f r) : drain (f::fs) r = drain fs (protect r f) := by
  rw [drain,protect]
  cases h : clean r.exit with
  | false => exact (noCleanup fs h).symm
  | true =>
    cases f r.world with
    | mk k w => cases k <;> rfl

theorem located (p f fs r) :
    invokeAt p f fs r = drain fs (protect r (f (trigger p r.exit))) := by
  cases r with
  | mk e w =>
    cases e <;> simp only [invokeAt,trigger,unwind]
    all_goals exact (noCleanup fs rfl).symm

theorem stacked (xs ys r) : drain (xs ++ ys) r = drain ys (drain xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons f xs ih => rw [List.cons_append,unwind,ih,unwind xs]

theorem lifo {first last : Run} {w u v : World} {e : Exit} (fs)
    (h : clean e = true) (inner : last w = pass u) (outer : first u = pass v) :
    drain (last::first::fs) ⟨e,w⟩ = drain fs ⟨e,v⟩ := by
  simp [drain,h,inner,outer,pass]

theorem interrupts {f : Run} {r t : Result} (fs)
    (leaves : clean r.exit = true) (stops : f r.world = t) (fatal : clean t.exit = false) :
    drain (f::fs) r = t := by
  rw [unwind,protect,ite_eq_left leaves]
  simp only [stops]
  cases t with
  | mk e w =>
    cases e <;> simp only [clean] at fatal <;> try contradiction
    all_goals exact noCleanup fs rfl

-- Unnamed native outputs need no location. A promoted result tuple
-- has real backing slots for every position, including scalar siblings.
structure Returns where
  slots : List Saved
  defaults : Pack
  owned : Bool

def readSlots (w : World) : List Saved → Pack → Option Pack
  | [],[] => some []
  | s::ss,x::xs => do
    let y ← match s.target with
      | none => if x.ty == s.slot.2 then some x else none
      | some a => if current w a then some (⟨s.slot.2,load w a⟩ : Value) else none
    return y :: (← readSlots w ss xs)
  | _,_ => none

def snapshot (rs : Returns) (p : Site) : Run := fun w =>
  match readSlots w rs.slots rs.defaults with
  | none => fail p .malformed w
  | some xs => ⟨.send p xs,w⟩

def capture (rs : Returns) (p : Site) : Run := fun w =>
  if rs.owned then
    if rs.slots.all (fun s => s.target.isSome) then ⟨.promote p,w⟩ else fail p .malformed w
  else snapshot rs p w

def finish (rs : Returns) (r : Result) :=
  match r.exit with
  | .promote p => snapshot rs p r.world
  | _ => r

def returned (b : Bool) (c : Config) (rs : Returns) (p : Site) (xs : Pack) : Run :=
  fun w =>
    match ThorExpressionSlots.checked b c.word (rs.slots.map Saved.slot) xs with
    | none => fail p .malformed w
    | some ys =>
      match (if b then targetStores else sourceStores) p c.word rs.slots xs w with
      | .ok u _ =>
        if rs.owned then
          if rs.slots.all (fun s => s.target.isSome) then ⟨.promote p,u⟩
          else fail p .malformed u
        else ⟨.send p ys,u⟩
      | .leave code u => ⟨.abort code,u⟩
      | .diverge u => ⟨.diverged,u⟩

theorem returnsSame (c rs p xs) :
    returned true c rs p xs = returned false c rs p xs := by
  funext w
  simp only [returned,ThorExpressionSlots.sameCheck,Bool.false_eq_true,ite_false,ite_true]
  have h : targetStores = sourceStores :=
    funext fun p => funext fun word => funext fun ds => funext fun vs =>
      funext fun w => ThorAssignments.storesSame p word ds vs w
  rw [h]

theorem nativeSnapshot {rs : Returns} {p w xs u} {f : Run}
    (h : rs.owned = false) (read : readSlots w rs.slots rs.defaults = some xs)
    (done : f w = pass u) :
    finish rs (protect (capture rs p w) f) = ⟨.send p xs,u⟩ := by
  simp [finish,protect,capture,h,snapshot,read,clean,done,pass]

theorem lateSnapshot {rs : Returns} {p w xs u} {f : Run}
    (h : rs.owned = true) (backed : rs.slots.all (fun s => s.target.isSome) = true)
    (read : readSlots u rs.slots rs.defaults = some xs)
    (done : f w = pass u) :
    finish rs (protect (capture rs p w) f) = ⟨.send p xs,u⟩ := by
  simp [finish,protect,capture,h,backed,snapshot,read,clean,done,pass]

-- Status propagation writes only the trailing result. Earlier named
-- slots may have changed during argument evaluation.
def status (b : Bool) (c : Config) (rs : Returns) (p : Site) (x : Value) : Run :=
  fun w =>
    match rs.slots.getLast?, readSlots w rs.slots rs.defaults with
    | some d,some old =>
      match ThorExpressionSlots.convert b c.word d.slot.2 x with
      | none => fail p .malformed w
      | some v =>
        match ThorAssignments.store b d v w with
        | .ok u _ =>
          if rs.owned then
            if rs.slots.all (fun s => s.target.isSome) then ⟨.promote p,u⟩
            else fail p .malformed u
          else ⟨.send p (old.dropLast ++ [v]),u⟩
        | .leave k u => ⟨.abort k,u⟩
        | .diverge u => ⟨.diverged,u⟩
    | _,_ => fail p .malformed w

theorem statusSame (c rs p x) : status true c rs p x = status false c rs p x := by
  funext w
  simp only [status,ThorExpressionSlots.agreement,ThorAssignments.storeSame]

-- 8.3 reserves 0–3 for leaf exits. Code 4 suspends a procedure
-- observation without a status payload (8.6). An escaping status
-- transports one scalar (including a nonzero enum error) to a resolved
-- handler. Never interpret an ordinary fault as an early return.
inductive Route where
  | propagate (p : Site) (t : ThorFrontInfer.Ty)
  | branch (k : Jump) (n : Nat) (p : Site)
  | panic (p : Site)

structure Env where
  cfg : Config
  results : Returns
  handler : Nat → Route
  lib : ThorValues.MathPow

def signal : Signal World := fun k v w =>
  match v.cells with
  | [n] => (k+5,{w with exit := some (.returned (.num n))})
  | _ => (0,w)

def escape (b : Bool) (env : Env) (code : Nat) (w : World) : Result :=
  match code,w.exit with
  | k+5,some (.returned (.num n)) =>
    let u := {w with exit := none}
    match env.handler k with
    | .propagate p t => status b env.cfg env.results p ⟨t,[n]⟩ u
    | .branch kind label p => jump kind label p u
    | .panic p => fail p .panic u
  | _,_ => ⟨.abort code,w⟩

def bindOut (b : Bool) (env : Env) (r : Out World) (next : Pack → Run) : Result :=
  match r with
  | .ok u xs => next xs u
  | .leave code u => escape b env code u
  | .diverge u => ⟨.diverged,u⟩

theorem escapeSame (env code w) : escape true env code w = escape false env code w := by
  simp only [escape,statusSame]

theorem bindSame (env r k) : bindOut true env r k = bindOut false env r k := by
  cases r <;> simp [bindOut,escapeSame]

theorem propagated {env : Env} {k p t} (h : env.handler k = .propagate p t)
    (b n w next) :
    let (code,u) := signal k ⟨t,[n]⟩ w
    bindOut b env (.leave code u) next =
      status b env.cfg env.results p ⟨t,[n]⟩ {w with exit := none} := by
  simp [signal,bindOut,escape,h]

end ThorRegionExit
