import ThorExtensionData
import ThorDispatch
import ThorStatic
import ThorPhase
import VetFn

namespace ThorExtension
open ThorTyped

-- Inputs to static analysis are complete, resolved judgments. In particular
-- the call graph and the lists of writes/uses are not inferred from Flow.
inductive Gate where
  | checkedFn (b : VetFn.Body)
  | contract (program : ThorStatic.Program)
  | immutable (key : Key) (writes : List Key)
  | unused (key : Key) (uses : List Key)
  | noAlloc (nodes : List ThorChecks.Node) (region : List Nat) (root : Nat)
  | loopIndex (length maxIndex : Nat)
  | oneOf (actual : ThorIdentity.TypeTerm) (allowed : List ThorIdentity.TypeTerm)

def policy (c : Config) : ThorChecks.Policy := ⟨c.assertions,c.checked,c.typeAssertions⟩

def normalize := ThorIdentity.canonical (fun _ => none)

def gate (c : Config) : Gate → Bool
  | .checkedFn b => VetFn.check [] 0 b
  | .contract p => (ThorStatic.failure p).isNone
  | .immutable k ks => !ks.contains k
  | .unused k ks => !ks.contains k
  | .noAlloc ns r i => ThorChecks.noAlloc (policy c) ns r i
  | .loopIndex n top => ThorHelpers.fits n top
  | .oneOf t ts => (ts.map normalize).contains (normalize t)

def Allows (c : Config) : Gate → Prop
  | .checkedFn b => VetFn.check [] 0 b = true
  | .contract p => ThorStatic.Sound p
  | .immutable k ks => k ∉ ks
  | .unused k ks => k ∉ ks
  | .noAlloc ns r root =>
      root ∈ r ∧ ∀ i ∈ r, ∃ n, ns[i]? = some n ∧ ThorChecks.localFree (policy c) r n
  | .loopIndex n top => ∀ i < n, i ≤ top
  | .oneOf t ts => ∃ x ∈ ts, normalize x = normalize t

theorem anyNode (n : Option ThorChecks.Node) (p : ThorChecks.Node → Bool) :
    n.any p = true ↔ ∃ x, n = some x ∧ p x := by cases n <;> simp

theorem decision (c : Config) (g : Gate) : gate c g = true ↔ Allows c g := by
  cases g <;> simp [gate,Allows,ThorStatic.decision,ThorHelpers.loop_type,ThorChecks.noAlloc,
    List.mem_map,anyNode]

theorem checkedBody (c : Config) (b : VetFn.Body) (ok : gate c (.checkedFn b)) :
    ∀ a : VetFn.Caller, VetFn.Pre a a.initial 0 b :=
  VetFn.safe_for_all_callers b ok

-- Only closed specializations of unary word calls participate here. The
-- source checks all substitutions before filtering (including the losers).
structure Decl where
  key : Key
  param : Key
  signature : ThorDispatch.Instance
  body : Flow.Stmt

inductive Request where
  | overload
  | callback (provided : Option Key) (fallback : Key)

def word (c : Config) := ThorIdentity.TypeTerm.atom "int" c.bytes c.bytes
def actual (c : Config) : List ThorDispatch.Actual := [⟨none,word c⟩]

def ready (c : Config) (d : Decl) :=
  let s := d.signature
  !s.rigid && s.valid (actual c) &&
  match s.derive.parameters with
  | [p] => !p.variadic && p.fallback.isNone
  | _ => false

def table (c : Config) (ds : List Decl) :=
  decide (ds.map Decl.key).Nodup && ds.all (ready c)

def eligible (c : Config) (r : Request) (d : Decl) :=
  let selected := match r with
    | .overload => true
    | .callback k fallback => d.key == k.getD fallback
  selected && (ThorDispatch.attempt (actual c) d.signature.derive).isSome

-- Result types cannot silently disambiguate an overloaded call.
def resolve (c : Config) (r : Request) (ds : List Decl) : Option Decl :=
  if table c ds then
    match ds.filter (eligible c r) with
    | [d] => if d.signature.derive.results = word c then some d else none
    | _ => none
  else none

def dispatch (c : Config) (r : Request) (ds : List Decl) : Option Decl := do
  guard (table c ds && ds.countP (eligible c r) == 1)
  let d ← ds.find? (eligible c r)
  guard (d.signature.derive.results = word c)
  return d

theorem findFirst (ds : List Decl) (p : Decl → Bool) :
    ds.find? p = (ds.filter p).head? := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.find?_cons,List.filter_cons]
    cases h : p d <;> simp only [Bool.false_eq_true, ↓reduceIte, List.head?_cons, ih]

theorem selected (c : Config) (r : Request) (ds : List Decl) :
    dispatch c r ds = resolve c r ds := by
  unfold dispatch resolve
  cases table c ds <;> simp [guard]
  rw [List.countP_eq_length_filter,findFirst]
  cases ds.filter (eligible c r) with
  | nil => rfl
  | cons d xs =>
    cases xs with
    | nil => simp; split <;> rfl
    | cons => simp

theorem unique (c : Config) (r : Request) (ds : List Decl) (d : Decl) :
    dispatch c r ds = some d ↔
    table c ds ∧ ds.filter (eligible c r) = [d] ∧ d.signature.derive.results = word c := by
  rw [selected]
  unfold resolve
  split
  · rename_i h
    simp only [h,true_and]
    split
    · split <;> simp_all <;> grind
    · grind
  · simp_all

theorem callback (c : Config) (k : Option Key) (fallback : Key) (ds : List Decl) (d : Decl)
    (ok : dispatch c (.callback k fallback) ds = some d) : d.key = k.getD fallback := by
  obtain ⟨_,hs,_⟩ := (unique ..).mp ok
  have mem : d ∈ ds.filter (eligible c (.callback k fallback)) := by simp [hs]
  simpa [eligible] using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp mem).2).1

-- The runtime alternative retains the branch. A failed required or
-- selected computation is never silently converted into a runtime call.
def residual : ThorPhase.Input → Source.Expr
  | .literal n => .integer n
  | .branch x p a b => .choose (.flag (if x = p then true else false)) (.integer a) (.integer b)

def residualCode : ThorPhase.Input → Odin.Term
  | .literal n => .word n
  | .branch x p a b => .branch (.constant (x == p)) (.word a) (.word b)

-- Demand-first specification, separate from the emitter's mode-first
-- boolean policy. The equality below splits the entire finite request.
def byDemand (r : ThorSemantics.Request) : ThorSemantics.Phase :=
  let available := r.eligible && (!r.barrier || r.mode == .override)
  let eager := r.mode == .aggressive || r.mode == .override
  match r.demand with
  | .explicitRun => if available then .execute else .reject
  | .constant => if available && (r.function || eager) then .execute else .reject
  | .optional =>
      if available && (eager || (r.mode == .normal && r.function && !r.debug))
      then .execute else .runtime

theorem policyExact (r : ThorSemantics.Request) : ThorSemantics.selectPhase r = byDemand r := by
  obtain ⟨m,d,f,e,b,g⟩ := r
  cases m <;> cases d <;> cases f <;> cases e <;> cases b <;> cases g <;> rfl

def phase (r : ThorSemantics.Request) (x : ThorPhase.Input) : Option Source.Expr :=
  match byDemand r with
  | .reject => none
  | .execute => some (.integer (ThorPhase.eval x))
  | .runtime => some (residual x)

def stage (r : ThorSemantics.Request) (x : ThorPhase.Input) : Option Odin.Term :=
  match ThorSemantics.selectPhase r with
  | .reject => none
  | .execute => some (.word (ThorPhase.emitted x))
  | .runtime => some (residualCode x)

theorem staged (c : Config) (r : ThorSemantics.Request) (x : ThorPhase.Input) :
    stage r x = (phase r x).map (lower c) := by
  unfold stage phase
  rw [policyExact]
  cases byDemand r with
  | reject => rfl
  | execute => rw [ThorPhase.choice]; rfl
  | runtime =>
    cases x <;> simp [residual,residualCode,lower] <;> grind

end ThorExtension
