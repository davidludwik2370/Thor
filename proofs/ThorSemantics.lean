import ThorLower
import VetGenerations

/- Common semantics of resolved Thor fragments. Variables are declaration
   identities. Scalar integers are mathematical, buffers have logical identities.
   This is an executable specification, independent of generated Odin syntax. -/
namespace ThorSemantics
open VetGenerations

inductive Ty where
  | integer | boolean
  deriving DecidableEq

inductive Scalar where
  | num (n : Int) | bit (b : Bool)
  deriving DecidableEq

def Scalar.ty : Scalar → Ty
  | .num _ => .integer
  | .bit _ => .boolean

inductive Stop where
  | returned (values : List Scalar)
  | brk (label : Nat) | cont (label : Nat)
  | trap | invalid | rejected | limit
  deriving DecidableEq

structure World where
  vars : List (Nat × Scalar) := []
  heap : State := {}
  cells : List (Nat × List Int) := []
  -- A stored slice keeps its bounds even when the backing array grows.
  spans : List (Nat × (Nat × Nat × Bool)) := []
  trace : List Nat := []
  deriving DecidableEq

abbrev Action (α : Type) := World → Except Stop α × World
abbrev Cmd := Action Unit

def done (v : α) : Action α := fun s => (.ok v, s)
def stop (e : Stop) : Action α := fun s => (.error e, s)
def bind (a : Action α) (k : α → Action β) : Action β := fun s =>
  match a s with
  | (.ok v, t) => k v t
  | (.error e, t) => (.error e, t)

def seq (a b : Cmd) : Cmd := bind a fun _ => b
def mark (site : Nat) : Cmd := fun s => (.ok (), {s with trace := s.trace ++ [site]})
def choose (g : Action Bool) (a b : Action α) := bind g fun c => if c then a else b

-- A local proof may replace an operation under an arbitrary continuation.
def Same (a b : Action α) := ∀ s, a s = b s

theorem substitution {a b : Action α} {f g : α → Action β}
    (value : Same a b) (next : ∀ v, Same (f v) (g v)) :
    Same (bind a f) (bind b g) := by
  rw [funext value, funext fun v => funext (next v)]
  exact fun _ => rfl

theorem associate (a : Action α) (b : α → Action β) (c : β → Action γ) :
    Same (bind (bind a b) c) (bind a fun v => bind (b v) c) := by
  intro s
  unfold bind
  cases a s with | mk e t => cases e <;> rfl

theorem skipped (a b : Action α) (g : Action Bool) (s t : World) (h : g s = (.ok false, t)) :
    choose g a b s = b t := by simp [choose, bind, h]

theorem abort (a : Action α) (k : α → Action β) (s t : World) (e : Stop)
    (h : a s = (.error e, t)) : bind a k s = (.error e, t) := by simp [bind, h]

def load (x : Nat) (ty : Ty) : Action Scalar := fun s =>
  match s.vars.lookup x with
  | some v => if v.ty = ty then (.ok v, s) else (.error .rejected, s)
  | none => (.error .rejected, s)

def assign (x : Nat) (ty : Ty) (v : Scalar) : Cmd := fun s =>
  if v.ty = ty then (.ok (), {s with vars := (x,v)::s.vars}) else (.error .rejected, s)

theorem read_after_assign (x : Nat) (v : Scalar) (s : World) :
    bind (assign x v.ty v) (fun _ => load x v.ty) s =
      (.ok v, {s with vars := (x,v)::s.vars}) := by
  simp [assign, bind, load, List.lookup]

-- Wrap the remaining scope only when registration is reached. An abort
-- promises no cleanup. A cleanup that itself aborts wins over a pending exit.
def unwind : Except Stop Unit → Bool
  | .ok _ | .error (.returned _) | .error (.brk _) | .error (.cont _) => true
  | _ => false

def scope (body cleanup : Cmd) : Cmd := fun s =>
  let (e,t) := body s
  if unwind e then bind cleanup (fun _ u => (e,u)) t else (e,t)

theorem cleanup_order (body a b : Cmd) (s t u v : World) (e : Except Stop Unit)
    (exit : body s = (e,t)) (ordinary : unwind e)
    (last : b t = (.ok (),u)) (first : a u = (.ok (),v)) :
    scope (scope body b) a s = (e,v) := by
  simp [scope, bind, exit, ordinary, last, first]

theorem no_unwind (body cleanup : Cmd) (s t : World) (e : Except Stop Unit)
    (exit : body s = (e,t)) (h : unwind e = false) :
    scope body cleanup s = (e,t) := by simp [scope, exit, h]

-- Fuel limits the number of tested guards, including the final false one.
-- A limit is an incomplete observation, never a normal loop exit.
def loop (label : Nat) (g : Action Bool) (body post : Cmd) : Nat → Cmd
  | 0 => stop .limit
  | n+1 => choose g (fun s =>
    let again := seq post (loop label g body post n)
    match body s with
    | (.ok (),t) => again t
    | (.error (.brk k),t) => if k = label then (.ok (),t) else (.error (.brk k),t)
    | (.error (.cont k),t) => if k = label then again t else (.error (.cont k),t)
    | result => result) (done ())

theorem more_fuel (label : Nat) (g : Action Bool) (body post : Cmd)
    (n extra : Nat) (s : World) (complete : (loop label g body post n s).1 ≠ .error .limit) :
    loop label g body post (n + extra) s = loop label g body post n s := by
  induction n generalizing s with
  | zero => exact False.elim (complete rfl)
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [loop, choose, seq, bind] at complete ⊢
    repeat' first | rfl | exact ih _ complete | (split at complete <;> try simp_all only [↓reduceIte])

-- Reinterpret the old control-flow language using only the common operations.
-- The old semantics serves as an independent reference for this embedding.
def probe (env : ThorLower.Inputs) : ThorLower.Cond → Action Bool
  | .atom i => bind (mark i) fun _ => done (env i)
  | .both a b => choose (probe env a) (probe env b) (done false)
  | .either a b => choose (probe env a) (done true) (probe env b)

theorem guard_embedding (env : ThorLower.Inputs) (c : ThorLower.Cond) (s : World) :
    probe env c s = (.ok (ThorLower.test env c).2,
      {s with trace := s.trace ++ (ThorLower.test env c).1}) := by
  induction c generalizing s with
  | atom => rfl
  | both a b ia ib | either a b ia ib =>
    cases h : (ThorLower.test env a).2 <;>
      simp [probe, choose, bind, ia, ib, done, ThorLower.test, h, List.append_assoc]

def interpret (env : ThorLower.Inputs) : ThorLower.Plan → Cmd
  | .mark n => mark n
  | .ret n => stop (.returned [.num n])
  | .seq a b => seq (interpret env a) (interpret env b)
  | .choose c a b => choose (probe env c) (interpret env a) (interpret env b)
  | .onExit n b => scope (interpret env b) (mark n)

def observe (t : ThorLower.Trace) : Cmd := fun s =>
  let result := match t.2 with
    | none => Except.ok ()
    | some n => Except.error (Stop.returned [.num n])
  (result, {s with trace := s.trace ++ t.1})

theorem control_embedding (env : ThorLower.Inputs) (p : ThorLower.Plan) :
    interpret env p = observe (ThorLower.spec env p) := by
  induction p with
  | mark => rfl
  | ret n => funext s; simp [interpret, stop, ThorLower.spec, observe]
  | seq a b ia ib =>
    funext s
    cases h : (ThorLower.spec env a).2 <;>
      simp [interpret, ia, ib, observe, seq, bind, ThorLower.spec, ThorLower.prepend, h, List.append_assoc]
  | choose c a b ia ib =>
    funext s
    cases h : (ThorLower.test env c).2 <;>
      simp [interpret, ia, ib, observe, choose, bind, guard_embedding, ThorLower.spec, ThorLower.prepend, h,
        List.append_assoc]
  | onExit n b ih =>
    funext s
    cases h : (ThorLower.spec env b).2 <;>
      simp [interpret, ih, scope, observe, ThorLower.spec, h, unwind, bind, mark, List.append_assoc]

theorem control_lowering (env : ThorLower.Inputs) (p : ThorLower.Plan) :
    interpret env p = observe (ThorLower.run env (ThorLower.compile p)) := by
  rw [ThorLower.preserves, control_embedding]

-- Resolved buffer operations. A view is a captured value, never a lookup
-- delayed until after the index runs. The current heap is consulted on use.
structure View where
  header : Header
  base : Nat
  size : Nat
  writable : Bool
  deriving DecidableEq

def allocate (x : Nat) (xs : List Int) : Cmd := fun s =>
  (.ok (), {s with heap := s.heap.fresh x, cells := (s.heap.live.length,xs)::s.cells})

def requireHeader (x : Nat) (consume : Bool) : Action Header := fun s =>
  match s.heap.get x with
  | none => (.error .invalid, s)
  | some h =>
    if VetOwnership.admit (s.heap.alive h.root) false consume h.owner then (.ok h, s)
    else (.error .invalid, s)

theorem admission (x : Nat) (consume : Bool) (s : World) (h : Header) :
    requireHeader x consume s = (.ok h,s) ↔ s.heap.get x = some h ∧ Allows s.heap h consume := by
  cases hx : s.heap.get x with
  | none => simp [requireHeader, hx]
  | some v =>
    cases v with
    | mk n own =>
      cases own <;> cases consume <;> cases alive : s.heap.alive n <;>
        simp [requireHeader, hx, VetOwnership.admit, Allows, alive] <;>
        rintro rfl <;> simp [alive]

def borrow (src dst : Nat) : Cmd :=
  bind (requireHeader src false) fun v s => (.ok (), {s with heap := s.heap.put dst v.loan})

def release (x : Nat) : Cmd :=
  bind (requireHeader x true) fun v s => (.ok (), {s with heap := s.heap.drop v.root})

def contents (s : World) (v : Header) := (s.cells.lookup v.root).getD []

def transfer (src dst : Nat) : Cmd :=
  bind (requireHeader src true) fun v s =>
    (.ok (), {s with heap := move s.heap v dst, cells := (s.heap.live.length, contents s v)::s.cells})

def capture (x : Nat) (writable : Bool) : Action View :=
  bind (requireHeader x false) fun h s => (.ok ⟨h,0,(contents s h).length,writable⟩, s)

-- This is the mathematical normalization before machine integer narrowing.
def offset (n : Nat) (i : Int) : Int := if i < 0 then (n : Int) + i else i

theorem element_range (n : Nat) (i : Int) :
    (0 ≤ offset n i ∧ offset n i < n) ↔ -(n : Int) ≤ i ∧ i < n := by
  unfold offset
  split <;> omega

def project (v : View) (lo hi : Int) : Action View :=
  let l := offset v.size lo
  let r := offset v.size hi
  if 0 ≤ l ∧ l ≤ r ∧ r ≤ v.size then
    done ⟨v.header.loan,v.base+l.toNat,(r-l).toNat,v.writable⟩
  else stop .trap

theorem subview (v w : View) (lo hi : Int) (s t : World)
    (ok : project v lo hi s = (.ok w,t)) :
    w.header.root = v.header.root ∧ w.header.owner = false ∧ w.writable = v.writable ∧
    v.base ≤ w.base ∧ w.base + w.size ≤ v.base + v.size := by
  unfold project at ok
  split at ok
  · simp [done] at ok
    rw [← ok.1]
    simp [Header.loan]
    omega
  · simp [stop] at ok

def locate (v : View) (i : Int) (write : Bool) : Action Nat := fun s =>
  let j := offset v.size i
  if !s.heap.alive v.header.root then (.error .invalid,s)
  else if write && !v.writable then (.error .rejected,s)
  else if 0 ≤ j ∧ j < v.size then
    if v.base + j.toNat < (contents s v.header).length then (.ok (v.base + j.toNat),s)
    else (.error .invalid,s)
  else (.error .trap,s)

def readAt (v : View) (i : Int) : Action Int :=
  bind (locate v i false) fun j s =>
    match (contents s v.header)[j]? with
    | some n => (.ok n, s)
    | none => (.error .invalid, s)

def writeAt (v : View) (i n : Int) : Cmd :=
  bind (locate v i true) fun j s =>
    (.ok (), {s with cells := (v.header.root,(contents s v.header).set j n)::s.cells})

def index (base : Action View) (i : Action Int) : Action Int :=
  bind base fun v => bind i (readAt v)

theorem snapshot (base : Action View) (i : Action Int) (s t u : World) (v : View) (n : Int)
    (first : base s = (.ok v,t)) (second : i t = (.ok n,u)) :
    index base i s = readAt v n u := by simp [index, bind, first, second]

theorem retired (v : View) (i : Int) (s : World) (dead : s.heap.alive v.header.root = false) :
    readAt v i s = (.error .invalid,s) := by simp [readAt, locate, bind, dead]

theorem release_expires (s : World) (x : Nat) (v : View) (h : Header) (i : Int)
    (owns : requireHeader x true s = (.ok h,s)) (alias : v.header.root = h.root) :
    (seq (release x) (bind (readAt v i) fun _ => done ()) s).1 = .error .invalid := by
  have dead : (s.heap.drop h.root).alive v.header.root = false := by
    rw [dropped, alias]
    simp [VetOwnership.retire]
  simp [seq, release, bind, owns, readAt, locate, dead]

theorem move_preserves (s : World) (x y : Nat) (v : View) (h : Header) (i : Int)
    (owns : requireHeader x true s = (.ok h,s)) (alias : v.header.root = h.root) :
    let t := (transfer x y s).2
    (readAt v i t).1 = .error .invalid ∧
    t.heap.get y = some ⟨s.heap.live.length,true⟩ ∧
    t.heap.alive s.heap.live.length ∧ contents t ⟨s.heap.live.length,true⟩ = contents s h := by
  obtain ⟨_,alive,whole⟩ := (admission ..).mp owns
  have own := whole rfl
  obtain ⟨dead,dst,live,_⟩ := move_expires_aliases s.heap h y own alive
  simp [transfer, bind, owns, readAt, locate, alias, dead, dst, own, live, contents]

theorem element_access (v : View) (s : World) (i : Int) (write : Bool) (j : Nat) :
    locate v i write s = (.ok j,s) ↔
      s.heap.alive v.header.root ∧ (write → v.writable) ∧
      (-(v.size : Int) ≤ i ∧ i < v.size) ∧
      v.base + (offset v.size i).toNat = j ∧ j < (contents s v.header).length := by
  rw [← element_range]
  simp only [locate]
  split
  · rename_i dead
    simp_all
  split
  · rename_i denied
    simp_all
  split
  · split <;> simp_all <;> grind
  · simp_all; omega

theorem write_read (v : View) (s : World) (i val : Int) (j : Nat)
    (ok : locate v i true s = (.ok j,s)) :
    let t := (writeAt v i val s).2
    readAt v i t = (.ok val, t) := by
  obtain ⟨live,_,bounds,atIndex,inside⟩ := (element_access ..).mp ok
  let t := (writeAt v i val s).2
  have cells : contents t v.header = (contents s v.header).set j val := by
    simp [t, writeAt, bind, ok, contents]
  have same : t.heap = s.heap := by simp [t, writeAt, bind, ok]
  have allowed : locate v i false t = (.ok j,t) := by
    apply (element_access ..).mpr
    rw [same, cells, List.length_set]
    exact ⟨live,by simp,bounds,atIndex,inside⟩
  change readAt v i t = _
  simp [readAt, bind, allowed, cells, List.getElem?_set_self inside, t]

-- The selector is given a resolved request. Eligibility includes known
-- inputs, the native target, purity and supported materialization. Cached
-- results can only be consulted after selection, with a matching key.
inductive Mode where
  | required | normal | aggressive | override
  deriving DecidableEq
inductive Demand where
  | explicitRun | constant | optional
  deriving DecidableEq
inductive Phase where
  | execute | runtime | reject
  deriving DecidableEq

structure Request where
  mode : Mode
  demand : Demand
  function : Bool
  eligible : Bool
  barrier : Bool
  debug : Bool
  deriving DecidableEq

def selectPhase (r : Request) : Phase :=
  let blocked := r.barrier && r.mode != .override
  let ordinary := r.mode == .aggressive || r.mode == .override
  let allowed := r.demand == .explicitRun || ordinary ||
    (r.function && (r.demand == .constant || (r.mode == .normal && !r.debug)))
  if r.eligible && !blocked && allowed then .execute
  else if r.demand == .optional then .runtime
  else .reject

theorem mandatory (r : Request) (h : r.demand ≠ .optional) :
    selectPhase r ≠ .runtime := by
  simp [selectPhase,h]
  split <;> simp

theorem phase_guard (r : Request) (h : selectPhase r = .execute) :
    r.eligible ∧ (r.barrier → r.mode = .override) := by
  simp [selectPhase] at h
  split at h <;> grind

-- Model a selected computation returning a self-contained scalar.
-- Failure after starting a helper rejects the build, with no runtime retry.
def stage (r : Request) (helper : Unit → Option Scalar) (runtime : Action Scalar) : Action Scalar :=
  match selectPhase r with
  | .reject => stop .rejected
  | .runtime => runtime
  | .execute => match helper () with
    | none => stop .rejected
    | some v => done v

theorem no_retry (r : Request) (helper : Unit → Option Scalar) (runtime : Action Scalar)
    (started : selectPhase r = .execute) (failed : helper () = none) :
    stage r helper runtime = stop .rejected := by simp [stage, started, failed]

theorem cache_hit (r : Request) (helper cached : Unit → Option Scalar) (runtime : Action Scalar)
    (agrees : selectPhase r = .execute → cached () = helper ()) :
    stage r cached runtime = stage r helper runtime := by
  unfold stage
  cases h : selectPhase r <;> first | rfl | rw [agrees h]

-- A lowering may have private state. The caller chooses which declarations
-- are observable. Agree intentionally requires identical generation numbers;
-- a pass that renumbers them needs a stronger correspondence of its own.
def Agree (visible : List Nat) (s t : World) : Prop :=
  s.trace = t.trace ∧ s.heap = t.heap ∧ s.cells = t.cells ∧ s.spans = t.spans ∧
  ∀ x ∈ visible, s.vars.lookup x = t.vars.lookup x

def Sim (R : World → World → Prop) (a b : Action α) : Prop :=
  ∀ s t, R s t → (a s).1 = (b t).1 ∧ R (a s).2 (b t).2

theorem sim_bind {R : World → World → Prop} {a b : Action α} {f g : α → Action β}
    (first : Sim R a b) (next : ∀ v, Sim R (f v) (g v)) :
    Sim R (bind a f) (bind b g) := by
  intro s t h
  obtain ⟨out,rel⟩ := first s t h
  rcases hr : a s with ⟨r,u⟩
  rcases hq : b t with ⟨q,v⟩
  simp only [hr,hq,bind] at out rel ⊢
  subst q
  cases r with
  | ok val => exact next val u v rel
  | error => exact ⟨rfl,rel⟩

theorem sim_scope {R : World → World → Prop} {a b c d : Cmd}
    (body : Sim R a b) (cleanup : Sim R c d) :
    Sim R (scope a c) (scope b d) := by
  intro s t h
  obtain ⟨out,rel⟩ := body s t h
  rcases hr : a s with ⟨r,u⟩
  rcases hq : b t with ⟨q,v⟩
  simp only [hr,hq,scope] at out rel ⊢
  subst q
  split
  · exact sim_bind (f := fun _ w => (r,w)) (g := fun _ w => (r,w)) cleanup (fun _ _ _ equal => ⟨rfl,equal⟩) u v rel
  · exact ⟨rfl,rel⟩

-- Pointwise for every observation depth, including divergence prefixes.
-- In particular an outer jump does not run the inner post expression.
theorem sim_loop {R : World → World → Prop} {g g' : Action Bool}
    {a b post post' : Cmd} (test : Sim R g g') (body : Sim R a b)
    (step : Sim R post post') (label fuel : Nat) :
    Sim R (loop label g a post fuel) (loop label g' b post' fuel) := by
  induction fuel with
  | zero => exact fun _ _ h => ⟨rfl,h⟩
  | succ n ih =>
    have again : Sim R (seq post (loop label g a post n))
        (seq post' (loop label g' b post' n)) := sim_bind step fun _ => ih
    simp only [loop]
    apply sim_bind test
    intro take
    cases take
    · exact fun _ _ h => ⟨rfl,h⟩
    · intro s t h
      obtain ⟨out,rel⟩ := body s t h
      rcases ha : a s with ⟨r,u⟩
      rcases hb : b t with ⟨q,v⟩
      simp only [ha,hb, ↓reduceIte] at out rel ⊢
      subst q
      cases r with
      | ok => exact again u v rel
      | error e =>
        cases e with
        | brk k => by_cases hit : k = label <;> simp only [hit, ↓reduceIte] <;> exact ⟨trivial,rel⟩
        | cont k =>
          by_cases hit : k = label
          · simp only [hit, ↓reduceIte]; exact again u v rel
          · simp only [hit, ↓reduceIte]; exact ⟨trivial,rel⟩
        | _ => exact ⟨rfl,rel⟩

theorem private_temp (visible : List Nat) (x : Nat) (v : Scalar) (fresh : x ∉ visible) :
    Sim (Agree visible) (done ()) (assign x v.ty v) := by
  intro s t h
  obtain ⟨events,heap,cells,spans,env⟩ := h
  simp only [done, assign, ↓reduceIte]
  refine ⟨trivial,events,heap,cells,spans,?_⟩
  intro y seen
  have ne : y ≠ x := by intro eq; exact fresh (eq ▸ seen)
  simp [List.lookup,beq_eq_false_iff_ne.mpr ne,env y seen]

-- One resolved scalar result slot. A normal Odin return snapshots the value.
-- A function with owned results instead promotes slots after user defers,
-- including a scalar sibling of the owner. Payload promotion is separate.
inductive Delivery where
  | native | promoted

def returnSlot (mode : Delivery) (x : Nat) (ty : Ty) : Cmd :=
  match mode with
  | .native => bind (load x ty) fun v => stop (.returned [v])
  | .promoted => stop (.returned [])

def deliver (mode : Delivery) (x : Nat) (ty : Ty) (body : Cmd) : Action Scalar := fun s =>
  match body s with
  | (.error (.returned vs), t) =>
    match mode, vs with
    | .promoted, [] => load x ty t
    | .native, [v] => if v.ty = ty then (.ok v,t) else (.error .rejected,t)
    | _, _ => (.error .rejected,t)
  | (.ok (), t) => (.error .rejected,t)
  | (.error other,t) => (.error other,t)

theorem native_snapshot (x : Nat) (ty : Ty) (v : Scalar) (s t : World) (cleanup : Cmd)
    (value : load x ty s = (.ok v,s)) (typed : v.ty = ty) (ok : cleanup s = (.ok (),t)) :
    deliver .native x ty (scope (returnSlot .native x ty) cleanup) s = (.ok v,t) := by
  simp [returnSlot, deliver, scope, stop, bind, unwind, value, ok, typed]

theorem named_cleanup (x : Nat) (ty : Ty) (s t : World) (cleanup : Cmd)
    (ok : cleanup s = (.ok (),t)) :
    deliver .promoted x ty (scope (returnSlot .promoted x ty) cleanup) s = load x ty t := by
  simp [returnSlot, deliver, scope, stop, bind, unwind, ok]

end ThorSemantics
