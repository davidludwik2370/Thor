import P3GeneralSourceBodies

/- A fact belongs to a particular storage slot, not its name, signature,
   or position in a declaration table. This pass describes static policy
   only. The executable term still reads a callback at each invocation. -/
namespace Production.Standard.General.Source.Raw.Body.Providers
open PartC (Site Callee)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

abbrev Env := List (Callee × Callee)
structure Pick where
  provider : Callee
  fixed : Bool
  deriving DecidableEq
abbrev Table := List (Site × Option Pick)

-- Agreement, including absence of information, at a control-flow join.
def agree {α : Type} [DecidableEq α] (x y : Option α) : Option α :=
  if x == y then x else none

theorem agreed {α : Type} [DecidableEq α] {x y : Option α} {k : α} :
    agree x y = some k ↔ x = some k ∧ y = some k := by
  unfold agree
  split <;> simp_all
  intro left right
  exact ‹¬x = y› (left.trans right.symm)

def atSite (t : Table) (p : Site) : Option Pick := do
  let x :: xs := t.filter (·.1 == p) | none
  let k ← x.2
  if xs.all (fun y => y.2 == some k) then some k else none

theorem witnessed {t : Table} {p k} (h : atSite t p = some k) :
    (p,some k) ∈ t ∧ ∀ v, (p,v) ∈ t → v = some k := by
  cases e : t.filter (·.1 == p) with
  | nil => simp [atSite,e] at h
  | cons x xs =>
    obtain ⟨q,_|j⟩ := x
    · simp [atSite,e] at h
    have first : (q,some j) ∈ t.filter (·.1 == p) := by rw [e]; exact .head _
    simp only [List.mem_filter,beq_iff_eq] at first
    obtain ⟨first,rfl⟩ := first
    by_cases all : xs.all (fun y => y.2 == some j)
    · simp [atSite,e,all] at h
      subst k
      refine ⟨first,fun v hv => ?_⟩
      have mem : (q,v) ∈ t.filter (·.1 == q) := List.mem_filter.mpr ⟨hv,by simp⟩
      rw [e,List.mem_cons] at mem
      rcases mem with eq|rest
      · exact congrArg Prod.snd eq
      · exact eq_of_beq (List.all_eq_true.mp all _ rest)
    · simp [atSite,e,all] at h

def read (env : Env) : Operand → Option Callee
  | .exact (.typed _ (.callback k)) => k
  | .input k (.callable ..) => env.lookup k
  | .directive _ _ x => read env x
  | .compute ⟨_,.select,_,_⟩ _ [_,a,b] => agree (read env a) (read env b)
  | _ => none

-- A mutable variable may have an exact target for no_alloc while its
-- type alone still governs the caller's read-only permission.
def inspectAt (env : Env) (fixed : List Callee) : Operand → Table
  | .dispatch _ c hs f xs =>
    let pick := do
      let k ← read env f
      guard (hs.any fun h => h.key == k)
      let frozen := match f with
        | .input slot _ => fixed.contains slot
        | .exact .. => true
        | _ => false
      pure (Pick.mk k frozen)
    (c.atCall,pick) :: (inspectAt env fixed f ++ xs.flatMap (inspectAt env fixed))
  | .unwrap _ f xs => inspectAt env fixed f ++ xs.flatMap (inspectAt env fixed)
  | .directive _ _ x => inspectAt env fixed x
  | .series _ _ xs | .compute _ _ xs | .call _ xs | .choice _ xs _ => xs.flatMap (inspectAt env fixed)
  | _ => []

-- A callback slot whose address escapes could be rebound by a call.
-- Scan the original uses, even where the action tree is incomplete.
def exposed : Operand → List Callee
  | .series ⟨_,.address ..,_⟩ _ [.input k (.callable ..)] => [k]
  | .dispatch _ _ _ f xs | .unwrap _ f xs => exposed f ++ xs.flatMap exposed
  | .directive _ _ x => exposed x
  | .series _ _ xs | .compute _ _ xs | .call _ xs | .choice _ xs _ => xs.flatMap exposed
  | _ => []

def sample (env : Env) : Actions → List (Option Callee)
  | .value _ x => if x.width == 1 then [read env x] else List.replicate x.width none
  | .zero types => List.replicate types.length none
  | _ => [none]

def dest : Actions → Option Callee
  | .value _ (.input k (.callable ..)) => some k
  | _ => none

-- Compute all RHSs in the old environment. Even an unknown value
-- invalidates the previous binding. Do not shift across blanks.
def assign (blocked : List Callee) (env : Env) (ks : List (Option Callee))
    (vs : List (Option Callee)) : Env :=
  let keep := env.filter fun pair => !ks.contains (some pair.1)
  if ks.length != vs.length then keep else
  ((ks.zip vs).filterMap fun (dst,src) => do
    let k ← dst
    guard (!blocked.contains k && ks.count (some k) == 1)
    return (k,← src)) ++ keep

def intersect (l r : Env) : Env :=
  l.filter fun (k,v) => r.lookup k == some v

-- Separate ordinary completion from early exits. A continuation sees
-- only the former. A registered defer sees both at block exit.
abbrev Paths := Option Env
def joinPaths : Paths → Paths → Paths
  | none,r => r
  | l,none => l
  | some l,some r => some (intersect l r)

structure Result where
  next : Paths
  leaving : Paths := none
  events : Table := []

abbrev Step := Env → Result
def skipStep : Step := fun env => ⟨some env,none,[]⟩

def follow (a b : Step) : Step := fun env =>
  let r := a env
  match r.next with
  | none => r
  | some live =>
    let q := b live
    ⟨q.next,joinPaths r.leaving q.leaving,r.events ++ q.events⟩

def sequence (xs : List Step) : Step := xs.foldr follow skipStep

def ensure (tail task : Step) : Step := fun env =>
  let r := tail env
  match joinPaths r.next r.leaving with
  | none => r
  | some incoming =>
    let q := task incoming
    let next := r.next.bind fun _ => q.next
    let leaving := joinPaths q.leaving (r.leaving.bind fun _ => q.next)
    ⟨next,leaving,r.events ++ q.events⟩

def delayed : Actions → Bool
  | .delay .. => true
  | _ => false

-- Mask loop-carried bindings even on the first guard evaluation.
structure Writes where
  keys : List Callee := []
  missing : Bool := false

def union (ws : List Writes) : Writes := ⟨ws.flatMap Writes.keys,ws.any Writes.missing⟩

def writes : Actions → Writes
  | .store _ dst _ => ⟨dst.filterMap dest,false⟩
  | .branch _ t y n | .loop _ t y n => union [writes t,writes y,writes n]
  | .scope _ _ _ _ _ _ _ b | .discard b | .delay b => writes b
  | .block _ xs => union (xs.map writes)
  | .unknown => ⟨[],true⟩
  | _ => {}

def stable (env : Env) (fixed : List Callee) (w : Writes) : Env :=
  env.filter fun (k,_) => fixed.contains k || (!w.missing && !w.keys.contains k)

-- An optional propagation can also leave from inside a value.
-- Where that transfer is not split further, include an exit at the
-- current state. This matters for a defer registered before the value.
def transfer : Operand → Bool
  | .unwrap .. => true
  | .dispatch _ _ _ f xs => transfer f || xs.any transfer
  | .directive _ _ x => transfer x
  | .series _ _ xs | .compute _ _ xs | .call _ xs | .choice _ xs _ => xs.any transfer
  | _ => false

def flow (blocked fixed : List Callee) : Actions → Step
  | .value _ x => fun env =>
    ⟨some env,if transfer x then some env else none,inspectAt env fixed x⟩
  | .zero .. => skipStep
  | .discard x | .delay x => flow blocked fixed x
  | .block _ xs =>
    (xs.map fun x => (delayed x,flow blocked fixed x)).foldr
      (fun (defer,task) tail => if defer then ensure tail task else follow task tail) skipStep
  | .scope _ slots writable mask _ _ xs b =>
    let ks := slots.map Prod.fst
    let drop := fun (env : Env) => env.filter fun e => !ks.contains e.1
    follow (sequence (xs.map (flow blocked fixed))) fun env =>
      let vals := retainedSlots mask (xs.flatMap (sample env))
      let inner := assign blocked env (ks.map some) vals
      let q := flow blocked (if writable then fixed else ks ++ fixed) b inner
      ⟨q.next.map drop,q.leaving.map drop,q.events⟩
  | .store _ dst src =>
    follow (sequence (dst.map (flow blocked fixed) ++ src.map (flow blocked fixed))) fun env =>
      let next := assign blocked env (dst.map dest) (src.flatMap (sample env))
      ⟨some next,none,[]⟩
  | .branch _ t y n =>
    follow (flow blocked fixed t) fun env =>
      let left := flow blocked fixed y env
      let right := flow blocked fixed n env
      ⟨joinPaths left.next right.next,joinPaths left.leaving right.leaving,left.events ++ right.events⟩
  | .loop _ t b post => fun env =>
    let stableEnv := stable env fixed (union [writes t,writes b,writes post])
    let r := sequence [flow blocked fixed t,flow blocked fixed b,flow blocked fixed post] stableEnv
    {r with next := some stableEnv}
  | .exit _ xs => follow (sequence (xs.map (flow blocked fixed))) (fun env => ⟨none,some env,[]⟩)
  | .unknown => fun env =>
    let after := stable env fixed ⟨[],true⟩
    ⟨some after,some after,[]⟩

def summary {s : Universe} {cmd : Argv.Command} (r : Routine s cmd) : Table :=
  if !r.targets.any (·.indirect) then [] else
  let blocked := r.uses.flatMap fun u => exposed u.operand
  (flow blocked [] r.actions []).events

theorem survivesJoin {l r : Env} {k v : Callee} :
    (k,v) ∈ intersect l r ↔ (k,v) ∈ l ∧ r.lookup k = some v := by
  simp [intersect]

theorem noContinuation {step tail : Step} {env : Env} (ended : (step env).next = none) :
    follow step tail env = step env := by
  simp [follow,ended]

theorem unwindAfterExit {step task : Step} {env last : Env}
    (ended : (step env).next = none) (returned : (step env).leaving = some last) :
    (ensure step task env).events = (step env).events ++ (task last).events ∧
    (ensure step task env).next = none := by
  simp [ensure,ended,returned,joinPaths]


end Production.Standard.General.Source.Raw.Body.Providers
