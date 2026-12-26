import ThorFrontMemo
import ThorFrontParse

/- Fixed-input name resolution. A reply contains both an answer (possibly
   negative) and the imports encountered before that answer was selected.
   demand IDs stand for complete import requests, including the use site.
   The oracle represents a completed cold lookup. No such assumption is
   made about a tentative result returned through a recursion cutoff. -/
namespace ThorFrontCache
open ThorFrontMemo

theorem installed : (include_str "../rust/src/resolver_policy.rs") = ThorFrontMemo.rust := by
  decide +kernel

structure Reply (α : Type) where
  value : α
  needs : List Nat

structure State (κ α : Type) where
  delta : κ → Option α
  parent : κ → Option α
  tracking : Bool
  dirty : Bool
  pending : List Nat

variable {κ α : Type}
def empty (tracking := false) : State κ α :=
  ⟨fun _ => none,fun _ => none,tracking,false,[]⟩

def lookup (s : State κ α) (k : κ) :=
  probe (fun | .delta => s.delta k | .parent => s.parent k)

theorem layers (s : State κ α) (k : κ) :
    lookup s k = (s.delta k).orElse (fun _ => s.parent k) := by
  exact probeExact (fun | .delta => s.delta k | .parent => s.parent k)

def Covers (s : State κ α) (ds : List Nat) :=
  s.dirty = true ∨ ∀ d ∈ ds, d ∈ s.pending

def Valid (q : κ → Reply α) (s : State κ α) :=
  (s.tracking = true → s.dirty = false) ∧
  ∀ k v, lookup s k = some v → v = (q k).value ∧ Covers s (q k).needs

variable {s : State κ α} {q : κ → Reply α}

theorem initial (q : κ → Reply α) (b : Bool) : Valid q (empty b) := by
  simp [Valid,layers,empty]

def note (s : State κ α) (ds : List Nat) : State κ α :=
  if s.tracking then {s with pending := ds ++ s.pending}
  else {s with dirty := s.dirty || !ds.isEmpty}

theorem recorded (s : State κ α) (ds : List Nat) : Covers (note s ds) ds := by
  cases h : s.tracking <;> cases ds <;> simp [Covers,note,h]
  all_goals grind

theorem monotone {ds} (h : Covers s ds) (more : List Nat) : Covers (note s more) ds := by
  rcases h with dirty | h
  · left
    unfold note
    split <;> simp [dirty]
  · right
    intro d hd
    have prev := h d hd
    unfold note
    split <;> simp [prev]

theorem noteValid (ok : Valid q s) (ds : List Nat) : Valid q (note s ds) := by
  constructor
  · unfold note
    split
    · exact ok.1
    · simp_all
  · intro k v hit
    have old : lookup s k = some v := by
      unfold note at hit
      split at hit <;> exact hit
    exact ⟨(ok.2 k v old).1,monotone (ok.2 k v old).2 ds⟩

def mode (s : State κ α) (b : Bool) : State κ α :=
  if run reset {enabling := b,previous := s.tracking,missed := s.dirty}
  then {empty b with pending := s.pending}
  else {s with tracking := b}

theorem modeValid (ok : Valid q s) (b : Bool) : Valid q (mode s b) := by
  unfold mode
  split
  · simp [Valid,layers,empty]
  · rename_i h
    refine ⟨?_,ok.2⟩
    change b = true → s.dirty = false
    rw [resetExact] at h
    have prev := ok.1
    simp only at h
    grind

-- Freeze is permitted only with no unresolved requests. Inherited
-- answers can therefore contain a hidden dependency only when dirty.
def fork (s : State κ α) : State κ α :=
  ⟨fun _ => none,lookup s,false,s.dirty,[]⟩

theorem forkValid (ok : Valid q s) (i : Input)
    (gate : run freeze {i with demanded := !s.pending.isEmpty} = true) :
    Valid q (fork s) := by
  have nonePending : s.pending = [] := by
    simpa using (freezeExact _ |>.mp gate).2.2
  refine ⟨by simp [fork],?_⟩
  intro k v hit
  have old : lookup s k = some v := by simpa [layers,fork] using hit
  have hv := ok.2 k v old
  exact ⟨hv.1,by simpa [Covers,nonePending,fork] using hv.2⟩

theorem closed (ok : Valid q s) {k v} (hit : lookup s k = some v)
    (gate : run exportable {missed := s.dirty,demanded := !s.pending.isEmpty} = true) :
    v = (q k).value ∧ (q k).needs = [] := by
  have h := ok.2 k v hit
  obtain ⟨clean,idle⟩ := (exportExact _).mp gate
  have nonePending : s.pending = [] := by simpa using idle
  have c := h.2
  simp only at clean
  simp [Covers,clean,nonePending] at c
  exact ⟨h.1,List.eq_nil_iff_forall_not_mem.mpr c⟩

-- A retry can keep independently closed plans. Each entry must have
-- qualified at the time it was moved to the closed table. Other queries
-- may have encountered unresolved imports since then.
def Certified (q : κ → Reply α) (plans : κ → Option α) : Prop :=
  ∀ k v, plans k = some v → ∃ t, Valid q t ∧ lookup t k = some v ∧
    run exportable {missed := t.dirty,demanded := !t.pending.isEmpty} = true

def retry (s : State κ α) (plans : κ → Option α) : State κ α :=
  {empty true with delta := plans, pending := s.pending}

theorem retained {plans} (clean : Certified q plans) (later : State κ α) :
    Valid q (retry later plans) ∧ lookup (retry later plans) = plans := by
  have eq : lookup (retry later plans) = plans := by
    funext k
    rw [layers]
    change (plans k).orElse (fun _ => none) = plans k
    cases plans k <;> rfl
  refine ⟨⟨by simp [retry,empty],?_⟩,eq⟩
  intro k v hit
  rw [eq] at hit
  obtain ⟨_,valid,stored,gate⟩ := clean k v hit
  obtain ⟨value,noNeeds⟩ := closed valid stored gate
  exact ⟨value,Or.inr (by simp [noNeeds])⟩

variable [DecidableEq κ]

def put (s : State κ α) (k : κ) (v : α) : State κ α :=
  {s with delta := fun x => if x = k then some v else s.delta x}

theorem putValid (ok : Valid q s) (k : κ) (h : Covers s (q k).needs) :
    Valid q (put s k (q k).value) := by
  refine ⟨ok.1,?_⟩
  intro j v hit
  by_cases eq : j = k
  · subst j
    simp [layers,put] at hit
    subst v
    exact ⟨rfl,h⟩
  · exact ok.2 j v (by simpa [layers,put,eq] using hit)

def finish (s : State κ α) (k : κ) (v : Reply α) (uncut : Bool) :=
  let t := note s v.needs
  if run publish {complete := uncut, usable := true} then put t k v.value else t

theorem cutoff (ok : Valid q s) (k : κ) (v : Reply α) :
    Valid q (finish s k v false) ∧ lookup (finish s k v false) = lookup s := by
  have e : finish s k v false = note s v.needs := rfl
  rw [e]
  exact ⟨noteValid ok _,by unfold note; split <;> rfl⟩

def ask (q : κ → Reply α) (s : State κ α) (k : κ) : α × State κ α :=
  match lookup s k with
  | some v => (v,s)
  | none => ((q k).value,finish s k (q k) true)

theorem answer (ok : Valid q s) (k : κ) :
    (ask q s k).1 = (q k).value ∧ Valid q (ask q s k).2 ∧
    Covers (ask q s k).2 (q k).needs := by
  unfold ask
  split
  · rename_i v hit
    exact ⟨(ok.2 k v hit).1,ok,(ok.2 k v hit).2⟩
  · exact ⟨rfl,putValid (noteValid ok _) k (recorded _ _),recorded s (q k).needs⟩

theorem discovery (ok : Valid q s) (k : κ) :
    ∀ d ∈ (q k).needs, d ∈ (ask q (mode s true) k).2.pending := by
  have h := answer (modeValid ok true) k
  have on : (ask q (mode s true) k).2.tracking = true := by
    unfold ask
    split
    · unfold mode; split <;> rfl
    · change (note (mode s true) (q k).needs).tracking = true
      unfold note mode
      split <;> rfl
  exact h.2.2.resolve_left (by simp [h.2.1.1 on])

def batch (q : κ → Reply α) (s : State κ α) : List κ → List α × State κ α
  | [] => ([],s)
  | k::ks =>
    let a := ask q s k
    let rest := batch q a.2 ks
    (a.1::rest.1,rest.2)

theorem replay (ok : Valid q s) (ks : List κ) :
    (batch q s ks).1 = ks.map (fun k => (q k).value) ∧ Valid q (batch q s ks).2 := by
  induction ks generalizing s with
  | nil => exact ⟨rfl,ok⟩
  | cons k ks ih =>
    obtain ⟨val,valid,_⟩ := answer ok k
    have h := ih valid
    simp only [batch,List.map,val,h.1,h.2,and_self]


-- The syntax token represents immutable Arc identity, not a digest of a
-- filename. This theorem needs no assumption that a hash is collision free.
structure View where
  tree : Nat
  shared : Bool
  roots : List (String × String)
  support : String
  deriving DecidableEq

def compatible (a b : View) := run same {
  tree := decide (a.tree = b.tree), shared := decide (a.shared = b.shared)
  roots := decide (a.roots = b.roots), support := decide (a.support = b.support) }

theorem identity (a b : View) : compatible a b = true ↔ a = b := by
  cases a; cases b
  simp [compatible,sameExact]

def views : List View → List View → Bool
  | [],[] => true
  | a::as',b::bs => compatible a b && views as' bs
  | _,_ => false

theorem ordered (a b : List View) : views a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [views]
  | cons x xs ih => cases b <;> simp [views,identity,ih]

abbrev World := List View × List String
def resume (a b : World) (s : State κ α) :=
  if decide (a.2 = b.2) && views a.1 b.1 then {s with tracking := false}
  else empty false

omit [DecidableEq κ] in
theorem resumed (cold : World → κ → Reply α) (a b : World)
    (h : Valid (cold a) s) : Valid (cold b) (resume a b s) := by
  unfold resume
  split
  · rename_i eq
    have e : a = b := by
      simp only [Bool.and_eq_true,decide_eq_true_eq,ordered] at eq
      exact Prod.ext eq.2 eq.1
    subst b
    exact ⟨by simp,h.2⟩
  · exact initial _ _

-- Checked source batches must cover every identifier in the declared
-- order. A missing row is not evidence for an unresolved name.
abbrev Target := Option (Nat × Nat)
abbrev Trace := List (Nat × Target)
open ThorFrontResolve (Observation)
open ThorFrontParse (Packet)

def sites (obs : List Observation) : List Nat :=
  obs.zipIdx.filterMap fun (r,i) => if r.1 == "Ident" then some i else none

def schedule (obs : List Observation) :=
  let ids := sites obs
  ids ++ ids.reverse ++ (ids.zipIdx.filterMap fun (k,i) => if i % 2 == 0 then some k else none)

def oracle (obs : List Observation) (k : Nat) : Reply Target :=
  ⟨(obs[k]?.bind fun r => r.2.2.1), []⟩

def runSites (obs : List Observation) (cache : State Nat Target) (ks : List Nat) : Trace :=
  ks.zip (batch (oracle obs) cache ks).1

def validate (src : List Nat) (p : Packet) (obs : List Observation) (ks : List Nat) (out : Trace) :=
  ThorFrontParse.checks src p obs &&
  decide (ks = schedule obs) && decide (out = runSites obs (empty false) ks)

theorem sourceTrace {src p obs ks out} (ok : validate src p obs ks out = true) :
    ThorFrontParse.derive src = some p ∧
    ks = schedule (ThorFrontResolve.observe p.input) ∧
    out = ks.map (fun k => (k,(oracle (ThorFrontResolve.observe p.input) k).value)) := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨origin,_,direct⟩ := ThorFrontParse.origin ok.1.1
  refine ⟨origin,by rw [direct,ok.1.2],?_⟩
  rw [direct,ok.2,runSites,(replay (initial _ _) _).1]
  clear ok
  induction ks <;> simp_all

theorem arbitraryOrder {src p obs} (ok : ThorFrontParse.checks src p obs = true)
    {cache} (safe : Valid (oracle obs) cache) (ks : List Nat) :
    ∃ t, ThorFrontParse.derive src = some t ∧
      (batch (oracle obs) cache ks).1 =
        ks.map (fun k => (oracle (ThorFrontResolve.observe t.input) k).value) := by
  obtain ⟨origin,_,direct⟩ := ThorFrontParse.origin ok
  exact ⟨p,origin,by rw [direct,(replay safe ks).1]⟩

end ThorFrontCache
