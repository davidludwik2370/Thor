import P3GeneralAdmission
import P3WorkerLoans
import VetWorkers

/- A whole payload submission is one job with a loan for each actual
   backing. Keep the member routes until alias checks are complete.
   Split and explicit range loans continue to use Workers.Mode.part. -/
namespace Production.Standard.General.Source.WorkerFields
open PartC Lifetime Sequence.Fold.Incoming
set_option autoImplicit false

-- Workers use numeric identities. Any numbering of the generations
-- in this execution must identify exactly the equal allocation roots.
structure Keys where
  name : Ref → Nat
  exact : ∀ a b, name a = name b ↔ Production.origin a = Production.origin b

-- One possible enumeration. Field offsets do not enter the number.
def number (r : Ref) :=
  let n := r.object + r.generation
  n*n + r.object

theorem before {a b : Ref} (lt : a.object + a.generation < b.object + b.generation) :
    number a < number b := by
  have h := Nat.mul_le_mul lt lt
  simp only [Nat.succ_mul,Nat.mul_succ] at h
  simp only [number]
  omega

def numbered : Keys := ⟨number,by
  intro a b
  simp only [Production.origin,Ref.mk.injEq,and_true]
  constructor
  · intro same
    have eq : a.object + a.generation = b.object + b.generation := by
      rcases Nat.lt_trichotomy (a.object + a.generation) (b.object + b.generation) with l|e|r
      · exact (Nat.ne_of_lt (before l) same).elim
      · exact e
      · exact (Nat.ne_of_lt (before r) same.symm).elim
    simp [number,eq] at same
    omega
  · rintro ⟨a1,a2⟩
    simp [number,a1,a2]⟩

def root (k : Keys) (b : Backing) := k.name b.path.allocation.base

-- Use after Incoming.encoded and Incoming.located on the supported
-- record layout. One path per backed field. A nil header has no loan.
def fields (x : Parts) (bs : List Backing) :=
  (∀ b, b ∈ bs ↔ x.backing b) ∧
  (bs.map Backing.relative).Nodup ∧ ∀ b ∈ bs, x.slices b.relative

def allowed (h : Heap) (x : Parts) (m : VetWorkers.Access) (b : Backing) :=
  b.path.current h ∧ b.path.allocation.present h.shared ∧
    (m ≠ .share → x.grants b.relative = none ∧ b.path.allocation.mutable) ∧
    (m = .move → Vetting.legal h (.transfer b.path.allocation))

-- Turn the physical and lexical checks into facts for the existing
-- worker rule. Do not merge identical generations before it checks
-- whether two different members require exclusive access.
noncomputable def path (k : Keys) (h : Heap) (b : Backing) : VetWorkers.Path := by
  classical
  exact ⟨root k b,decide (b.path.current h ∧ b.path.allocation.present h.shared),
    decide (b.path.allocation.owns h.shared)⟩

def submit (k : Keys) (h : Heap) (x : Parts) (bs : List Backing)
    (m : VetWorkers.Access) (jobs : List VetWorkers.Job) :=
  fields x bs ∧ (∀ b ∈ bs, allowed h x m b) ∧
    VetWorkers.accepts m (bs.map (path k h)) jobs

variable {k : Keys} {h : Heap} {x : Parts} {bs : List Backing}
  {m : VetWorkers.Access} {jobs : List VetWorkers.Job}

theorem exact (k h x bs m jobs) :
    submit k h x bs m jobs ↔ fields x bs ∧
    (∀ b ∈ bs, allowed h x m b ∧ ∀ j ∈ jobs, j.origin = root k b →
      j.joined = false → j.writes = false ∧ m = .share) ∧
    (m = .share ∨ (bs.map (root k)).Nodup) := by
  classical
  rw [submit,VetWorkers.projection_exact,VetWorkers.ValidUse]
  simp only [List.map_map,List.forall_mem_map]
  change _ ∧ _ ∧ _ ∧ (m = .share ∨ (bs.map (root k)).Nodup) ↔ _
  constructor
  · rintro ⟨typed,ok,use,sep⟩
    exact ⟨typed,fun b mem => ⟨ok b mem,(use b mem).2.2⟩,sep⟩
  · rintro ⟨typed,ok,sep⟩
    refine ⟨typed,fun b mem => (ok b mem).1,?_,sep⟩
    intro b mem
    obtain ⟨⟨epoch,live,_,own⟩,other⟩ := ok b mem
    exact ⟨decide_eq_true ⟨epoch,live⟩,fun eq => decide_eq_true (own eq).1,other⟩

theorem distinct (ok : submit k h x bs m jobs) (exclusive : m ≠ .share) :
    bs.Pairwise (fun a b => Production.origin a.path.allocation.base ≠
      Production.origin b.path.allocation.base) := by
  have unique := ((exact ..).mp ok).2.2.resolve_left exclusive
  apply List.Pairwise.imp _ (List.pairwise_map.mp unique)
  exact fun diff same => diff ((k.exact _ _).mpr same)

theorem reserve (ok : submit k h x bs m jobs) (safe : VetWorkers.Safe jobs) (token : Nat) :
    VetWorkers.Safe (VetWorkers.loans token m (bs.map (path k h)) ++ jobs) :=
  VetWorkers.install_safe token safe ok.2.2

-- Group lifetime and field permissions are different. Even an inline
-- launch or a payload with no backing needs exactly one completion.
structure Group where
  serial : Nat
  pending : List (Nat × VetWorkers.Access)
  held : List VetWorkers.Job

def add (q : Group) (m : VetWorkers.Access) (ps : List VetWorkers.Path) : Group :=
  ⟨q.serial+1,(q.serial,m)::q.pending,VetWorkers.loans q.serial m ps ++ q.held⟩

def beginJob (k : Keys) (h : Heap) (x : Parts) (bs : List Backing)
    (m : VetWorkers.Access) (q : Group) (how : Workers.Launch) (out : Group) :=
  how ≠ .unavailable ∧ (∀ t ∈ q.pending, t.1 < q.serial) ∧
    (∀ j ∈ q.held, j.token < q.serial) ∧ submit k h x bs m q.held ∧
    out = add q m (bs.map (path k h))

-- Called at the matching synchronization event. The ordinary transfer
-- rule reissues each returned owner. No waiting operation reissues a view.
def complete (q : Group) (id : Nat) (take : Bool) : Option Group := do
  let some mode := q.pending.lookup id | none
  guard ((mode == .move) == take)
  return {q with
    pending := q.pending.filter (fun t => t.1 != id)
    held := VetWorkers.close q.held id}

theorem noLaunch (k h x bs m q out) :
    ¬beginJob k h x bs m q .unavailable out := fun ready => ready.1 rfl

theorem inline (k h x bs m q out) :
    beginJob k h x bs m q .inlineHere out ↔ beginJob k h x bs m q .remote out := by
  simp [beginJob]

theorem groupSafe {q how out}
    (ok : beginJob k h x bs m q how out) (safe : VetWorkers.Safe q.held) :
    VetWorkers.Safe out.held ∧ (∀ j ∈ out.held, j.token < out.serial) ∧
      (∀ t ∈ out.pending, t.1 < out.serial) := by
  obtain ⟨_,prior,held,issued,rfl⟩ := ok
  refine ⟨reserve issued safe _,?_,?_⟩
  · intro j member
    rcases List.mem_append.mp member with fresh|old
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp fresh
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (held _ old)
  · intro t member
    rcases List.mem_cons.mp member with rfl|old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (prior _ old)

theorem together {q id take after} (finished : complete q id take = some after) :
    VetWorkers.active id after.held = false ∧
    (∀ j ∈ q.held, j.token ≠ id → j ∈ after.held) ∧
    (∀ t, t ∈ after.pending ↔ t ∈ q.pending ∧ t.1 ≠ id) := by
  unfold complete at finished
  cases e : q.pending.lookup id <;> simp [e,guard] at finished
  split at finished <;> cases finished
  exact ⟨VetWorkers.close_all _ _, fun j mem other => VetWorkers.other_survives _ _ _ mem other,
    fun t => by simp⟩

end Production.Standard.General.Source.WorkerFields
