/-
One allocation generation at a time. A job names its origin even through
shallow copies. The checker supplies complete origin sets, body effects and
the actual join edges. The runtime supplies synchronization at these edges.
-/
import Std
namespace VetWorkers

def permitted (joined same writer incoming : Bool) : Bool :=
  joined || !same || (!writer && !incoming)

def callback (moves drains mutates shared : Bool) : Bool :=
  !moves && !drains && !(mutates && shared)

def delivered (listening sent conditional closed : Bool) : Bool :=
  listening && sent && !conditional && !closed

theorem exclude (w a : Bool) :
    permitted false true w a = true ↔ w = false ∧ a = false := by
  cases w <;> cases a <;> decide

theorem no_transfer (m d w s : Bool) :
    callback m d w s = true ↔ m = false ∧ d = false ∧ (s = true → w = false) := by
  cases m <;> cases d <;> cases w <;> cases s <;> decide

theorem ready (l s c j : Bool) :
    delivered l s c j = true ↔ l = true ∧ s = true ∧ c = false ∧ j = false := by
  cases l <;> cases s <;> cases c <;> cases j <;> decide

structure Job where
  token : Nat
  origin : Nat
  writes : Bool
  joined : Bool

def allows (r : Nat) (write : Bool) (jobs : List Job) :=
  jobs.all fun j => permitted j.joined (j.origin == r) j.writes write

-- Quantified over arbitrary sets of generations and outstanding jobs.
theorem all_readers (r : Nat) (write : Bool) (jobs : List Job) (j : Job)
    (mem : j ∈ jobs) (same : j.origin = r) (live : j.joined = false)
    (ok : allows r write jobs = true) : j.writes = false ∧ write = false := by
  have h := List.all_eq_true.mp ok j mem
  simp only [same, live, beq_self_eq_true] at h
  exact (exclude _ _).mp h

def close (jobs : List Job) (token : Nat) :=
  jobs.map (fun j => if j.token == token then {j with joined := true} else j)

theorem other_survives (jobs : List Job) (t : Nat) (j : Job)
    (mem : j ∈ jobs) (other : j.token ≠ t) : j ∈ close jobs t := by
  exact List.mem_map.mpr ⟨j, mem, by simp [other]⟩

-- A new submission must be compatible with the entire pending set.
-- Closing any ticket may remove conflicts but cannot introduce one.
def Compatible (a b : Job) : Prop :=
  a.joined = true ∨ b.joined = true ∨ a.origin ≠ b.origin ∨
    (a.writes = false ∧ b.writes = false)

def Safe (jobs : List Job) := jobs.Pairwise Compatible

theorem start_safe {jobs : List Job} (a : Job) (old : Safe jobs)
    (ok : allows a.origin a.writes jobs = true) : Safe (a :: jobs) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,old⟩
  intro b mem
  by_cases eq : a.origin = b.origin
  · cases live : b.joined with
    | true => exact Or.inr (Or.inl live)
    | false =>
      obtain ⟨br,ar⟩ := all_readers _ _ _ b mem eq.symm live ok
      exact Or.inr (Or.inr (Or.inr ⟨ar,br⟩))
  · exact Or.inr (Or.inr (Or.inl eq))

theorem close_safe {jobs : List Job} (t : Nat) (ok : Safe jobs) : Safe (close jobs t) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ ok
  intro a b h
  split <;> split <;> simp_all [Compatible]

-- Both halves of a validated cut are contained in the original allocation
-- and map to distinct indices, including the empty-endpoint cases.
theorem split_disjoint (n cut i j : Nat) (ok : cut ≤ n)
    (lhs : i < cut) (rhs : j < n-cut) :
    i < n ∧ cut+j < n ∧ i ≠ cut+j := by omega

-- A move or channel handoff retires all old aliases. The allocation need
-- not move physically. Its authority has a new generation on return.
inductive Phase where | caller | waiting | worker | finished
  deriving DecidableEq
inductive Handoff : Phase → Nat → Phase → Nat → Prop
  | arm (g) : Handoff .caller g .waiting g
  | send (g) : Handoff .waiting g .worker (g+1)
  | spawn (g) : Handoff .caller g .worker (g+1)
  | join (g) : Handoff .worker g .finished (g+1)

theorem retire (p : Phase) (g k : Nat) (h : Handoff p g .worker k) :
    g < k := by cases h <;> omega
theorem join_once (g k : Nat) (p : Phase) :
    ¬ Handoff .finished g p k := by intro h; cases h
theorem no_early_join (g k : Nat) :
    ¬ Handoff .waiting g .finished k := by intro h; cases h

-- Model a single synchronized cell at the linearization points of its
-- reference-count and lock operations. A pin keeps the node allocated but
-- cannot be upgraded once the last strong reference closes.
structure Cell where
  strong : Nat
  weak : Nat
  readers : Nat
  writers : Nat

def Exclusive (c : Cell) : Prop :=
  c.writers ≤ 1 ∧ (c.writers > 0 → c.readers = 0)
def Unused (c : Cell) : Prop := c.strong + c.weak + c.readers + c.writers = 0

inductive Step : Cell → Cell → Prop
  | retain (c) : c.strong > 0 → Step c {c with strong := c.strong+1}
  | release (c) : c.strong > 0 → Step c {c with strong := c.strong-1}
  | weak (c) : c.strong > 0 → Step c {c with weak := c.weak+1}
  | unweak (c) : c.weak > 0 → Step c {c with weak := c.weak-1}
  | read (c) : c.strong > 0 → c.writers = 0 → Step c {c with readers := c.readers+1}
  | write (c) : c.strong > 0 → c.writers+c.readers = 0 → Step c {c with writers := 1}
  | unread (c) : c.readers > 0 → Step c {c with readers := c.readers-1}
  | unwrite (c) : c.writers = 1 → Step c {c with writers := 0}

inductive History : Cell → Cell → Prop
  | start (c) : History c c
  | next {a b c} : History a b → Step b c → History a c

theorem preserves {a b} (h : History a b) (e : Exclusive a) : Exclusive b := by
  induction h with
  | start => exact e
  | next _ s ih =>
    cases s <;> simp_all [Exclusive] <;> omega

theorem no_revival {a b} (h : History a b) (e : a.strong = 0) : b.strong = 0 := by
  induction h with
  | start => exact e
  | next _ s ih =>
    cases s <;> simp_all <;> omega

theorem final_release {a b} (h : Step a b) : ¬ Unused a := by
  cases h <;> unfold Unused <;> omega

-- A sequentially consistent sequence of fetch-add operations, with
-- mathematical results interpreted modulo the target word size.
def adds (m : Nat) (n : Nat) (xs : List Nat) :=
  xs.foldl (fun x y => (x+y)%m) (n%m)

theorem accumulated (m n : Nat) (xs : List Nat) : adds m n xs = (n+xs.sum)%m := by
  induction xs generalizing n with
  | nil => simp [adds]
  | cons y ys ih =>
    simp only [adds,List.foldl_cons,List.sum_cons,Nat.mod_add_mod,← Nat.add_assoc]
    exact ih (n+y)

-- A flattened record carries one authority for each storage leaf.
-- A shared read can repeat a root. Moving or writing requires uniqueness.
structure Leaf where
  root : Nat
  live : Bool
  owner : Bool
  immutableAccess : Bool
  exclusiveAccess : Bool

inductive Access where | share | write | move deriving DecidableEq

def eligible (a : Access) (l : Leaf) : Bool :=
  l.live && match a with
  | .share => l.immutableAccess
  | .write => l.exclusiveAccess
  | .move => l.owner && l.exclusiveAccess

def submit (a : Access) (xs : List Leaf) : Prop :=
  xs.all (eligible a) = true ∧ (a = .share ∨ (xs.map Leaf.root).Nodup)

theorem recursive_send {xs : List Leaf} (ok : submit .move xs) (x : Leaf) (mem : x ∈ xs) :
    x.live = true ∧ x.owner = true ∧ x.exclusiveAccess = true := by
  have h := List.all_eq_true.mp ok.1 x mem
  simpa [eligible, and_assoc] using h

theorem recursive_sync {xs : List Leaf} (ok : submit .share xs) (x : Leaf) (mem : x ∈ xs) :
    x.live = true ∧ x.immutableAccess = true := by
  have h := List.all_eq_true.mp ok.1 x mem
  simpa [eligible] using h

theorem unique_fields {a : Access} {xs ys : List Leaf} (ok : submit a (xs ++ ys))
    (e : a ≠ .share) (x : Nat) (hx : x ∈ xs.map Leaf.root) :
    x ∉ ys.map Leaf.root := by
  have h := ok.2.resolve_left e
  rw [List.map_append] at h
  exact fun hy => (List.nodup_append.mp h).2.2 x hx x hy rfl
-- Each deep clone obtains a distinct allocation generation. The snapshot set
-- owns its generations independently of the current value under the lock.
structure Store where
  payload : Nat
  copies : List Nat

def Separate (s : Store) := (s.payload :: s.copies).Nodup

inductive Change : Store → Store → Prop
  | snapshot (s : Store) (i : Nat) : i ∉ s.payload :: s.copies →
      Change s {s with copies := i :: s.copies}
  | replace (s : Store) (i : Nat) : i ∉ s.payload :: s.copies →
      Change s {s with payload := i}
  | release (s : Store) (i : Nat) : i ∈ s.copies →
      Change s {s with copies := s.copies.erase i}

theorem copy_separation {s t} (h : Change s t) (ok : Separate s) : Separate t := by
  cases h with
  | snapshot i fresh =>
    simp [Separate] at *
    exact ⟨⟨Ne.symm fresh.1,ok.1⟩, fresh.2,ok.2⟩
  | replace i fresh =>
    simp [Separate] at *
    exact ⟨fresh.2,ok.2⟩
  | release i mem =>
    have p := List.nodup_cons.mp ok
    exact List.nodup_cons.mpr ⟨fun h => p.1 (List.mem_of_mem_erase h),p.2.erase _⟩

theorem snapshot_release_once (s : Store) (ok : Separate s) (i : Nat) :
    i ∉ s.copies.erase i := by
  exact (List.nodup_cons.mp ok).2.not_mem_erase

theorem active_guard_pins {a b : Cell} (h : History a b) (e : Exclusive a)
    (w : b.writers > 0) : ¬Unused b ∧ b.readers = 0 := by
  exact ⟨by unfold Unused; omega, (preserves h e).2 w⟩

-- The runtime advances a cursor by q elements and one extra for the
-- first r chunks. Prove coverage and disjointness for any positive count.
def cursor (q r i : Nat) := i*q + min i r

theorem partition_end (n count : Nat) (p : 0 < count) :
    cursor (n/count) (n%count) count = n := by
  have h := Nat.mod_lt n p
  rw [cursor, Nat.min_eq_right (Nat.le_of_lt h), Nat.add_comm]
  exact Nat.mod_add_div n count

theorem partition_step (q r i : Nat) :
    cursor q r (i+1) = cursor q r i + q + (if i<r then 1 else 0) := by
  simp only [cursor, Nat.add_mul, Nat.one_mul]
  split <;> omega

theorem partition_disjoint (q r i j a b : Nat) (lt : i<j)
    (left : a < cursor q r (i+1)) (right : cursor q r j ≤ b) : a<b := by
  have h := Nat.mul_le_mul_right q (show i+1≤j by omega)
  unfold cursor at *
  omega

-- Each index in the input has one responsible lane. Do not assume that
-- the number of elements divides evenly or that every lane is nonempty.
def InLane (q r lane x : Nat) : Prop :=
  cursor q r lane ≤ x ∧ x < cursor q r (lane+1)

theorem unique_lane {q r i j x} (hi : InLane q r i x) (hj : InLane q r j x) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim ((Nat.lt_irrefl x) (partition_disjoint q r i j x x lt hi.2 hj.1))
  · exact eq
  · exact False.elim ((Nat.lt_irrefl x) (partition_disjoint q r j i x x gt hj.2 hi.1))

theorem partition_covers (n count x : Nat) (p : 0 < count) (inside : x<n) :
    ∃ i, i<count ∧ InLane (n/count) (n%count) i x := by
  suffices ∀ k, x < cursor (n/count) (n%count) k →
      ∃ i, i<k ∧ InLane (n/count) (n%count) i x from
    this count (by rw [partition_end n count p]; exact inside)
  intro k
  induction k with
  | zero => simp [cursor]
  | succ k ih =>
    intro high
    by_cases h : x < cursor (n/count) (n%count) k
    · obtain ⟨i, lt, valid⟩ := ih h
      exact ⟨i, by omega, valid⟩
    · exact ⟨k, by omega, Nat.le_of_not_lt h, high⟩

-- Model a trace of writes to a private array. Under the disjoint-slice
-- contract, observing one index can ignore every other lane's writes.
structure Update where
  lane : Nat
  index : Nat
  value : Nat

def observe (x : Nat) (initial : Nat) (writes : List Update) :=
  writes.foldl (fun old u => if u.index == x then u.value else old) initial

theorem local_view {q r k x} (own : InLane q r k x) (writes : List Update)
    (valid : ∀ u ∈ writes, InLane q r u.lane u.index) (initial : Nat) :
    observe x initial writes = observe x initial (writes.filter fun u => u.lane == k) := by
  induction writes generalizing initial with
  | nil => rfl
  | cons u us ih =>
    have step := valid u (by simp)
    have next := ih (fun v h => valid v (by simp [h]))
    by_cases same : u.lane = k
    · simp only [List.filter_cons, same, beq_self_eq_true, ite_true]
      exact next _
    · have diff : u.index ≠ x := by
        intro eq
        rw [eq] at step
        exact same (unique_lane step own)
      simpa [observe, same, diff] using next initial

theorem partition_order_independent {q r k x} (own : InLane q r k x)
    (s t : List Update) (left : ∀ u ∈ s, InLane q r u.lane u.index)
    (right : ∀ u ∈ t, InLane q r u.lane u.index)
    (order : s.filter (fun u => u.lane == k) = t.filter (fun u => u.lane == k))
    (initial : Nat) : observe x initial s = observe x initial t := by
  rw [local_view own s left, local_view own t right, order]

theorem subrange_exclusive (a b c d i : Nat)
    (ok : a=b ∨ c=d ∨ b≤c ∨ d≤a) (inside : a≤i ∧ i<b) : ¬(c≤i ∧ i<d) := by
  omega

-- Every inner job must close before its enclosing borrow is returned.
theorem scoped_restoration (js : List Job) (closed : ∀ j ∈ js, j.joined = true)
    (r : Nat) (w : Bool) : allows r w js = true := by
  apply List.all_eq_true.mpr
  intro j mem
  simp [permitted,closed j mem]

-- The single consumer owns the ring. Producer completion order may
-- vary, but only the head can be taken and only after joining that job.
def queueOK (offer take full empty : Bool) : Bool :=
  if offer then !take && !full else if take then !empty else empty

theorem enqueue_room (xs : List Nat) (n t : Nat)
    (ok : queueOK true false (decide (n≤xs.length)) xs.isEmpty = true) :
    (xs ++ [t]).length ≤ n := by
  simp [queueOK] at ok
  simp; omega

theorem enqueue_distinct (xs : List Nat) (t : Nat) (ok : xs.Nodup) (fresh : t ∉ xs) :
    (xs ++ [t]).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨ok, by simp, fun a mem b singleton eq => by
    simp at singleton
    exact fresh ((eq.trans singleton) ▸ mem)⟩

theorem dequeue_once (t : Nat) (xs : List Nat) (ok : (t::xs).Nodup) :
    t ∉ xs ∧ xs.Nodup := List.nodup_cons.mp ok

theorem no_empty_receive (xs : List Nat) (full : Bool)
    (ok : queueOK false true full xs.isEmpty = true) : ∃ t ts, xs = t::ts := by
  cases xs <;> simp_all [queueOK]

theorem close_empty (xs : List Nat) (full : Bool)
    (ok : queueOK false false full xs.isEmpty = true) : xs = [] := by
  cases xs <;> simp_all [queueOK]

def cancelOK (matched listening sent retired : Bool) : Bool :=
  matched && listening && !sent && !retired

theorem cancel_excludes_delivery (m l s j : Bool)
    (ok : cancelOK m l s j = true) : delivered l s false j = false := by
  simp [cancelOK] at ok
  simp [delivered,ok.1.2]

-- A single atomic transition is linearized by the native sequentially
-- consistent operation. Fetch returns the *previous* value.
def fetch (f : Nat → Nat) (v : Nat) := (v, f v)
def cas (expected desired old : Nat) :=
  if expected = old then (true,desired) else (false,old)

theorem fetch_order (f g : Nat → Nat) (x : Nat) :
    (fetch f x).1 = x ∧ fetch g (fetch f x).2 = (f x,g (f x)) := by
  exact ⟨rfl,rfl⟩

theorem atomic_conditional (expected desired old : Nat) :
    ((cas expected desired old).1 = true ↔ old = expected) ∧
    (cas expected desired old).2 = if old = expected then desired else old := by
  by_cases h : expected = old <;> simp [cas,h,eq_comm]

-- The evaluator establishes the order comparisons. The Boolean admission
-- decision below is compiled into the same table used by the checker.
def apart (emptyLeft emptyRight before after : Bool) : Bool :=
  emptyLeft || emptyRight || before || after

theorem range_table (a b c d i : Nat)
    (ok : apart (decide (a=b)) (decide (c=d)) (decide (b≤c)) (decide (d≤a)) = true)
    (inside : a≤i ∧ i<b) : ¬(c≤i ∧ i<d) := by
  apply subrange_exclusive a b c d i _ inside
  simp [apart] at ok
  omega

-- A queue state is an ordered list of unique job generations. The
-- admission table preserves capacity and unique ownership for any history.
inductive QueueStep (cap : Nat) : List Nat → List Nat → Prop
  | submit (xs : List Nat) (t : Nat) :
      queueOK true false (decide (cap≤xs.length)) xs.isEmpty = true →
      t ∉ xs → QueueStep cap xs (xs ++ [t])
  | receive (t : Nat) (xs : List Nat) : QueueStep cap (t::xs) xs

inductive Reachable (cap : Nat) : List Nat → Prop
  | empty : Reachable cap []
  | step {xs ys} : Reachable cap xs → QueueStep cap xs ys → Reachable cap ys

theorem queue_invariant {cap xs} (h : Reachable cap xs) :
    xs.Nodup ∧ xs.length ≤ cap := by
  induction h with
  | empty => simp
  | step _ op ih =>
    cases op with
    | submit _ t ok fresh => exact ⟨enqueue_distinct _ t ih.1 fresh,enqueue_room _ cap t ok⟩
    | receive t _ =>
      exact ⟨(dequeue_once t _ ih.1).2,Nat.le_trans (by simp) ih.2⟩

-- Replay real aggregate submissions with the same authority predicate.
def granted (mode : Access) (xs : List Leaf) : Bool :=
  xs.all (eligible mode) && (mode == .share || decide (xs.map Leaf.root).Nodup)

theorem replay_authority (mode : Access) (xs : List Leaf) :
    granted mode xs = true ↔ submit mode xs := by
  simp [granted,submit]

-- A refusal needs a reason. Waiting can resolve a permission conflict,
-- but it cannot revive an expired owner or turn a view into an owner.
inductive Reason where
  | accepted | expired | view | repeated | conflict
  deriving DecidableEq

def explain (m : Access) (xs : List Leaf) : Reason :=
  if !xs.all Leaf.live then .expired
  else if m == .move && !xs.all Leaf.owner then .view
  else if m != .share && !decide (xs.map Leaf.root).Nodup then .repeated
  else if !xs.all (eligible m) then .conflict
  else .accepted

theorem explanation_exact (m : Access) (xs : List Leaf) :
    explain m xs = .accepted ↔ submit m xs := by
  constructor
  · intro ok
    unfold explain at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp [submit] at *
    grind
  · intro ok
    have live : xs.all Leaf.live = true := by
      apply List.all_eq_true.mpr
      intro l mem
      have h := List.all_eq_true.mp ok.1 l mem
      simp only [eligible, Bool.and_eq_true] at h
      exact h.1
    have whole : m = .move → xs.all Leaf.owner = true := by
      rintro rfl
      exact List.all_eq_true.mpr fun l mem => (recursive_send ok l mem).2.1
    obtain ⟨good,shared|unique⟩ := ok
    · simp [explain,live,shared,shared ▸ good]
    · cases m <;> simp_all [explain] <;> grind

theorem expired_exact (m : Access) (xs : List Leaf) :
    explain m xs = .expired ↔ ∃ l ∈ xs, l.live = false := by
  by_cases e : ∃ l ∈ xs, l.live = false
  · simp [explain, e]
  · simp [explain, e]
    split
    · decide
    split
    · decide
    split <;> decide

theorem view_requires_nonowner (m : Access) (xs : List Leaf)
    (h : explain m xs = .view) :
    m = .move ∧ (∀ l ∈ xs, l.live = true) ∧ ∃ l ∈ xs, l.owner = false := by
  unfold explain at h
  repeat' split at h
  all_goals simp_all

theorem repeated_requires_alias (m : Access) (xs : List Leaf)
    (h : explain m xs = .repeated) :
    m ≠ .share ∧ ¬(xs.map Leaf.root).Nodup := by
  unfold explain at h
  repeat' split at h
  all_goals simp_all

theorem conflict_requires_live (m : Access) (xs : List Leaf)
    (h : explain m xs = .conflict) :
    (∀ l ∈ xs, l.live = true) ∧ (m = .move → ∀ l ∈ xs, l.owner = true) ∧
    (m = .share ∨ (xs.map Leaf.root).Nodup) ∧
    ∃ l ∈ xs, (if m = .share then l.immutableAccess else l.exclusiveAccess) = false := by
  unfold explain at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases m <;> simp [eligible] at * <;> grind

def reasonName : Reason → String
  | .accepted => "accepted"
  | .expired => "expired"
  | .view => "view"
  | .repeated => "repeated"
  | .conflict => "conflict"

-- Project permissions from allocation identity and pending jobs. Two
-- different paths through a record may name the same generation.
structure Path where
  root : Nat
  live : Bool
  owner : Bool

def project (jobs : List Job) (p : Path) : Leaf :=
  ⟨p.root, p.live, p.owner, allows p.root false jobs, allows p.root true jobs⟩

def accepts (mode : Access) (paths : List Path) (jobs : List Job) : Bool :=
  granted mode (paths.map (project jobs))

-- An independent specification quantifies over every path and every
-- outstanding job. It does not use the executable Boolean permission table.
def ValidUse (mode : Access) (paths : List Path) (jobs : List Job) : Prop :=
  (∀ p ∈ paths, p.live = true ∧ (mode = .move → p.owner = true) ∧
    ∀ j ∈ jobs, j.origin = p.root → j.joined = false → j.writes = false ∧ mode = .share) ∧
  (mode = .share ∨ (paths.map Path.root).Nodup)

theorem allows_iff (r : Nat) (write : Bool) (js : List Job) :
    allows r write js = true ↔
      ∀ j ∈ js, j.origin = r → j.joined = false → j.writes = false ∧ write = false := by
  refine ⟨fun ok j mem same live => all_readers r write js j mem same live ok, ?_⟩
  intro h
  apply List.all_eq_true.mpr
  intro j mem
  by_cases same : j.origin = r
  · cases live : j.joined with
    | true => simp [permitted]
    | false => simp [permitted, (h j mem same live).1, (h j mem same live).2]
  · simp [permitted, same]

theorem projection_exact (m : Access) (ps : List Path) (js : List Job) :
    accepts m ps js = true ↔ ValidUse m ps js := by
  rw [accepts, replay_authority]
  have roots : (ps.map (project js)).map Leaf.root = ps.map Path.root := by
    rw [List.map_map]
    rfl
  unfold submit
  rw [roots]
  cases m <;> simp [ValidUse, List.all_eq_true, eligible, project, allows_iff]

-- A record loan installs *one* ticket, even when it covers many fields.
-- Closing via a copy consumes the same ticket. This is a model of read
-- and write loans on whole roots; ranged loans use the interval proof.
def loans (t : Nat) (m : Access) (ps : List Path) : List Job :=
  ps.map fun p => ⟨t, p.root, m != .share, false⟩

theorem install_safe {m : Access} {ps : List Path} {js : List Job} (t : Nat)
    (old : Safe js) (ok : accepts m ps js = true) :
    Safe (loans t m ps ++ js) := by
  obtain ⟨all,roots⟩ := (projection_exact ..).mp ok
  refine List.pairwise_append.mpr ⟨?_, old, ?_⟩
  · unfold loans
    apply List.pairwise_map.mpr
    rcases roots with h|distinct
    · apply List.pairwise_of_forall
      intros
      simp [Compatible,h]
    · exact List.Pairwise.imp (fun h => Or.inr (Or.inr (Or.inl h)))
        (List.pairwise_map.mp distinct)
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    by_cases same : b.origin = p.root
    · cases current : b.joined with
      | true => exact Or.inr (Or.inl current)
      | false =>
        obtain ⟨br,mr⟩ := (all p hp).2.2 b hb same current
        simp [Compatible,br,mr]
    · exact Or.inr (Or.inr (Or.inl (Ne.symm same)))

def active (t : Nat) (js : List Job) : Bool :=
  js.any fun j => j.token == t && !j.joined

theorem wait_exact (js : List Job) (t : Nat) :
    active t js = true ↔ ∃ j ∈ js, j.token = t ∧ j.joined = false := by
  simp [active]

theorem close_all (js : List Job) (t : Nat) :
    active t (close js t) = false := by
  simp [active,close,List.any_eq_false]
  intro j _
  split <;> simp_all

-- Freshness is global over this history, not just outstanding tickets.
-- This also excludes a future launch reviving an old shallow copy.
inductive LoanStep : List Job → List Job → Prop
  | launch (js : List Job) (t : Nat) (m : Access) (ps : List Path) :
      (∀ j ∈ js, j.token ≠ t) → m ≠ .move → ps ≠ [] → accepts m ps js →
      LoanStep js (loans t m ps ++ js)
  | wait (js : List Job) (t : Nat) : active t js → LoanStep js (close js t)

inductive LoanTrace : List Job → List Job → Prop
  | start (js) : LoanTrace js js
  | next {a b c} : LoanTrace a b → LoanStep b c → LoanTrace a c

theorem loans_preserved {js ks} (h : LoanTrace js ks) (old : Safe js) : Safe ks := by
  induction h with
  | start => exact old
  | next _ step ih =>
    cases step with
    | launch t _ _ _ _ _ ok => exact install_safe t ih ok
    | wait t _ => exact close_safe t ih

def Retired (t : Nat) (js : List Job) :=
  (∃ j ∈ js, j.token = t) ∧ active t js = false

theorem retire_ticket {js t} (ok : active t js = true) : Retired t (close js t) := by
  obtain ⟨j,mem,same,_⟩ := (wait_exact ..).mp ok
  exact ⟨⟨{j with joined := true},List.mem_map.mpr ⟨j,mem,by simp [same]⟩,same⟩,close_all ..⟩

theorem ticket_stays_closed {js ks t} (ret : Retired t js) (h : LoanTrace js ks) :
    Retired t ks := by
  induction h with
  | start => exact ret
  | next _ step ih =>
    obtain ⟨⟨j,mem,token⟩,off⟩ := ih
    cases step with
    | launch u _ _ fresh _ _ _ =>
      have ne := fresh j mem
      rw [token] at ne
      refine ⟨⟨j,List.mem_append_right _ mem,token⟩,?_⟩
      simp [active,loans, Ne.symm ne] at off ⊢
      exact off
    | wait u _ =>
      refine ⟨⟨_,List.mem_map.mpr ⟨j,mem,rfl⟩,by split <;> exact token⟩,?_⟩
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨x, hx, same, live⟩ := (wait_exact ..).mp bad
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split at live
      · contradiction
      · split at same
        · contradiction
        · exact Bool.eq_false_iff.mp off ((wait_exact ..).mpr ⟨y,hy,same,live⟩)

-- The scheduler may complete any pending producer. Completion never
-- changes the order or membership of the queue. Receiving must consume
-- exactly the oldest token, once it is ready.
structure Stream where
  submitted : List Nat
  pending : List Nat
  ready : List Nat
  received : List Nat

inductive Event (cap : Nat) : Stream → Stream → Prop
  | launch (s : Stream) (t : Nat) : t ∉ s.submitted → s.pending.length < cap →
      Event cap s {s with submitted := s.submitted ++ [t], pending := s.pending ++ [t]}
  | finish (s : Stream) (t : Nat) : t ∈ s.pending → t ∉ s.ready →
      Event cap s {s with ready := t::s.ready}
  | take (s : Stream) (t : Nat) (ts : List Nat) : s.pending = t::ts → t ∈ s.ready →
      Event cap s {s with pending := ts, ready := s.ready.erase t, received := s.received ++ [t]}

inductive Scheduled (cap : Nat) : Stream → Prop
  | start : Scheduled cap ⟨[],[],[],[]⟩
  | next {s s'} : Scheduled cap s → Event cap s s' → Scheduled cap s'

def Ordered (cap : Nat) (s : Stream) :=
  s.submitted = s.received ++ s.pending ∧ s.submitted.Nodup ∧
    s.pending.length ≤ cap ∧ s.ready.Nodup ∧ ∀ t ∈ s.ready, t ∈ s.pending

theorem schedule_safe {cap s} (h : Scheduled cap s) : Ordered cap s := by
  induction h with
  | start => simp [Ordered]
  | next _ ev ih =>
    obtain ⟨ord, unique, bound, once, pending⟩ := ih
    cases ev with
    | launch t fresh room =>
      refine ⟨?_,enqueue_distinct _ _ unique fresh,?_,once,?_⟩
      · simp [ord]
      · simpa using Nat.succ_le_of_lt room
      · intro u mem
        exact List.mem_append_left _ (pending u mem)
    | finish t mem fresh =>
      refine ⟨ord,unique,bound,List.nodup_cons.mpr ⟨fresh,once⟩,?_⟩
      intro u inReady
      rcases List.mem_cons.mp inReady with eq|prev
      · exact eq.symm ▸ mem
      · exact pending u prev
    | take t ts head _ =>
      refine ⟨?_, unique, ?_, once.erase t, ?_⟩
      · simp [ord,head]
      · rw [head] at bound
        exact Nat.le_trans (by simp) bound
      · intro u mem
        have old := pending u (List.mem_of_mem_erase mem)
        rw [head] at old
        exact (List.mem_cons.mp old).resolve_left (fun e => once.not_mem_erase (e ▸ mem))

theorem completed_fifo {cap s} (h : Scheduled cap s) (done : s.pending = []) :
    s.submitted = s.received ∧ s.received.Nodup ∧ s.ready = [] := by
  obtain ⟨ord, unique, _, _, pending⟩ := schedule_safe h
  simp only [done, List.append_nil] at ord
  refine ⟨ord, ord ▸ unique, ?_⟩
  cases eq : s.ready with
  | nil => rfl
  | cons t ts =>
    have bad := pending t (by simp [eq])
    simp [done] at bad

def examples : IO Unit := do
  for (name,mode) in [("read", Access.share), ("write",.write), ("spawn",.move)] do
    for repeatRoot in [false,true] do
      for view in [false,true] do
        for stale in [false,true] do
          let left : Leaf := ⟨0,!stale,!view,true,true⟩
          let right : Leaf := ⟨if repeatRoot then 0 else 1,!(repeatRoot && stale),true,true,true⟩
          let why := reasonName (explain mode [left,right])
          IO.println s!"{name} {repeatRoot} {view} {stale} {granted mode [left,right]}:{why}"
  for a in [:4] do
    for b in [:4] do
      let ok := apart false false (decide (a+2≤b)) (decide (b+2≤a))
      IO.println s!"range {a} {b} {ok}"
  -- Distinguish all origins (including the unobserved right field) by
  -- probing the record with a conflicting or independent outstanding job.
  for (op,m) in [("read",Access.share), ("write",.write), ("spawn",.move),
                  ("send",.move), ("submit",.move)] do
    for i in [:3] do
      for write in [false,true] do
        for joined in [false,true] do
          let ps : List Path := [⟨0,true,true⟩,⟨1,true,true⟩]
          let js : List Job := [⟨10,i,write,joined⟩]
          let why := reasonName (explain m (ps.map (project js)))
          IO.println s!"project {op} {i} {write} {joined} {accepts m ps js}:{why}"
  -- Test summary extraction across a helper call and a nested job.
  for share in [false,true] do
    for mutates in [false,true] do
      for nested in [false,true] do
        for right in [false,true] do
          let ok := callback false false mutates share
          IO.println s!"action {share} {mutates} {nested} {right} {ok}"
  -- A shallow ticket copy names the whole two-root job. A fresh job in
  -- between the waits must not make a second wait through the copy legal.
  for writing in [false,true] do
    for root in [:2] do
      for early in [false,true] do
        for again in [false,true] do
          for parentWrite in [false,true] do
            let mode := if writing then Access.write else .share
            let ps : List Path := [⟨0,true,true⟩,⟨1,true,true⟩]
            let js := loans 0 mode ps
            let js := if early then close js 0 else js
            let js := (loans 1 .share [⟨2,true,true⟩]) ++ js
            let ok := !again || active 0 js
            let js := if again then close js 0 else js
            let result := ok && allows root parentWrite js
            IO.println s!"ticket {writing} {root} {early} {again} {parentWrite} {result}"
  -- One join restores just its own roots, regardless of launch order.
  for same in [false,true] do
    for first in [false,true] do
      for last in [false,true] do
        for write in [false,true] do
          let js : List Job := [⟨0,0,false,false⟩,⟨1,if same then 0 else 1,false,false⟩]
          let js := if first then close js 0 else js
          let js := if last then close js 1 else js
          IO.println s!"parent {same} {first} {last} {write} {allows 0 write js}"

def emit (args : List String) : IO Unit := do
  if args == ["--workers"] then
    examples
    return
  IO.println "// Generated by tools/check_vet_proof.py --write from VetWorkers.lean. Do not edit."
  for (name, rule) in [("permitted",permitted), ("callback",callback), ("delivered",delivered),
      ("queue_ok",queueOK), ("cancel_ok",cancelOK), ("apart",apart)] do
    IO.println s!"pub(super) fn {name}(a: bool, b: bool, c: bool, d: bool) -> bool \{"
    IO.println "    match (a, b, c, d) {"
    for a in [false,true] do
      for b in [false,true] do
        for c in [false,true] do
          for d in [false,true] do
            IO.println s!"        ({a}, {b}, {c}, {d}) => {rule a b c d},"
    IO.println "    }\n}"

end VetWorkers
