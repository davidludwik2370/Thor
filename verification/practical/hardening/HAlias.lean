import HGrowth

namespace Practical.Hardening.Alias
open Practical.Hardening Practical.Hardening.Projection Practical.Hardening.Growth
open Practical.Hardening.Control
set_option autoImplicit false

-- Separation is required only for the generations actually traversed.
-- Repeated subtrees and cyclic structures along finite routes are allowed.
def Apart (b : Buffer) (v : View) :=
  v.gen < b.heap.state.next ∧ v.gen ≠ (head b).gen

def Detached (b : Buffer) : View → List Nat → Prop
  | v, [] => Apart b v
  | v, i::is => Apart b v ∧
      ∀ w, b.heap.cell v.gen (v.start+i) = some w → Detached b w is

theorem independent {b v} (away : Apart b v) (r : Request) (c : Choice) :
    (grow b r c).heap.state.live v.gen = b.heap.state.live v.gen ∧
    ∀ i, (grow b r c).heap.cell v.gen i = b.heap.cell v.gen i := by
  have fresh := Nat.ne_of_lt away.1
  have other := away.2
  constructor
  · unfold head at other
    by_cases moved : outcome b r c = .move <;>
      simp [grow,moved,Storage.step,Storage.allocate,Storage.release,fresh,other]
  · have off : v.gen ≠ (head (grow b r c)).gen := by
      rw [owner]
      split <;> assumption
    intro i
    exact ite_eq_right off

theorem shared {b v is} (away : Detached b v is) (r : Request) (c : Choice) :
    SameOn b.heap (grow b r c).heap v is := by
  induction is generalizing v with
  | nil => exact (independent away r c).1
  | cons i rest ih =>
    simp only [Detached] at away
    have eq := independent away.1 r c
    exact ⟨eq.1,eq.2 _,fun w h => ih (away.2 w h)⟩

theorem retained {b r c i v is} (ok : Ready b) (formed : Formed b r)
    (prior : i < b.len) (after : i < (grow b r c).len)
    (slot : b.heap.cell (head b).gen i = some v) (away : Detached b v is) (last : Nat) :
    probe (grow b r c).heap last (head (grow b r c)) (i::is) =
    probe b.heap last (head b) (i::is) := by
  have step (t : Buffer) (live : Ready t) (bound : i < t.len)
      (atSlot : t.heap.cell (head t).gen i = some v) :
      probe t.heap last (head t) (i::is) = probe t.heap last v is := by
    have small : i < (head t).size := bound
    have offset : (head t).start = 0 := rfl
    simp [probe,live.2.1,small,offset,atSlot]
  rw [step _ (resized ok formed) after ((prefixKept b r c prior).trans slot),
      step b ok prior slot]
  exact frame (shared away r c) last

theorem expired {b r c v} (ok : Ready b) (same : v.gen = (head b).gen)
    (moved : outcome b r c = .move) (is : List Nat) (last : Nat) :
    probe (grow b r c).heap last v is = none :=
  deadPrefix _ _ (Bool.eq_false_iff.mpr fun l => (savedAlias ok v same).mp l moved) _ _

theorem reloaded (h : Heap) (parent v : View) (i : Nat) (is : List Nat)
    (live : h.state.live parent.gen) (bound : i < parent.size)
    (away : untouched h parent.gen (parent.start+i) v is) (last : Nat) :
    probe (write h parent.gen (parent.start+i) (some v)) last parent (i::is) =
    probe h last v is := by
  have w := written h parent.gen (parent.start+i) (some v)
  simp only [probe,w.2.1,live,decide_eq_true bound,Bool.and_self,ite_true,w.1,Option.bind_some]
  exact unmodified away _ last

-- Enumerate all possible outcomes only if capacity is exhausted.
def options (b : Buffer) (r : Request) : List Choice :=
  if need b r ≤ b.cap then [.stay] else [.fail,.stay,.move]

theorem choices (b : Buffer) (r : Request) (check : Buffer → Bool) :
    ((options b r).all fun c => check (grow b r c)) ↔ ∀ c, check (grow b r c) := by
  rw [List.all_eq_true]
  constructor
  · intro yes c
    by_cases fits : need b r ≤ b.cap
    · have same : grow b r c = grow b r .stay := by simp [grow,outcome,fits]
      rw [same]
      exact yes _ (by simp [options,fits])
    · exact yes c (by cases c <;> simp [options,fits])
  · exact fun yes c _ => yes c

-- A lower bound on remaining cells can survive a join which lost
-- the exact length. It never determines the index of the write.
def Room (b : Buffer) (n : Nat) := b.len + n ≤ b.cap

theorem commonRoom (b c : Buffer) (ok : Ready b) (other : Ready c) (n : Nat) :
    n ≤ min (b.cap - b.len) (c.cap - c.len) ↔ Room b n ∧ Room c n := by
  have x := ok.2.2
  have y := other.2.2
  unfold Room
  omega

theorem consumed {b : Buffer} {n : Nat} (fits : Room b n) (positive : 0 < n)
    (item : Option View) (c : Choice) :
    let t := grow b (.append item) c
    t.heap.state = b.heap.state ∧ t.len = b.len + 1 ∧ Room t (n-1) := by
  unfold Room at fits
  have data := within (b:=b) (r:=.append item) (by simp [need]; omega) c
  dsimp only
  refine ⟨data.1,data.2.1,?_⟩
  unfold Room
  rw [data.2.1,data.2.2]
  simp only [wants]
  omega

theorem batch {b : Buffer} {n : Nat} (fits : Room b n)
    (items : List (Option View)) (amount : items.length ≤ n) (c : Choice) :
    let t := items.foldl (fun x v => grow x (.append v) c) b
    t.heap.state = b.heap.state ∧ t.len = b.len + items.length ∧ Room t (n-items.length) := by
  induction items generalizing b n with
  | nil => exact ⟨rfl,rfl,fits⟩
  | cons v rest ih =>
    simp only [List.length_cons] at amount
    obtain ⟨same,len,remaining⟩ := consumed fits (by omega) v c
    obtain ⟨state,last,bound⟩ := ih remaining (by omega)
    simp only [List.foldl_cons,List.length_cons]
    exact ⟨state.trans same,by rw [last,len]; omega,by
      rw [show n - (rest.length+1) = n-1-rest.length by omega]
      exact bound⟩

theorem reserveLength (b : Buffer) (amount : Nat) (c : Choice) :
    (grow b (.reserve amount) c).len = b.len := by simp [grow,wants]

-- A history ranges over all allocator answers at each request. In
-- particular later capacity tests depend on earlier successes and failures.
inductive After : Buffer → List Request → Buffer → Prop where
  | done (b : Buffer) : After b [] b
  | step {b r c rest t} : After (grow b r c) rest t → After b (r::rest) t

def every (test : Buffer → Bool) (b : Buffer) : List Request → Bool
  | [] => test b
  | r::rs => (options b r).all fun c => every test (grow b r c) rs

theorem histories (test : Buffer → Bool) (b : Buffer) (rs : List Request) :
    every test b rs ↔ ∀ t, After b rs t → test t := by
  induction rs generalizing b with
  | nil =>
    constructor
    · intro h t path
      cases path
      exact h
    · exact fun h => h b (.done b)
  | cons r rs ih =>
    rw [every,choices b r (fun t => every test t rs)]
    constructor
    · intro all t path
      cases path with
      | step via => exact (ih _).mp (all _) _ via
    · exact fun all c => (ih _).mpr fun _ via => all _ (.step via)

theorem inhabited (b : Buffer) (rs : List Request) : ∃ t, After b rs t := by
  induction rs generalizing b with
  | nil => exact ⟨b,.done b⟩
  | cons r rs ih =>
    obtain ⟨t,p⟩ := ih (grow b r .stay)
    exact ⟨t,.step p⟩

theorem storageTrace {b rs t} (run : After b rs t) :
    ∃ actions : List Storage.Action, actions.length = rs.length ∧
      actions.foldl Storage.step b.heap.state = t.heap.state := by
  induction run with
  | done => exact ⟨[],rfl,rfl⟩
  | @step b r c rest t _ ih =>
    obtain ⟨xs,len,eq⟩ := ih
    exact ⟨.grow b.slot (decide (outcome b r c = .move)) :: xs, by simp [len], eq⟩

theorem stillExpired {b r c rs t v} (ok : Ready b) (same : v.gen = (head b).gen)
    (moved : outcome b r c = .move) (path : After (grow b r c) rs t)
    (is : List Nat) (last : Nat) : probe t.heap last v is = none := by
  obtain ⟨ops,_,updates⟩ := storageTrace path
  have dead := staleForever ok moved v same ops
  rw [updates] at dead
  exact deadPrefix _ _ dead _ _

-- Map each normal path to a read after a finite sequence of growth
-- operations. A saved header is constant, a refresh looks up the final
-- header. A stop has no successor read. Route handles the prefix itself.
structure Read where
  buffer : Buffer
  requests : List Request
  root : Buffer → View
  path : List Nat
  last : Nat

abbrev Query := List Execution.Op → List Storage.Action → Summary.Slots → Read

def permits (q : Query) : Outcome → Bool
  | .stopped _ => true
  | .invalid => false
  | .normal ops late slots =>
    let a := q ops late slots
    every (fun t => (probe t.heap a.last (a.root t) a.path).isSome) a.buffer a.requests

def Legal (q : Query) : Outcome → Prop
  | .stopped _ => True
  | .invalid => False
  | .normal ops late slots =>
    let a := q ops late slots
    ∀ t, After a.buffer a.requests t →
      ∃ addr, Access t.heap a.last (a.root t) a.path addr

theorem permitsRead (q : Query) (o : Outcome) : permits q o ↔ Legal q o := by
  cases o <;> simp [permits,Legal,histories,Option.isSome_iff_exists,Projection.exact]

def checked (fuel : Nat) (body : Code) (q : Query) : Bool :=
  (Explore.rows fuel (beginAt body)).all fun opt => opt.elim false (permits q)

theorem coverage (fuel : Nat) (body : Code) (q : Query) :
    checked fuel body q ↔
      (∀ env, ¬ Beyond env fuel (beginAt body)) ∧
      ∀ env o, Finishes env (beginAt body) o → Legal q o := by
  rw [checked,List.all_eq_true]
  constructor
  · intro yes
    have closed : none ∉ Explore.rows fuel (beginAt body) := by
      intro bad
      exact Bool.false_ne_true (yes _ bad)
    exact ⟨fun env bad => closed (Explore.frontier.mpr ⟨env,bad⟩),
      fun env o run => (permitsRead _ _).mp (yes _ ((Explore.completePaths closed o).mpr ⟨env,run⟩))⟩
  · rintro ⟨all,valid⟩ opt mem
    have closed : none ∉ Explore.rows fuel (beginAt body) := by
      rw [Explore.frontier]
      exact fun ⟨env,bad⟩ => all env bad
    cases opt with
    | none => exact (closed mem).elim
    | some o =>
      obtain ⟨env,run⟩ := (Explore.completePaths closed o).mp mem
      exact (permitsRead _ _).mpr (valid env o run)

end Practical.Hardening.Alias
