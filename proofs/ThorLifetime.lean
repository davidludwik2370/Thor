import ThorHandoff

/- One frame's resolved slots. Source and target keep the same logical
   names in registers. Target storage is indexed by a separate, injective
   generation naming, including after a move at the same machine address. -/
namespace ThorLifetime
open ThorLive ThorHandoff

def blank : Heap := fun _ => none

def whole (i n : Nat) : View := ⟨i,0,n,true,true⟩

-- The source denotes a fresh copy of the borrowed region. The target
-- inner procedure allocates in private scratch, assigns the result slot,
-- runs promotion and drops scratch. Nothing else is visible to the caller.
def returnOne (xs : List Int) (a i : Nat) : Option (List Patch) := do
  let scratch := put blank (0,some (backing a xs))
  let tree := Result.node (whole 0 xs.length) .nil .nil
  let layout ← send scratch [0] tree a a i
  return publish a layout

theorem one (xs a i) :
    returnOne xs a i = some [(i,some (backing a xs))] := by
  simp [returnOne,send,discharge,snapshot,occurrences,owner,whole,put,guard,
    backing,ThorStorage.promote,publish,ThorStorage.roots,ThorStorage.flatten,rows]

-- A helper may forward the owned result of another helper. Each
-- intermediate return installs exactly one block in its parent's scratch.
def forwards (a : Nat) (xs : List Int) (i : Nat) : Nat → Option (List Patch)
  | 0 => returnOne xs a i
  | n+1 => do
    let ps ← forwards a xs 0 n
    let block ← owner (install blank ps) (whole 0 xs.length)
    returnOne block.data a i

theorem chain (xs a i n) :
    forwards a xs i n = some [(i,some (backing a xs))] := by
  induction n generalizing i with
  | zero => exact one ..
  | succ n ih => simp [forwards,ih,owner,whole,guard,install,put,backing,one]

-- Crossing an actual selected edge gives the callee the same payload
-- without granting a release or write capability on the borrowed input.
open ThorFrames ThorCalls in
theorem enter {g : Graph} {site : Site} {k body callee}
    (ok : closed g) (node : (k,body) ∈ g) (edge : site ∈ uses body)
    (key : site.selected = some callee)
    (xs vs : List Int) (rest next : Code) (log saved) (arity : site.argc ≤ vs.length)
    (r : Naming) (h : Heap) (v : View) :
    (∃ plan, g.lookup callee = some plan ∧ callee.results = site.results ∧
      beginCall (target (compile g)) ⟨⟨k,xs,rest,vs⟩,saved,log,.running⟩ site next =
      ⟨⟨callee,(vs.take site.argc).reverse,schedule plan,[]⟩,
       ⟨k,xs,next,vs.drop site.argc⟩::saved,site::log,.running⟩) ∧
    payload (image r h) (borrow (ref r v)) = payload h (borrow v) ∧
    owner (image r h) (borrow (ref r v)) = none ∧
    ∀ i, locate (image r h) (borrow (ref r v)) i true = none :=
  ⟨crossing ok node edge key xs vs rest next log saved arity,
   copy_region r h (borrow v),(borrowed (image r h) (ref r v) 0).1,
   fun i => (borrowed (image r h) (ref r v) i).2⟩

-- Any live input survives installation of the fresh result. After the
-- caller releases the result the entire pre-call heap is restored.
theorem roundtrip (h : Heap) (v : View) (r : Naming) (a i depth : Nat) (xs : List Int)
    (fresh : h i = none) (input : payload h (borrow v) = some xs) :
    ∃ ps, forwards a xs i depth = some ps ∧
      let post := install (image r h) (ps.map (translate r))
      (ref r v).ticket ≠ r.atTarget i ∧
      payload post (borrow (ref r v)) = some xs ∧
      payload post (ref r (whole i xs.length)) = some xs ∧
      put post (r.atTarget i,none) = image r h := by
  have ne : v.ticket ≠ i := by
    intro eq
    simp [payload,borrow,eq,fresh] at input
  refine ⟨_,chain _ _ _ _,?_⟩
  rw [installs]
  have back : put (put h (i,some (backing a xs))) (i,none) = h := by
    funext j
    by_cases same : j = i <;> simp [put,same,fresh]
  refine ⟨fun he => ne (r.injective he),?_,?_,?_⟩
  · rw [show borrow (ref r v) = ref r (borrow v) from rfl,copy_region]
    simpa [payload,borrow,install,put,ne] using input
  · rw [copy_region]
    simp [payload,install,put,whole,valid,backing,guard]
  · exact (put_image r _ (i,none)).trans (congrArg (image r) back)

-- Resume the suspended scalar continuation only after all result slots
-- are final. The array of fresh tickets is the storage part of the result.
theorem resume (f caller : ThorFrames.Frame) (saved log)
    (arity : f.values.length = f.key.results.length) (heap : Heap)
    {scratch named result a b next layout}
    (ok : send scratch named result a b next = some layout) :
    ThorFrames.finishCall ⟨f,caller::saved,log,.running⟩ =
      ⟨{caller with values := f.values ++ caller.values},saved,log,.running⟩ ∧
    let post := install heap (publish b layout)
    (∀ j, j < next → post j = heap j) ∧
    (∀ j xs, (rows (ThorStorage.flatten layout))[j]? = some xs →
      post (next+j) = some (backing b xs)) := by
  refine ⟨ThorFrames.restore _ _ _ _ arity,?_⟩
  rw [published ok]
  exact ⟨fun j hj => unchanged _ _ _ _ hj _, fun j xs hj => present _ _ _ _ _ _ hj⟩

inductive Cmd where
  | make (slot allocator : Nat) (xs : List Int)
  | slice (dst src lo hi : Nat) (writable : Bool)
  | freeze (slot : Nat)
  | copy (dst src allocator depth : Nat)
  | move (dst src : Nat)
  | extend (slot : Nat) (relocate : Bool) (xs : List Int)
  | write (slot index : Nat) (value : Int)
  | read (slot index : Nat)
  | size (slot : Nat)
  | use (slot : Nat)
  | later (slot allocator : Nat)
  | release (slot allocator : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | read (value : Int)
  | used (values : List Int)
  | released (ticket : Nat)
  deriving DecidableEq, Repr

structure Local where
  slots : List (Nat × View) := []
  next : Nat := 0
  pending : List (Nat × Nat) := []
  log : List Event := []
  deriving DecidableEq, Repr

def bindSlot (s : Local) (slot : Nat) (v : View) := {s with slots := (slot,v)::s.slots}
def issue (s : Local) (slot n : Nat) :=
  bindSlot {s with next := s.next+1} slot (whole s.next n)

def revise (s : Local) (h : Heap) (dst src : Nat) (fresh : Bool) (xs : List Int) :
    Option (Local × List Patch) := do
  let v ← s.slots.lookup src
  let b ← owner h v
  guard (v.writable && b.mutable)
  let new := b.data ++ xs
  let value := some {b with data := new}
  if fresh then
    return (issue s dst new.length,[(v.ticket,none),(s.next,value)])
  return (bindSlot s dst (whole v.ticket new.length),[(v.ticket,value)])

def prepare (native : Bool) (h : Heap) (s : Local) : Cmd → Option (Local × List Patch)
  | .make slot a xs => some (issue s slot xs.length,[(s.next,some (backing a xs))])
  | .slice dst src lo hi w => do
    let v ← s.slots.lookup src
    let _ ← payload h v
    let u ← project v lo hi w
    return (bindSlot s dst u,[])
  | .freeze slot => do
    let v ← s.slots.lookup slot
    return (bindSlot s slot {v with writable := false},[])
  | .copy dst src a depth => do
    let v ← s.slots.lookup src
    let xs ← payload h (borrow v)
    let ps ← if native then forwards a xs s.next depth else some [(s.next,some (backing a xs))]
    return (issue s dst xs.length,ps)
  | .move dst src => revise s h dst src true []
  | .extend slot fresh xs => revise s h slot slot fresh xs
  | .write slot i x => do
    let v ← s.slots.lookup slot
    let (b,j) ← locate h v i true
    return (s,[(v.ticket,some {b with data := b.data.set j x})])
  | .read slot i => do
    let v ← s.slots.lookup slot
    let (b,j) ← locate h v i false
    let x ← b.data[j]?
    return ({s with log := .read x::s.log},[])
  | .size slot => do
    let v ← s.slots.lookup slot
    return ({s with log := .read v.size::s.log},[])
  | .use slot => do
    let v ← s.slots.lookup slot
    let xs ← payload h v
    return ({s with log := .used xs::s.log},[])
  | .later slot a => do
    let v ← s.slots.lookup slot
    let b ← owner h v
    guard (b.allocator == a)
    return ({s with pending := (slot,a)::s.pending},[])
  | .release slot a => do
    let v ← s.slots.lookup slot
    let b ← owner h v
    guard (b.allocator == a)
    return ({s with log := .released v.ticket::s.log},[(v.ticket,none)])

theorem prepared (s h op) : prepare true h s op = prepare false h s op := by
  cases op <;> try rfl
  simp [prepare,chain]

abbrev World := Local × Heap
def run (native : Bool) (view : Heap → Heap) (encode : Patch → Patch) :
    List Cmd → Local → Heap → Option World
  | [],s,h => some (s,h)
  | op::ops,s,h => do
    let (t,ps) ← prepare native (view h) s op
    guard (s.next ≤ t.next && ps.all (fun p => p.1 < t.next))
    run native view encode ops t (install h (ps.map encode))

def related (r : Naming) (w : World) : World := (w.1, image r w.2)

theorem simulate (r : Naming) (ops : List Cmd) (s : Local) (h : Heap) :
    run true (observe r) (translate r) ops s (image r h) =
    (run false id id ops s h).map (related r) := by
  induction ops generalizing s h with
  | nil => rfl
  | cons op ops ih =>
    rw [run,run,recover,prepared]
    simp only [id_eq]
    cases eq : prepare false h s op with
    | none => rfl
    | some p =>
      obtain ⟨t,ps⟩ := p
      simp [installs,ih,guard]
      split <;> rfl

def cleanup (s : Local) := s.pending.map fun p => Cmd.release p.1 p.2

def finish (native : Bool) (view : Heap → Heap) (encode : Patch → Patch)
    (ops : List Cmd) : Option World := do
  let (s,h) ← run native view encode ops {} blank
  run native view encode (cleanup s) {s with pending := []} h

theorem empty (r : Naming) : image r blank = blank := by
  funext j
  unfold image
  cases r.inverse j <;> rfl

theorem exits (r ops) :
    finish true (observe r) (translate r) ops = (finish false id id ops).map (related r) := by
  unfold finish
  have e := simulate r ops {} blank
  rw [empty] at e
  rw [e]
  cases eq : run false id id ops {} blank with
  | none => rfl
  | some p => exact simulate r (cleanup p.1) {p.1 with pending := []} p.2

def Above (s : Local) (h : Heap) := ∀ i, s.next ≤ i → h i = none

theorem untouched (ps : List Patch) (h : Heap) (n : Nat) (i : Nat) (ge : n ≤ i)
    (low : ps.all (fun p => p.1 < n)) :
    install h ps i = h i := by
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    simp at low
    change install (put h p) ps i = h i
    rw [ih _ (by simpa using low.2)]
    simp [put, show i ≠ p.1 by omega]

theorem frontier {ops s h t k} (initial : Above s h)
    (ok : run false id id ops s h = some (t,k)) : Above t k := by
  induction ops generalizing s h with
  | nil => cases ok; assumption
  | cons op ops ih =>
    simp only [run,id_eq,List.map_id] at ok
    cases eq : prepare false h s op with
    | none => simp [eq] at ok
    | some p =>
      obtain ⟨q,ps⟩ := p
      simp [eq,guard] at ok
      split at ok
      · rename_i ok'
        simp at ok'
        apply ih _ ok
        intro i ge
        rw [untouched _ _ q.next _ ge (by simpa using ok'.2)]
        exact initial i (Nat.le_trans ok'.1 ge)
      · contradiction

def clean (ops : List Cmd) : Option Local := do
  let (s,h) ← finish false id id ops
  guard ((List.range s.next).all fun i => (h i).isNone)
  return s

theorem no_remainder {ops s} (ok : clean ops = some s) :
    finish false id id ops = some (s,blank) ∧
    ∀ r, finish true (observe r) (translate r) ops = some (s,blank) := by
  simp [clean,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,k,done,ok⟩ := ok
  obtain ⟨free,rfl⟩ := ok
  have used := done
  unfold finish at used
  obtain ⟨⟨q,h⟩,body,exit⟩ := Option.bind_eq_some_iff.mp used
  have saved := frontier (show Above {} blank from fun _ _ => rfl) body
  have bound := frontier (s := {q with pending := []}) (h := h) (ops := cleanup q) (t := t) (k := k) (fun i => saved i) exit
  have allFree : k = blank := by
    funext i
    rcases Nat.lt_or_ge i t.next with lt | ge
    · exact free i lt
    · exact bound i ge
  rw [allFree] at done
  exact ⟨done,fun r => by simp [exits,done,related,empty]⟩

-- Formatted text is an opaque payload here. Only an evaluated expression
-- acquires storage. An unbound temporary expires after its enclosing use.
def argument (selected owned : Bool) (x a : Nat) (xs : List Int) : List Cmd :=
  if !selected then [] else
    [.make x a xs,.use x] ++ if owned then [] else [.release x a]

theorem temporary (x a xs) :
    clean (argument true false x a xs) =
      some ⟨[(x,whole 0 xs.length)],1,[],[.released 0,.used xs]⟩ := by
  simp [argument,clean,finish,run,prepare,issue,bindSlot,install,guard,put,owner,
    whole,backing,payload,valid,cleanup]

theorem retained (x a xs) :
    clean (argument true true x a xs) = none ∧
    clean (argument false true x a xs) = some {} := by
  simp [argument,clean,finish,run,prepare,issue,bindSlot,install,guard,put,
    whole,backing,payload,valid,cleanup]

end ThorLifetime
