import ThorTypedBatch

namespace ThorTyped
namespace Storage
open ThorSemantics

-- The allocator decides from the request, prior generations and history.
-- Both sides get the same function, including on a failed request.
inductive Decision | reuse | fresh | refuse deriving DecidableEq
abbrev Policy := Site → Nat → State → Decision

inductive Op where
  | create (dst : Nat) (data : List Int)
  | give (src dst : Nat)
  | take (src dst : Nat)
  | append (slot : Nat) (word : Int)
  | release (slot : Nat) (ifBound : Bool)
  deriving DecidableEq

def ok (c : Config) : Op → Bool
  | .create _ data => c.fits data.length && data.all c.fits
  | .give src dst | .take src dst => src != dst
  | .append _ n => c.fits n
  | .release .. => true

def occupied (w : World) (x : Nat) :=
  match w.heap.get x with
  | some h => w.heap.alive h.root
  | none => false

def finish (s : State) (w : World) (e : Event) : Observation :=
  ⟨.normal .unit,⟨w,s.events ++ [e]⟩⟩

def failed (p : Site) (n : Nat) (s : State) : Observation :=
  ⟨.stopped p .allocation,{s with events := s.events ++ [.refused p n]}⟩

def denied (p : Site) := failAt p .undefinedAccess

-- A borrowed slot denotes its recorded subrange, not its entire generation.
-- Inspect the current heap, even when the caller's original view was live.
def reborrow (w : World) (x : Nat) (write : Bool) : Option View := do
  let (.ok v,_) := ThorHeap.view x w | none
  let data ← w.cells.lookup v.header.root
  guard (decide (v.base + v.size ≤ data.length) && (!write || v.writable))
  return {v with header := v.header.loan, writable := write}

theorem savedRange (w : World) (x : Nat) (write : Bool) (v : View)
    (live : w.heap.alive v.header.root)
    (inside : v.base + v.size ≤ (contents w v.header).length)
    (backed : (w.cells.lookup v.header.root).isSome) :
    reborrow (ThorHeap.saveView x v w).2 x write =
      if write && !v.writable then none
      else some {v with header := v.header.loan, writable := write} := by
  obtain ⟨data,found⟩ := Option.isSome_iff_exists.mp backed
  simp [contents,found] at inside
  unfold reborrow
  rw [ThorHeap.saved x v w live]
  simp only [ThorHeap.saveView,VetGenerations.Header.loan,found]
  cases write <;> cases v.writable <;> simp [inside,guard]

-- Surface operations use the existing source heap semantics. 'give'
-- clears the source binding, 'take' also ends its generation.
def run (c : Config) (policy : Policy) (p : Site) (op : Op) : ThorTyped.Action := fun s =>
  let w := s.memory
  let next := w.heap.live.length
  match op with
  | .create x data =>
    if occupied w x then denied p s
    else if policy p data.length s = .refuse then failed p data.length s
    else finish s (allocate x data w).2 (.acquire p x next data.length)
  | .give x y | .take x y =>
    match requireHeader x true w with
    | (.error _,_) => denied p s
    | (.ok h,_) =>
      if occupied w y then denied p s
      else if op = .give x y then
        finish s (ThorHeap.handoff x y w).2 (.transfer p x y h.root h.root)
      else finish s (transfer x y w).2 (.transfer p x y h.root next)
  | .append x n =>
    match requireHeader x true w with
    | (.error _,_) => denied p s
    | (.ok h,_) =>
      let count := (contents w h).length + 1
      let mode := policy p count s
      if !c.fits count || mode == .refuse then failed p count s
      else
        let moved := mode == .fresh
        let new := if moved then next else h.root
        finish s (ThorHeap.grow x n (fun _ => moved) w).2 (.relocate p x h.root new count)
  | .release x ifBound =>
    if ifBound && (w.heap.get x).isNone then pureValue .unit s
    else match requireHeader x true w with
    | (.error _,_) => denied p s
    | (.ok h,_) => finish s (ThorSemantics.release x w).2 (.retire p h.root)

-- The lowered primitives explicitly update generation and payload tables.
-- Neither a saved pointer nor a coincident address grants ownership.
def owner (w : World) (x : Nat) : Option VetGenerations.Header :=
  (w.heap.get x).filter fun h => w.heap.alive h.root && h.owner

theorem ownerCheck (w : World) (x : Nat) :
    requireHeader x true w =
      match owner w x with
      | none => (.error .invalid,w)
      | some h => (.ok h,w) := by
  unfold owner requireHeader
  cases w.heap.get x with
  | none => rfl
  | some h =>
    cases h with
    | mk r own => cases own <;> cases a : w.heap.alive r <;>
        simp [VetOwnership.admit,Option.filter,a]

def push (w : World) (root : Nat) (n : Int) :=
  {w with cells := (root,contents w ⟨root,true⟩ ++ [n])::w.cells}

def execute (c : Config) (policy : Policy) (p : Site) (op : Op) : ThorTyped.Action := fun s =>
  let w := s.memory
  let next := w.heap.live.length
  match op with
  | .create x data =>
    if occupied w x then denied p s
    else if policy p data.length s = .refuse then failed p data.length s
    else finish s {w with heap := w.heap.fresh x, cells := (next,data)::w.cells}
      (.acquire p x next data.length)
  | .give x y =>
    match owner w x with
    | none => denied p s
    | some h => if occupied w y then denied p s else
      finish s {w with heap := (w.heap.hide x).put y h} (.transfer p x y h.root h.root)
  | .take x y =>
    match owner w x with
    | none => denied p s
    | some h => if occupied w y then denied p s else
      finish s {w with heap := (w.heap.drop h.root).fresh y, cells := (next,contents w h)::w.cells}
        (.transfer p x y h.root next)
  | .append x n =>
    match owner w x with
    | none => denied p s
    | some h =>
      let count := (contents w h).length + 1
      let mode := policy p count s
      if !c.fits count || mode == .refuse then failed p count s
      else if mode == .fresh then
        let relocated := {w with heap := (w.heap.drop h.root).fresh x, cells := (next,contents w h)::w.cells}
        finish s (push relocated next n) (.relocate p x h.root next count)
      else finish s (push w h.root n) (.relocate p x h.root h.root count)
  | .release x ifBound =>
    if ifBound && (w.heap.get x).isNone then pureValue .unit s
    else match owner w x with
    | none => denied p s
    | some h => finish s {w with heap := w.heap.drop h.root} (.retire p h.root)

theorem growth (w : World) (x : Nat) (n : Int) (h : VetGenerations.Header)
    (own : owner w x = some h) :
    let next := w.heap.live.length
    let relocated := {w with heap := (w.heap.drop h.root).fresh x, cells := (next,contents w h)::w.cells}
    (ThorHeap.grow x n (fun _ => true) w).2 = push relocated next n ∧
    (ThorHeap.grow x n (fun _ => false) w).2 = push w h.root n := by
  have fresh : owner {w with heap := (w.heap.drop h.root).fresh x, cells := (w.heap.live.length,contents w h)::w.cells} x = some ⟨w.heap.live.length,true⟩ := by
    obtain ⟨_,live,get,_⟩ := VetGenerations.allocated (w.heap.drop h.root) x
    have len : (w.heap.drop h.root).live.length = w.heap.live.length := by
      simp [VetGenerations.State.drop]
    rw [len] at live get
    simp [owner,get,Option.filter,live]
  simp only [ThorHeap.grow,seq,transfer,ThorSemantics.bind,ownerCheck,own,
    fresh,ite_true,Bool.false_eq_true,ite_false,done,VetGenerations.move]
  exact ⟨rfl,rfl⟩

theorem same (c : Config) (policy : Policy) (p : Site) (op : Op) :
    execute c policy p op = run c policy p op := by
  funext s
  cases op with
  | create => rfl
  | give x y | take x y | release x _ =>
    cases hx : owner s.memory x <;>
      simp [run,execute,ownerCheck,hx,ThorHeap.handoff,transfer,
        ThorSemantics.bind,ThorSemantics.release,VetGenerations.move]
  | append x n =>
    cases hx : owner s.memory x with
    | none => simp [run,execute,ownerCheck,hx]
    | some h =>
      obtain ⟨yes,no⟩ := growth s.memory x n h hx
      cases mode : policy p ((contents s.memory h).length + 1) s <;>
        simp [run,execute,ownerCheck,hx,mode,yes,no,show (Decision.reuse == Decision.fresh) = false from rfl]

-- Distinguish moving an owning binding from ending its generation.
theorem moved (c : Config) (policy : Policy) (s : State) (p : Site)
    (x y : Nat) (h : VetGenerations.Header) (own : owner s.memory x = some h)
    (free : occupied s.memory y = false) (ne : x ≠ y) :
    let w := (execute c policy p (.give x y) s).state.memory
    w.heap.get x = none ∧ w.heap.get y = some h ∧ w.heap.live = s.memory.heap.live ∧
    w.cells = s.memory.cells := by
  have pre : requireHeader x true s.memory = (.ok h,s.memory) := by rw [ownerCheck,own]
  have moved := ThorHeap.moved x y s.memory h pre ne
  rw [same]
  simp only [run,pre,free,Bool.false_eq_true,ite_false,ite_true,finish]
  exact ⟨moved.2.1,moved.1,moved.2.2,by simp [ThorHeap.handoff,ThorSemantics.bind,pre]⟩

theorem taken (c : Config) (policy : Policy) (s : State) (p : Site)
    (x y : Nat) (h : VetGenerations.Header) (own : owner s.memory x = some h)
    (free : occupied s.memory y = false) :
    let w := (execute c policy p (.take x y) s).state.memory
    w.heap.alive h.root = false ∧
    w.heap.alive s.memory.heap.live.length = true ∧
    contents w ⟨s.memory.heap.live.length,true⟩ = contents s.memory h := by
  have pre : requireHeader x true s.memory = (.ok h,s.memory) := by rw [ownerCheck,own]
  have ok := (admission ..).mp pre
  have data := VetGenerations.move_expires_aliases s.memory.heap h y (ok.2.2 rfl) ok.2.1
  simp only [execute,own,free,Bool.false_eq_true,ite_false,finish]
  exact ⟨data.1,data.2.2.1,by simp [contents]⟩

theorem noPartialGrowth (c : Config) (policy : Policy) (s : State) (p : Site)
    (x : Nat) (n : Int) (h : VetGenerations.Header) (own : owner s.memory x = some h)
    (refused : policy p ((contents s.memory h).length + 1) s = .refuse) :
    execute c policy p (.append x n) s = failed p ((contents s.memory h).length + 1) s := by
  simp [execute,own,refused]

end Storage
end ThorTyped
