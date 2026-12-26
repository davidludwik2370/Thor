import P3GeneralSourceWorkSchedule
import P3GeneralWorkerFields

/- A single completion releases the entire payload, even when it
   contains zero or several backed fields. Explicit disjoint ranges
   are the only exception to whole-allocation exclusivity. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Site Ref Value)
open Lifetime (AccessPath expired)
open Sequence.Fold.Incoming
open Workers (Mode Launch)
open WorkerFields (Group)
set_option autoImplicit false

structure Registry where
  whole : Group := ⟨0,[],[]⟩
  intervals : Workers.Active := []

def Registry.serial (q : Registry) := q.whole.serial
def done (q : Registry) := q.whole.pending.isEmpty && q.intervals.isEmpty
def parent (q : Registry) (root : Nat) (write : Bool) :=
  VetWorkers.allows root write q.whole.held && Workers.parent q.intervals root write

def permission : Mode → VetWorkers.Access
  | .read => .share
  | .move => .move
  | .write | .part _ => .write

-- Ownership, liveness and the identity of each field come from the
-- value judgment below. Keep duplicate paths until accepts has tested
-- whether their access is shared.
def registerJob (q : Registry) (mode : Mode) (ps : List VetWorkers.Path) (how : Launch) :
    Option Registry := do
  guard (how != .unavailable && VetWorkers.accepts (permission mode) ps q.whole.held)
  match mode with
  | .part span =>
    let [path] := ps | none
    let more ← Workers.reserve q.intervals ⟨q.serial,path.root,.part span⟩ how
    return ⟨{q.whole with serial := q.serial+1},more⟩
  | m =>
    guard (ps.all fun p => Workers.parent q.intervals p.root true)
    return ⟨WorkerFields.add q.whole (permission m) ps,q.intervals⟩

def finish (q : Registry) (id : Nat) (take : Bool) : Option Registry := do
  if (q.whole.pending.lookup id).isSome then
    guard (!q.intervals.any (·.job == id))
    return ⟨← WorkerFields.complete q.whole id take,q.intervals⟩
  return ⟨q.whole,← Workers.complete q.intervals id take⟩

theorem inlineSame (q m ps) :
    registerJob q m ps .inlineHere = registerJob q m ps .remote := by
  cases m <;> rfl

theorem unavailable (q m ps) : registerJob q m ps .unavailable = none := by
  simp [registerJob,guard]

theorem noOverlap {q r ps how q'} (ok : registerJob q (.part r) ps how = some q') :
    ∃ p, ps = [p] ∧ Workers.parent q'.intervals p.root true = false ∧
      ∀ old ∈ q.intervals, old.allocation = p.root →
        ∀ t, old.mode = .part t → ∀ i, t.inside i → ¬r.inside i := by
  simp only [registerJob,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i p _
  obtain ⟨_,res,last⟩ := Option.bind_eq_some_iff.mp ok
  cases last
  have kept := Workers.retained res
  refine ⟨p,rfl,kept.2.2.1,?_⟩
  intro old mem same t eq i
  have h := (kept.2.2.2 old mem).2 same
  rw [eq] at h
  exact Workers.separate h

-- Extract exact physical paths from the converted operand at this
-- occurrence. A range must use the whole original slice in its own
-- coordinates. An ordinary borrow may use a projected view.
def wholeRange (h : Heap) (mode : Mode) (bs : List Backing) :=
  match mode with
  | .part _ => ∃ b : Backing, bs = [b] ∧ b.relative = [Projection.backing] ∧
      b.path.allocation.owns h.shared
  | _ => True

def openAt (l : Layout) (p : Functions.Program) (h : Heap) (ty : Ground)
    (v : Value) (x : Sequence.Fold.Incoming.Parts) (bs : List Backing) (m : Mode)
    (how : Launch) (q out : Registry) :=
  encoded l p h.shared ty v x ∧ Sequence.Fold.Incoming.located h v x ∧ wholeRange h m bs ∧
    WorkerFields.fields x bs ∧ (∀ b ∈ bs, WorkerFields.allowed h x (permission m) b) ∧
    registerJob q m (bs.map (WorkerFields.path WorkerFields.numbered h)) how = some out

theorem fieldAccess {l p h ty v x bs m how q out}
    (ok : openAt l p h ty v x bs m how q out) :
    WorkerFields.submit WorkerFields.numbered h x bs (permission m) q.whole.held := by
  obtain ⟨_,_,_,all,paths,admitted⟩ := ok
  refine ⟨all,paths,?_⟩
  obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp admitted
  simp [guard] at test
  exact test.2

-- Sending and returning the same allocation are separate changes of
-- authority. Neither changes its bytes. Old views carry an earlier epoch.
def handoff (a : AccessPath) (dest : General.Slot) (ticket : Nat) : AccessPath :=
  ⟨dest,a.path,Flow.successor a.allocation ticket,some (ticket+1),[]⟩

theorem returned {a : AccessPath} {r : Ref} {ticket : Nat}
    (same : Production.origin a.allocation.base = r) (held : a.epoch = some ticket)
    (h : Heap) (dest : General.Slot) :
    let sent := Flow.reissue h r ticket
    let back := Flow.reissue sent r (ticket+1)
    let owner := handoff (handoff a dest ticket) dest (ticket+1)
    ¬a.current sent ∧ ¬a.current back ∧ owner.current back ∧
      ∀ w i n, readable back w i n = readable h w i n := by
  refine ⟨expired same held h,?_,?_,fun _ _ _ => rfl⟩
  · simp [AccessPath.current,Flow.reissue,same,held]; omega
  · simp [AccessPath.current,handoff,Flow.successor,Flow.reissue,same]

end Production.Standard.General.Source.Raw.Work
