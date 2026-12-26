import P3GeneralApplication

/- Physical liveness, lexical permission and the caller's authority
   after a move are separate judgments. A header copy or borrowed
   projection cannot mint a new ticket by rereading the current heap. -/
namespace Production.Standard.General.Lifetime
open PartC Control
set_option autoImplicit false

def stamp (h : Heap) (s : Slot) (route : Route) (w : Window) : AccessPath :=
  ⟨s,route,w,h.shared.owners.lookup (Production.origin w.base),[]⟩

def AccessPath.current (a : AccessPath) (h : Heap) :=
  h.shared.owners.lookup (Production.origin a.allocation.base) = a.epoch

def AccessPath.read (a : AccessPath) (h : Heap) (i n : Nat) :=
  a.current h ∧ Vetting.legal h (.read a.allocation i n)
def AccessPath.write (a : AccessPath) (perm : Authority) (h : Heap) (i n : Nat) :=
  a.current h ∧ perm a.path = none ∧ Vetting.legal h (.write a.allocation i n)
def AccessPath.release (a : AccessPath) (h : Heap) :=
  a.current h ∧ Vetting.legal h (.release a.allocation)

def AccessPath.borrow (a : AccessPath) (s : Slot) (suffix : Route) (lo bytes : Nat) (write : Bool) :=
  (a.allocation.project lo bytes write).map fun region =>
    AccessPath.mk s (a.path ++ suffix) region a.epoch (a.localSlot :: a.lineage)

def AccessPath.descends (a : AccessPath) (binder : Slot) :=
  a.localSlot = binder ∨ binder ∈ a.lineage

theorem preserves {a b : AccessPath} {s path lo n wr old}
    (made : a.borrow s path lo n wr = some b) (depends : a.descends old) :
    b.descends old := by
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp made
  exact Or.inr (List.mem_cons.mpr (by simpa [AccessPath.descends,eq_comm] using depends))

theorem projected {a b : AccessPath} {s path lo n wr}
    (made : a.borrow s path lo n wr = some b) (h : Heap) :
    b.epoch = a.epoch ∧ (b.current h ↔ a.current h) ∧ ¬b.release h := by
  obtain ⟨w,part,rfl⟩ := Option.map_eq_some_iff.mp made
  have same := (cannotAmplify part).1
  have base : Production.origin w.base = Production.origin a.allocation.base := by
    simp [Production.origin,same.1,same.2]
  exact ⟨rfl,by simp [AccessPath.current,base],fun done => viewNotOwner part h.shared done.2.1⟩

theorem expired {old : AccessPath} {r : Ref} {ticket : Nat}
    (same : Production.origin old.allocation.base = r) (held : old.epoch = some ticket)
    (h : Heap) : ¬old.current (Flow.reissue h r ticket) := by
  simp [AccessPath.current,same,held,Flow.reissue]

theorem unchangedBytes (h : Heap) (r : Ref) (ticket w i n) :
    readable (Flow.reissue h r ticket) w i n = readable h w i n := rfl

theorem oldBorrow {old : AccessPath} {r : Ref} {ticket : Nat}
    (same : Production.origin old.allocation.base = r) (held : old.epoch = some ticket)
    (h i n) : ¬old.read (Flow.reissue h r ticket) i n :=
  fun allowed => expired same held h allowed.1

-- A write requirement propagates from the callee's input projection
-- to the corresponding caller projection. Reflexive/transitive closure
-- includes all aliases, argument permutations, recursion and loops.
structure Port where
  instanceKey : Callee
  parameter : Site
  path : Route
  deriving DecidableEq

structure Uses where
  direct : Port → Prop
  flows : Port → Port → Prop
  unknown : Port → Prop

inductive NeedsWrite (uses : Uses) : Port → Prop where
  | localWrite {x} : uses.direct x → NeedsWrite uses x
  | uncertain {x} : uses.unknown x → NeedsWrite uses x
  | send {x y} : uses.flows x y → NeedsWrite uses y → NeedsWrite uses x

theorem least {uses : Uses} {required : Port → Prop}
    (direct : ∀ x, uses.direct x → required x) (unknown : ∀ x, uses.unknown x → required x)
    (pass : ∀ x y, uses.flows x y → required y → required x)
    {x} (demanded : NeedsWrite uses x) : required x := by
  induction demanded with
  | localWrite h => exact direct _ h
  | uncertain h => exact unknown _ h
  | send edge _ ih => exact pass _ _ edge ih

-- A readonly parameter is a body restriction. An explicit mutable
-- parameter demands write permission even when its body only reads.
inductive Mode where
  | readOnly
  | infer
  | writable
def accepts (uses : Uses) (input : Port) (canWrite : Prop) : Mode → Prop
  | .readOnly => ¬NeedsWrite uses input
  | .infer => NeedsWrite uses input → canWrite
  | .writable => canWrite

theorem transitive {uses : Uses} {x y}
    (edge : uses.flows x y) (writes : NeedsWrite uses y) :
    ¬accepts uses x True .readOnly ∧ ¬accepts uses x False .infer := by
  have required := NeedsWrite.send edge writes
  exact ⟨fun forbid => forbid required,fun demand => demand required⟩

end Production.Standard.General.Lifetime

