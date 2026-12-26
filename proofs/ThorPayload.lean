import ThorCompute

/- Serialization separates two lifetimes. A row is filled and snapshotted
   before releasing helper storage. Replay allocates in the caller's world. -/
namespace ThorPayload
open ThorSemantics ThorEval VetGenerations

def fill (start : Nat) (buf : List Int) : List Int → List Int
  | [] => buf
  | x::xs => fill (start+1) (buf.set start x) xs

theorem stores (prior xs : List Int) :
    fill prior.length (prior ++ List.replicate xs.length 0) xs = prior ++ xs := by
  induction xs generalizing prior with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,fill,List.set_append_right _ _ (by omega)]
    simpa using ih (prior ++ [x])

def initialized (xs : List Int) := fill 0 (List.replicate xs.length 0) xs

theorem filled (xs : List Int) : initialized xs = xs := by
  simpa [initialized] using stores [] xs

def data (c : Reconstruction) := c.row.offsets.map fun k : Nat => (c.n : Int) + k

-- The helper captures bytes by value. No header or root is serialized.
def snapshot (c : Reconstruction) (x : Nat) (s : World) :=
  let t := (allocate x (initialized (data c)) s).2
  (contents t ⟨s.heap.live.length,true⟩,release x t)

theorem serialized (c : Reconstruction) (x : Nat) (s : World) :
    let (xs,rc,t) := snapshot c x s
    xs = data c ∧ rc = .ok () ∧ t.heap.alive s.heap.live.length = false ∧
      ∀ i, i < s.heap.live.length → t.heap.alive i = s.heap.alive i := by
  let n := s.heap.live.length
  let t := (allocate x (initialized (data c)) s).2
  have own : requireHeader x true t = (.ok ⟨n,true⟩,t) := by
    apply (admission ..).mpr
    exact ⟨(allocated s.heap x).2.2.1, (allocated s.heap x).2.1, by simp⟩
  have freed : release x t = (.ok (),{ t with heap := t.heap.drop n }) := by
    simp only [release,ThorSemantics.bind,own]
  have save : snapshot c x s = (data c,.ok (),{t with heap := t.heap.drop n}) := by
    change (contents t ⟨n,true⟩,release x t) = _
    rw [freed]
    simp [t,allocate,contents,filled,n]
  rw [save]
  simp only [n,dropped,VetOwnership.retire]
  refine ⟨trivial,trivial,by simp,?_⟩
  intro i lt
  simpa [Nat.ne_of_lt lt] using! (allocated s.heap x).2.2.2 i lt

def reconstruct (xs : List Int) (x : Nat) := allocate x (initialized xs)

theorem materialized (c : Reconstruction) (x y : Nat) (s : World) :
    reconstruct (snapshot c x s).1 y = c.run true y := by
  have snap : (snapshot c x s).1 = data c := (serialized c x s).1
  rw [snap, (fresh c y s).2.2.2]
  simp [reconstruct,filled,data,Reconstruction.run]

-- Two reconstructions of the very same packet get distinct roots.
-- Releasing the earlier result leaves the later result live and intact.
theorem independent (xs : List Int) (x y : Nat) (s : World) (ne : x ≠ y) :
    let first := (reconstruct xs x s).2
    let second := (reconstruct xs y first).2
    let n := s.heap.live.length
    let rc := (release x second).1
    let t := (release x second).2
    second.heap.get x = some ⟨n,true⟩ ∧ second.heap.get y = some ⟨n+1,true⟩ ∧
    rc = .ok () ∧ t.heap.alive n = false ∧ t.heap.alive (n+1) ∧
    contents t ⟨n+1,true⟩ = xs := by
  let a := (reconstruct xs x s).2
  let b := (reconstruct xs y a).2
  let n := s.heap.live.length
  have len : a.heap.live.length = n + 1 := by simp [a,reconstruct,allocate,State.fresh,n]
  have hx : b.heap.get x = some ⟨n,true⟩ := by
    simp [b,a,reconstruct,allocate,State.fresh,State.get,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,n]
  obtain ⟨_,hyLive,hy,old⟩ := allocated a.heap y
  rw [len] at hyLive hy old
  have hxLive : b.heap.alive n := by
    rw [show b.heap = a.heap.fresh y from rfl,old n (by omega)]
    exact (allocated s.heap x).2.1
  have own : requireHeader x true b = (.ok ⟨n,true⟩,b) :=
    (admission ..).mpr ⟨hx,hxLive,by simp⟩
  have freed : release x b = (.ok (),{b with heap := b.heap.drop n}) := by
    simp only [release,ThorSemantics.bind,own]
  change b.heap.get x = _ ∧ b.heap.get y = _ ∧ _
  refine ⟨hx,hy,?_⟩
  change (release x b).1 = _ ∧ (release x b).2.heap.alive n = false ∧
    (release x b).2.heap.alive (n+1) ∧ contents (release x b).2 ⟨n+1,true⟩ = xs
  rw [freed]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [dropped,VetOwnership.retire]
  · simpa [dropped,VetOwnership.retire] using! hyLive
  · change ((b.cells.lookup (n+1)).getD []) = xs
    simp [b,reconstruct,allocate,filled,len]

-- Replay compares the complete input description and checks the payload
-- against the current program. The source bytes, toolchain, dependency
-- manifest (including absence), target machine and flags come from Key.
structure Key where
  base : ThorPhase.Key
  host : String
  schema : Nat
  specialization : List String
  args : List (Option (List UInt8))
  plan : ThorCompute.Plan
  deriving DecidableEq

structure Hit where
  key : Key
  packet : Option (List ThorCompute.Value)

def reusable (k : Key) (hit : Hit) :=
  hit.key == k && k.base.request.demand == .explicitRun &&
  selectPhase k.base.request == .execute && k.host == k.base.machine && k.plan.valid &&
  hit.packet == some k.plan.derived

theorem checked (k : Key) (hit : Hit) (h : reusable k hit) :
    hit.key = k ∧ k.base.request.demand = .explicitRun ∧
    selectPhase k.base.request = .execute ∧ k.host = k.base.machine ∧
    k.plan.valid ∧ hit.packet = some k.plan.expected := by
  simpa [reusable,ThorCompute.recompute,and_assoc] using h

theorem invalidate (k : Key) (hit : Hit) (change : hit.key ≠ k ∨ hit.packet ≠ some k.plan.expected) :
    reusable k hit = false := by
  cases e : reusable k hit with
  | false => rfl
  | true =>
    obtain ⟨key,_,_,_,_,result⟩ := checked k hit e
    exact (change.elim (· key) (· result)).elim

theorem identical (k : Key) (hit : Hit) (h : reusable k hit) :
    k.plan.render hit.packet = k.plan.render (some k.plan.derived) := by
  rw [(checked k hit h).2.2.2.2.2, ThorCompute.recompute]

end ThorPayload
