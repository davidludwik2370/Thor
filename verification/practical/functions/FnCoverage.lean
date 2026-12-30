import FnKernel

namespace Practical.CheckedFn.Coverage
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup Publication Kernel
set_option autoImplicit false

-- The source supplies a domain and one entry function before any
-- certificate is considered. No certificate may thin that domain.
structure Source (m : Machine) (I : Type) where
  rules : Rules m
  valid : I → Prop
  beginAt : I → Config m

variable {m : Machine} {I : Type}
def inputs (s : Source m I) (q : Config m) := ∃ x, s.valid x ∧ s.beginAt x = q
def body (s : Source m I) := Review.body s.rules.p (inputs s)

def accept (s : Source m I) :=
  (∃ x, s.valid x) ∧ ∀ x, s.valid x → accepts s.rules (s.beginAt x)

variable {s : Source m I} {x : I} {q : Config m}

theorem whole (ok : accept s) : Functions.PureBody (body s) := by
  obtain ⟨⟨i,legal⟩,all⟩ := ok
  refine Review.pureBody (entry := inputs s) ⟨_,i,legal,rfl⟩ ?_
  rintro _ ⟨j,v,rfl⟩
  obtain ⟨_,closed,_⟩ := derive (all j v)
  exact ⟨_,closed⟩

theorem prefixSafe (ok : accept s) (legal : s.valid x) (path : Prefix m (s.beginAt x) q) :
    Functions.preserves (s.beginAt x).1 q.1 ∧
    ∀ e, Tried m q e → (∀ a, e.access = some a → Vetting.legal q.1 a) ∧
      (∀ a ∈ s.rules.p.labels.paths q e, a.current q.1) ∧
      Functions.privateStep (s.beginAt x).1 (row s.rules.p.labels.paths q e) := by
  obtain ⟨xs,ran⟩ := recorded (ok.2 x legal) path
  have safe := (whole ok).prefixes (s.beginAt x) xs q ⟨x,legal,rfl⟩ ran
  refine ⟨safe.1,fun e hit => ?_⟩
  have attempted := attempt (ok.2 x legal) path hit
  exact ⟨attempted.1,attempted.2.1,attempted.2.2.1⟩

theorem normal (ok : accept s) (legal : s.valid x) (path : Prefix m (s.beginAt x) q)
    {i vs} (done : perform m q.1 (m.next q.2 i) = .inl (.returned vs)) :
    (∃ out, (body s).publish q vs out) ∧
    ∀ xs, Safety.Recorded s.rules.p.labels (s.beginAt x) xs q →
      ∀ out, (body s).publish q vs out →
        Functions.ReturnFrame (s.beginAt x).1 out ∧
        Safety.correct s.rules.p.labels (s.beginAt x) q xs vs out := by
  obtain ⟨xs,ran⟩ := recorded (ok.2 x legal) path
  have wholeFn := whole ok
  have begin : (body s).inputs (s.beginAt x) := ⟨_,legal,rfl⟩
  refine ⟨(wholeFn.checked.2 _ xs q begin ran i vs done).1,?_⟩
  intro log reached out chosen
  exact ⟨wholeFn.exits _ log q begin reached i vs done out chosen,
    (wholeFn.checked.2 _ log q begin reached i vs done).2 _ chosen⟩

theorem noScratch (ok : accept s) (legal : s.valid x) (path : Prefix m (s.beginAt x) q)
    {i vs} (done : perform m q.1 (m.next q.2 i) = .inl (.returned vs))
    {out} (chosen : (body s).publish q vs out) {r : Ref}
    (recent : (s.beginAt x).1.next ≤ r.generation)
    (alive : r ∈ out.caller.shared.objects.map Prod.fst ∨
      r ∈ out.caller.shared.owners.map Prod.fst) :
    ∃ route, At out.caller out.results route r := by
  obtain ⟨xs,ran⟩ := recorded (ok.2 x legal) path
  obtain ⟨frame,_,_,inv⟩ := (normal ok legal path done).2 xs ran out chosen
  exact Functions.reachable frame inv recent alive

theorem refused (legal : s.valid x) (path : Prefix m (s.beginAt x) q) {e a}
    (hit : Tried m q e) (op : e.access = some a) (bad : ¬Vetting.legal q.1 a) :
    ¬accept s := fun ok => bad (((prefixSafe ok legal path).2 _ hit).1 a op)

theorem unsupported (legal : s.valid x) (path : Prefix m (s.beginAt x) q)
    {i why} (hole : perform m q.1 (m.next q.2 i) = .inl (.failed why)) :
    ¬accept s := by
  intro ok
  rcases outcome (ok.2 x legal) path hole with ⟨_,bad⟩|⟨_,_,bad⟩ <;> contradiction

-- Finite coverage uses the declared entries. Testing only a nonempty
-- subset, even when it has the same cardinality, cannot prove this.
def verify (r : Rules m) (init : I → Config m) (xs : List I) (fuel : Nat) :=
  !xs.isEmpty && xs.all (fun i => finite r (init i) fuel)

theorem finiteInputs {xs : List I} {n}
    (tested : verify s.rules s.beginAt xs n)
    (each : ∀ i, s.valid i ↔ i ∈ xs) : accept s := by
  obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp tested
  have present : ∃ i, i ∈ xs := by
    cases xs with
    | nil => contradiction
    | cons i rest => exact ⟨i,List.mem_cons_self⟩
  obtain ⟨i,hit⟩ := present
  exact ⟨⟨_,(each i).mpr hit⟩,fun j good => bounded (List.all_eq_true.mp all j ((each j).mp good))⟩

end Practical.CheckedFn.Coverage
