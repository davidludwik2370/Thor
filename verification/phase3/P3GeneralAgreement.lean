import P3GeneralPure

/- Contract judgments over resolved components and one complete dynamic
   activation. The continuation includes deferred uses and cleanups.
   Check every possible activation and target, never a sample caller. -/
namespace Production.Standard.General.Agreement
open PartC Lifetime History Contracts
set_option autoImplicit false

structure Outcome where
  call : Site
  activation : Nat
  result : Slot
  name : String
  revision : Nat
  value : Bool
  deriving DecidableEq

def matchesGuard (a : Option Outcome) (test : Option Condition) : Prop :=
  match test with
  | none => True
  | some t => ∃ f, a = some f ∧ f.name = t.name ∧ f.value = t.positive

-- Copies carry the original outcome identity until an overwrite.
def evidence (actual observed : Outcome) (test : Condition) :=
  actual = observed ∧ matchesGuard (some observed) (some test)

theorem stale {a b : Outcome} (mismatch : a.call ≠ b.call ∨ a.activation ≠ b.activation ∨
    a.result ≠ b.result ∨ a.revision ≠ b.revision) (t) : ¬evidence a b t := by
  rintro ⟨rfl,_⟩
  simp at mismatch

structure Argument where
  component : Component
  path : AccessPath
  rows : List AccessPath
  contents : List Window
  finalContents : List Window

structure Frame where
  before : Heap
  after : Heap
  body : List Row
  later : List Row
  flag : Option Outcome
  inputs : List Argument
  outputs : List (Component × AccessPath)

def parts (x : Argument) := x.path :: x.rows

def disjoint (args : List Argument) (x : Argument) : Prop :=
  ∀ y ∈ args, y.component ≠ x.component → ∀ a ∈ parts x, ∀ b ∈ parts y,
    ¬sameAllocation a.allocation.base b.allocation.base

theorem separated {args x y} (ok : disjoint args x) (mem : y ∈ args)
    (other : y.component ≠ x.component) (same :
      sameAllocation x.path.allocation.base y.path.allocation.base) : False :=
  ok y mem other _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) same

def retains (f : Frame) (a : AccessPath) :=
  preserved a.allocation.base f.body ∧ a.current f.after ∧ a.allocation.present f.after.shared

def modifies (r : Row) : Prop :=
  match r.op with
  | some (.write ..) | some (.release _) | some (.transfer _) | some (.relocate _) => True
  | _ => False

def unchangedThrough (xs : List Row) (a : AccessPath) :=
  ∀ x ∈ xs, modifies x → ∀ u ∈ x.routes, ¬u.descends a.localSlot

def releasesBefore (inner outer : Ref) (xs : List Row) :=
  ∃ pre step rest, xs = pre ++ step::rest ∧ released outer step ∧ once inner pre

def spends (f : Frame) (a : AccessPath) :=
  a.release f.before ∧ once a.allocation.base f.body ∧ ¬a.current f.after

def independent (xs : List AccessPath) :=
  (xs.map fun p => Production.origin p.allocation.base).Nodup

def handoff (f : Frame) (a : AccessPath) (v : Window) :=
  sameAllocation a.allocation.base v.base ∧ v.owns f.after.shared ∧
  ¬a.current f.after ∧ ∃ r ∈ f.body, r.op = some (.transfer a.allocation)

-- Two descriptors can be distinct fields of the same object. Reserve
-- their complete byte ranges, not merely the identity of the two names.
-- Independent payloads, in contrast, must not share an allocation.
def separateRanges (x y : Window) :=
  sameAllocation x.base y.base →
    x.base.offset + x.size ≤ y.base.offset ∨ y.base.offset + y.size ≤ x.base.offset

def slots (f : Frame) (d : Argument) :=
  ∀ y ∈ f.inputs, y.component ≠ d.component →
    (∀ p ∈ parts y, separateRanges d.path.allocation p.allocation) ∧
    (∀ v ∈ y.contents, ¬sameAllocation d.path.allocation.base v.base) ∧
    (∀ w ∈ d.contents,
      (∀ p ∈ parts y, ¬sameAllocation w.base p.allocation.base) ∧
      ∀ v ∈ y.contents, ¬sameAllocation w.base v.base)

def stock (h : Heap) (d : Argument) (xs : List Window) :=
  (∀ v ∈ xs, v.owns h.shared ∧ ¬sameAllocation d.path.allocation.base v.base) ∧
    xs.Pairwise fun u v => ¬sameAllocation u.base v.base

def install (f : Frame) (a : AccessPath) (dst : Component) (active : Prop) :=
  ∃ d ∈ f.inputs, d.component = dst ∧ d.path.allocation.mutable ∧
    d.path.current f.before ∧ d.path.allocation.present f.before.shared ∧
    0 < d.path.allocation.size ∧ slots f d ∧ retains f d.path ∧ stock f.before d d.contents ∧ stock f.after d d.finalContents ∧
    (dst.shape = .emptySlot → d.contents = []) ∧
    (active → ∃ v, handoff f a v ∧ d.finalContents = d.contents ++ [v]) ∧
    (¬active → d.finalContents = d.contents)

def take (f : Frame) (a : AccessPath) (dst : Option Component) (active : Prop) :=
  a.release f.before ∧ (¬active → retains f a) ∧
    match dst with
    | some d => install f a d active
    | none => active → spends f a ∨ ∃ out ∈ f.outputs, handoff f a out.2.allocation

def requirement (f : Frame) (x : Argument) (d : Contracts.Demand) : Prop :=
  let active := matchesGuard f.flag d.clause.test
  let a := x.path
  (∀ p ∈ parts x, p.current f.before ∧ p.allocation.present f.before.shared) ∧
  (d.clause.kind.linear → disjoint f.inputs x ∧ independent (parts x)) ∧
  (∀ test, d.clause.test = some test → ∃ o, f.flag = some o ∧ o.name = test.name) ∧
  match d.clause.kind with
  | .read => ∀ p ∈ parts x, retains f p ∧ unchangedThrough f.body p
  | .write => ∀ p ∈ parts x, retains f p ∧ p.allocation.mutable
  | .exclusive => retains f a ∧ a.allocation.mutable ∧ freeOfLoans f.before.shared a.allocation.base
  | .consume =>
      (∀ p ∈ parts x, p.release f.before ∧ (active → spends f p) ∧ (¬active → retains f p)) ∧
      (active → ∀ p ∈ x.rows, releasesBefore p.allocation.base a.allocation.base f.body)
  | .drain => retains f a ∧ ∀ p ∈ x.rows, spends f p
  | .take => take f a d.destination active
  | _ => False

-- A caller's owner does not descend from the callee's formal. A
-- competing access is an access to that allocation outside the
-- returned loan. Repeated accesses through the loan are permitted.
def conflict (originPath result : AccessPath) (exclusive : Bool) (x : Row) :=
  ends originPath.allocation.base x ∨
    (exclusive ∧ ∃ w, accessed x.op = some w ∧ sameAllocation w.base originPath.allocation.base ∧
      ∃ a ∈ x.routes, a.allocation = w ∧ ¬a.descends result.localSlot)

def possible (f : Frame) (choices : List Component) (v : AccessPath) :=
  ∃ x ∈ f.inputs, x.component ∈ choices ∧
    v.descends x.path.localSlot ∧ x.path.epoch = v.epoch ∧
    ∃ i n wr, x.path.allocation.project i n wr = some v.allocation

def promised (s : Summary) (f : Frame) (p : Promise) (y : AccessPath) :=
  y.current f.after ∧ y.allocation.present f.after.shared ∧
  match p.origin with
  | .owned =>
    y.allocation.owns f.after.shared ∧ (Pure.sourceOwner f.before f.after y.allocation ∨
      ∃ d ∈ s.demands, d.clause.kind = .take ∧ d.destination = none ∧
        matchesGuard f.flag d.clause.test ∧
        ∃ x ∈ f.inputs, x.component = d.input ∧ handoff f x.path y.allocation)
  | .view choices => possible f choices y ∧
      ∀ d ∈ s.demands, d.input ∈ choices → ∀ x ∈ f.inputs, x.component = d.input →
        loan y (conflict x.path y (d.clause.kind == .exclusive)) f.later

-- Facts about a single observed execution. The history starts in the
-- actual input heap and each next access sees the previous final heap.
-- A Segment supplies this chain. The converse is not assumed.
def finish (h : Heap) : List Row → Heap
  | [] => h
  | x::xs => finish x.after xs

def connected (h : Heap) : List Row → Prop
  | [] => True
  | x::xs => x.before = h ∧ (∀ a, x.op = some a → Vetting.legal h a) ∧ connected x.after xs

theorem chain {m : Flow.Machine} {locate : Resolve m} {q xs k}
    (ran : Segment locate q xs k) : connected q.1 xs ∧ finish q.1 xs = k.1 := by
  induction ran with
  | done => exact ⟨trivial,rfl⟩
  | more _ ok _ ih => exact ⟨⟨rfl,ok,ih.1⟩,ih.2⟩

-- The caller already owed the old prefix on entry. Exactly the newly
-- installed suffix joins the obligations from declared owned results.
def added (s : Summary) (d : Argument) : Pure.Ledger :=
  if s.demands.any (fun x => x.destination == some d.component) then
    (d.finalContents.drop d.contents.length).map fun w =>
      ⟨Production.origin w.base,d.component.binder⟩
  else []

def receipts (s : Summary) (f : Frame) : Pure.Ledger :=
  let owners := f.outputs.filter fun x =>
    s.returns.any fun p => p.result == x.1 && p.origin == .owned
  owners.map (fun (c,p) => Pure.Debt.mk (Production.origin p.allocation.base) c.binder) ++
    f.inputs.flatMap (added s)

-- Materialized inputs/results must correspond one-for-one to the
-- entire selected interface. No omitted path or duplicated destination.
structure Holds (s : Summary) (f : Frame) : Prop where
  executed : connected f.before f.body ∧ finish f.before f.body = f.after ∧ connected f.after f.later
  distinct : ((receipts s f).map Pure.Debt.generation).Nodup
  access : authorized (f.body ++ f.later)
  unique : (f.inputs.map Argument.component).Nodup ∧ (f.outputs.map Prod.fst).Nodup
  exhaustive : (∀ x ∈ f.inputs, ∃ d ∈ s.demands, d.input = x.component ∨ d.destination = some x.component) ∧
    (∀ y ∈ f.outputs, ∃ p ∈ s.returns, p.result = y.1)
  inputs : ∀ d ∈ s.demands, ∃ x ∈ f.inputs, x.component = d.input ∧ requirement f x d
  outputs : ∀ p ∈ s.returns, ∃ y, (p.result,y) ∈ f.outputs ∧ promised s f p y
  separate : independent ((f.outputs.filter fun x =>
    s.returns.any fun p => p.result == x.1 && p.origin == .owned).map Prod.snd)

-- A returning caller must also settle the received allocations. A
-- relocation changes their identity, so use the same ledger as local
-- named owners. A new onward transfer discharges only this activation.
def onward (state : Pure.Ledger) (r : Row) (next : Pure.Ledger) :=
  match r.op with
  | some (.release w) | some (.transfer w) => next = Pure.step state (.release w)
  | some (.relocate w) => ∃ v : Window, v.base.generation = r.before.next ∧
      v.owns r.after.shared ∧ next = Pure.step state (.grow w v)
  | _ => next = state

inductive Caller : Pure.Ledger → List Row → Pure.Ledger → Prop where
  | done (s) : Caller s [] s
  | more {s r t xs k} : onward s r t → Caller t xs k → Caller s (r::xs) k

def accounts (s : Summary) (f : Frame) (returned : List Window) :=
  ∃ unpaid, Caller (receipts s f) f.later unpaid ∧
    Pure.settled unpaid (returned.filter (Flow.endable (finish f.after f.later)))

theorem outstanding {debt tail} (active : Caller (debt::tail) [] []) : False := by
  cases active

def check (i : Contracts.Interface) (clauses : Annotation) (instances : Frame → Prop) :=
  ∃ s, Contracts.resolve i clauses = some s ∧ ∀ f, instances f → Holds s f

theorem onEveryExit {i cs instances} (ok : check i cs instances)
    {s} (bound : Contracts.resolve i cs = some s) {f} (actually : instances f) : Holds s f := by
  obtain ⟨s',bind,all⟩ := ok
  have eq := Option.some.inj (bind.symm.trans bound)
  exact eq ▸ all f actually

theorem borrowedCannotOwn {f : Frame} {x : AccessPath} {dst active}
    (move : take f x dst active) {w : Window} {i n wr}
    (view : w.project i n wr = some x.allocation) : False :=
  viewNotOwner view f.before.shared move.1.2.1

theorem failedTake {f : Frame} {x : AccessPath} {dst active}
    (move : take f x dst active) (no : ¬active) :
    x.current f.after ∧ ¬once x.allocation.base f.body :=
  ⟨(move.2.1 no).2.1,noRelease (move.2.1 no).1⟩

end Production.Standard.General.Agreement
