import FnSegment
import FnChoices
import CallLedger

namespace Practical.CheckedFn.Splice
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Flow History Safety Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Calls
set_option autoImplicit false

-- A cut at an invocation is not a successful return. The caller
-- finishes its argument block, then dispatches and resumes. The code
-- following dispatch and the argument places belong to the source.
structure Script where
  before : Cmd
  use : Graph.Use
  site : Ledger.Site
  cat : Graph.Catalog Activation.Code
  fuel : Nat := 64

def start (f : Script) (x : Activation.Input) := beginAt x.heap (Activation.store x.args) f.before

def join (f : Script) (h : Heap) (q : Config machine) (ds : Pure.Ledger) :
    Option (Activation.Input × Resume.Caller) := do
  let s := (show Program.State from q.2).data
  let vs ← f.site.inputs.mapM (fetch s)
  return (⟨q.1,vs⟩,⟨h,ds,s,f.site.dest,f.site.rest,f.site.fuel,f.site.copy⟩)

-- Never execute the call after an explicit early return from the
-- argument block. Only fallthrough is a call boundary here.
def atCut (q : Config machine) :=
  match edge q.2 false with
  | .finish .next => true
  | _ => false

-- A closed expression known to contain only nil is diagnosed.
-- A runtime argument is different, even on entry with a nil value.
def knownNil (u : Graph.Use) := Targets.walk [] u.expr Option.isNone

def dispatch (f : Script) (h : Heap) : Segment.EndAt machine := fun q ds vs =>
  (atCut q && vs.isEmpty && !knownNil f.use) && (join f h q ds).any fun (arg,k) =>
    f.use.active && Dispatch.check f.cat f.use arg k

def check (f : Script) (x : Activation.Input) :=
  x.args.zipIdx.all (fun (v,i) => Loans.available x.heap (path (.local i) v)) &&
  Segment.run (plan x.heap false) x.heap (dispatch f x.heap) f.fuel (start f x) []

variable {f : Script} {x arg : Activation.Input} {k : Resume.Caller} {xs : Safety.Trace}
    {q : Config machine} {i : Nat} {vs : List Value}

def reaches (f : Script) (x : Activation.Input) (xs : Safety.Trace) (q : Config machine) :=
  Segment.Raw (plan x.heap false) (start f x) xs q

theorem inputs (ok : check f x) {v i} (pos : (v,i) ∈ x.args.zipIdx) :
    (path (.local i) v).current x.heap ∧ v.window.present x.heap.shared :=
  Loans.live.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ pos)

theorem before (ok : check f x) (ran : reaches f x xs q) :
    Functions.preserves x.heap q.1 ∧
    ∀ e, Tried machine q e → Segment.permission (plan x.heap false) x.heap q e :=
  let good := Segment.prefixSafe (Bool.and_eq_true_iff.mp ok).2 ran
  ⟨good.1,good.2.1⟩

structure Bound (f : Script) (x : Activation.Input) (xs : Safety.Trace) (q : Config machine)
    (arg : Activation.Input) (k : Resume.Caller) : Prop where
  reachedCut : atCut q
  dynamic : knownNil f.use = false
  recorded : Safety.Recorded labels (start f x) xs q
  prepared : Ledger.prepare x.heap xs q f.site = some (arg,k)
  active : f.use.active
  passed : Dispatch.check f.cat f.use arg k

theorem linked (ok : check f x) (ran : reaches f x xs q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ a cont, Bound f x xs q a cont := by
  have test := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨left,paid,endAt⟩ := Segment.returned test ran done
  have dispatched := (Bool.and_eq_true_iff.mp endAt).2
  cases h : join f x.heap q left with
  | none => rw [h] at dispatched; contradiction
  | some pair =>
    obtain ⟨a,cont⟩ := pair
    rw [h] at dispatched
    obtain ⟨active,passed⟩ := Bool.and_eq_true_iff.mp dispatched
    obtain ⟨fellThrough,dynamic⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp endAt).1
    refine ⟨a,cont,(Bool.and_eq_true_iff.mp fellThrough).1,by simpa using dynamic,(Segment.reached test ran).1,?_,active,passed⟩
    simp only [Ledger.prepare,paid,bind,Option.bind]
    exact h

theorem exact (bound : Bound f x xs q arg k) :
    arg.heap = q.1 ∧ k.entry = x.heap ∧ k.saved = (show Program.State from q.2).data ∧
      f.site.inputs.mapM (fetch k.saved) = some arg.args ∧
      ledger x.heap [] xs = some k.pending := Ledger.exactEntry bound.prepared

-- A nil choice takes a mandatory stopping edge before any child is
-- entered. Every other runtime choice checks the corresponding body.
def selected (f : Script) (v : Option Callee) :=
  Choices.Select (Choices.choices f.use.env f.use.expr) v

theorem alternatives (bound : Bound f x xs q arg k) (v : Option Callee) :
    selected f v ↔ Targets.Eval f.use.env f.use.expr v := by
  have verify := (Bool.and_eq_true_iff.mp bound.passed).2
  rw [bound.active] at verify
  simp only [Targets.verify,Bool.not_true,Bool.false_or] at verify
  exact Choices.exactTargets verify

theorem nullable (bound : Bound f x xs q arg k) (pick : selected f none) :
    f.use.guarded := by
  have verify := (Bool.and_eq_true_iff.mp bound.passed).2
  rw [bound.active] at verify
  exact Targets.nil verify ((alternatives bound _).mp pick)

def route (f : Script) (v : Option Callee) : Stop ⊕ Callee :=
  match v with
  | none => .inl (if f.use.guarded then .trapped defaultSite "nil callback" else .failed "unguarded")
  | some key => .inr key

theorem nilStops (bound : Bound f x xs q arg k) (pick : selected f none) :
    route f none = .inl (.trapped defaultSite "nil callback") := by
  simp [route,nullable bound pick]

theorem target (bound : Bound f x xs q arg k) {key} (pick : selected f (some key)) :
    ∃ r, Graph.find f.cat key = some r ∧ r.key = key ∧ r.family = f.use.family ∧
      (Graph.head f.cat r).inputs.length = arg.args.length ∧
      Dispatch.shape (Graph.head f.cat r) arg r.code ∧ Resume.verify arg r.code k false ∧
      Functions.PureBody (Activation.body arg r.code) ∧
      ∀ v j, (v,j) ∈ arg.args.zipIdx →
        Functions.validArgument (Activation.body arg r.code) (Activation.start arg r.code)
          r.code.inspected v.window := by
  obtain ⟨r,hit,same,family,len,shape,good⟩ :=
    Dispatch.selected bound.passed bound.active ((alternatives bound _).mp pick)
  have checked := (Bool.and_eq_true_iff.mp good).1
  exact ⟨r,hit,same,family,len,shape,good,Activation.pureBody checked,
    fun _ _ pos => (Activation.valid checked pos).1⟩

end Practical.CheckedFn.Splice
