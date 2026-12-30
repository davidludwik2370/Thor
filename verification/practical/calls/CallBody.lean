import CallScan
import CallGraph
import CleanupInvariant
import CleanupEmit

namespace Practical.Calls.Activation
open PartC Production Production.Standard Production.Standard.General
open History Safety Flow Practical.Cleanup Program Linking
set_option autoImplicit false

-- Inputs are already ordered, converted, and expanded. The handle carries
-- the observed epoch, including for a view with no release authority.
structure Code where
  cmd : Cmd
  copy : Bool := false
  inspected : Bool := true
  fuel : Nat := 64

structure Input where
  heap : Heap
  args : List Handle

def store (args : List Handle) : Program.Store :=
  {slots := args.zipIdx.map fun (v,i) => (Place.local i,v)}

def start (x : Input) (f : Code) := beginAt x.heap (store x.args) f.cmd
def review (x : Input) (f : Code) := plan x.heap f.copy
def scan (x : Input) (f : Code) : Scan.Test machine :=
  ⟨(review x f).fork,(review x f).covers,fun _ _ => true,fun _ _ => true⟩

def body (x : Input) (f : Code) :=
  Review.body (review x f) (fun q => q = start x f)

def accepts (x : Input) (ban : Bool) (f : Code) :=
  (Review.check (review x f) x.heap f.fuel (start x f) [] &&
    x.args.zipIdx.all (fun (v,i) => Scan.valid (scan x f) f.fuel (start x f)
      f.inspected (path (.local i) v))) &&
    (!ban || Scan.all (Scan.quiet (scan x f)) f.fuel (start x f))

variable {x : Input} {f : Code} {ban : Bool}

theorem checked (ok : accepts x ban f) :
    Review.check (review x f) (start x f).1 f.fuel (start x f) [] :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem valid (ok : accepts x ban f) {v i} (pos : (v,i) ∈ x.args.zipIdx) :
    Functions.validArgument (body x f) (start x f) f.inspected v.window ∧
    ((path (.local i) v).current x.heap ∧ v.window.present x.heap.shared ∨
      f.inspected ∧ Functions.untouched (body x f) (start x f) v.window.base) := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact Scan.argument (b := body x f) (p := scan x f) (q := start x f)
    (a := path (.local i) v) (List.all_eq_true.mp all (v,i) pos)

theorem noGrowth (ok : accepts x true f) {xs t}
    (ran : Safety.Recorded labels (start x f) xs t) {e} (hit : Tried machine t e) :
    t.1.next = e.after.1.next := by
  have quiet : Scan.all (Scan.quiet (scan x f)) f.fuel (start x f) :=
    (Bool.and_eq_true_iff.mp ok).2
  exact Scan.generation quiet ran hit

theorem pureBody (ok : accepts x ban f) : Functions.PureBody (body x f) := by
  refine Review.pureBody (p := review x f) (entry := fun q => q = start x f) ⟨_,rfl⟩ ?_
  rintro q rfl
  exact ⟨_,Review.finite (checked ok)⟩

-- Body families are instantiated on the actual entry, never on the
-- caller's heap from an earlier argument expression.
variable {cat : Graph.Catalog Code} {root k : Callee}

theorem assembled (ok : Graph.validate cat (accepts x) ban root) (types : Graph.slots cat) :
    Functions.obligations (Graph.model cat (body x)) root :=
  Graph.assembled ok types (fun _ h => pureBody h)

def usable (c : Graph.Catalog Code) (arg : Input) (u : Graph.Use) :=
  Targets.verify u.active u.guarded u.env u.expr fun j =>
    (Graph.find c j).any fun node =>
      node.family == u.family && decide ((Graph.head c node).inputs.length = arg.args.length)

theorem admitted {u : Graph.Use} (ok : Graph.validate cat (accepts x) ban root)
    (enough : usable cat x u) (active : u.active) (actual : Targets.Eval u.env u.expr (some k))
    (serial : Nat) :
    ∃ node locals, Graph.find cat k = some node ∧ node.key = k ∧ node.family = u.family ∧
      (Graph.head cat node).enter x.args serial = some locals ∧
      locals.map Linking.Input.value = x.args ∧
      (∀ l ∈ locals, l.storage = slot (l.formal.binder,k.2) false serial) ∧
      accepts x ban node.code ∧ Functions.PureBody (body x node.code) := by
  unfold usable at enough
  rw [active] at enough
  have found := Targets.invoke enough actual
  cases hit : Graph.find cat k with
  | none => rw [hit] at found; contradiction
  | some node =>
    simp only [hit,Option.any,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at found
    have key := (Graph.unique hit).2.1
    have good := (Graph.localChecks ok hit).1
    have enter : ∃ ls, (Graph.head cat node).enter x.args serial = some ls :=
      by simp [Head.enter,found.2]
    obtain ⟨ls,h⟩ := enter
    refine ⟨node,ls,rfl,key,found.1,h,(passed h).2.1,?_,good,pureBody good⟩
    intro l mem
    have saved := (passed h).2.2 l mem
    simpa only [Graph.head,key] using saved

end Practical.Calls.Activation
