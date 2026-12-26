import StageHost
import MemoRead
import ExprRepeat
import ExitApply

namespace Practical.Joint
open PartC Production Production.Standard Production.Corrections
open ThorShipReads ThorShipStore Stage.HostTrace
set_option autoImplicit false

-- All dependencies of this packet must occur in this plan's actual read
-- trace. A disjoint edit need not leave the entire world unchanged.
structure EditRun where
  input : Input
  edits : Batch
  plan : Host.Plan
  effects : List Effect
  rt : Host.Runtime
  log : List Stage.HostTrace.Event
  disk : Journal.Disk
  program : Program Memo.Reply
  decode : Journal.Decode Memo.Reply
  slot : String
  raw : ThorInput.Bytes
  key : Key
  reply : Memo.Reply
  trace : Trace
  slots : Nat
  count : Nat

variable (e : EditRun)
def untouched (ws : Batch) : Query → Prop
  | .file d f => (d,f) ∉ ws.map address
  | _ => True

structure Prepared : Prop where
  accepted : Host.Accepted e.input.source e.plan e.effects e.rt
  observedPlan : observe e.input.source e.plan = some e.log
  existsOnDisk : e.disk.published e.slot = some e.raw
  decoded : e.decode e.raw = some (e.key,e.reply,e.trace)
  covers : ∀ q v, (q,v) ∈ e.trace → Stage.HostTrace.Event.read q v ∈ e.log
  disjoint : ∀ q v, Stage.HostTrace.Event.read q v ∈ e.log → untouched e.edits q
  provenance : Journal.sound e.program e.decode e.disk
  enough : e.count < 2^e.slots

def afterEdit := revised e.input e.edits

def Staged := fits (afterEdit e).source e.log ∧ e.log.flatMap emitted = e.effects
def Cached :=
    Journal.read e.decode e.disk e.slot e.key (afterEdit e).source = some e.reply ∧
    run (afterEdit e).source (e.program e.key) = some e.reply

def repeated (vs : ThorInput.Bytes) :=
  Expr.emit e.slots e.count (vs.map UInt8.ofNat) []

def Transformed :=
  (run (afterEdit e).source (e.program e.key)).map (fun a => repeated e a.result) =
    some (Expr.copies (e.reply.result.map UInt8.ofNat) e.count)

def Stable := revised (afterEdit e) e.edits = afterEdit e ∧
    Journal.read e.decode e.disk e.slot e.key (revised (afterEdit e) e.edits).source =
      some e.reply

theorem through_edit (p : Prepared e) : Staged e ∧ Cached e ∧ Transformed e ∧ Stable e := by
  obtain ⟨t,got,old,order⟩ := Stage.HostTrace.observed p.accepted
  rw [p.observedPlan] at got
  cases got
  have same : fits (afterEdit e).source e.log := by
    intro q v read
    have prev := old q v read
    have clear := p.disjoint q v read
    cases q <;> try exact prev
    exact (Editing.unchanged clear).trans prev
  have validAfter : valid (afterEdit e).source e.trace :=
    ThorShipReads.observed.mpr fun q v pair => same q v (p.covers q v pair)
  have hit : Journal.read e.decode e.disk e.slot e.key (afterEdit e).source = some e.reply := by
    simp [Journal.read,p.existsOnDisk,p.decoded,validAfter,guard]
  have fresh := Memo.exact_reply p.provenance hit
  have replay := Journal.equivalent p.provenance hit
  have stable := Exit.Apply.idempotent e.input e.edits
  refine ⟨⟨same,order⟩,⟨hit,replay⟩,?_,⟨stable,?_⟩⟩
  · unfold Transformed
    rw [← show repeated e ∘ Memo.Reply.result = (fun a => repeated e a.result) from rfl,
      ← Option.map_map]
    rw [fresh.1]
    simp [repeated,Expr.emitted _ _ _ _ p.enough]
  · exact (congrArg (fun x : Input => Journal.read e.decode e.disk e.slot e.key x.source)
      stable).trans hit

end Practical.Joint
