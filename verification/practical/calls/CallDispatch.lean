import CallResume
import CallSource

namespace Practical.Calls.Dispatch
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Practical.Cleanup History Safety Program Flow
set_option autoImplicit false

-- Only the memory representations below are interpreted by this adapter.
-- Never let an empty return silently satisfy an owner-returning signature.
def inputOK (arg : Linking.Formal Ground) (h : Handle) : Bool :=
  match arg.param.type with
  | .slice (.native name) => name == "u8" &&
      (arg.param.permission != .writable || h.window.mutable)
  | _ => false

def outputOK (r : General.Result Ground) (v : Value) : Bool :=
  match r.type with
  | .slice (.native name) => name == "u8" && v.ty == "owner" &&
      v.references.map Prod.fst == [0]
  | .native name => name == "bool" && v.ty == "scalar" && v.references.isEmpty &&
      (v.bits == [0] || v.bits == [1])
  | _ => false

def outputs (h : Linking.Head Ground) (vs : List Value) :=
  h.outputs.length == vs.length && (h.outputs.zip vs).all fun (r,v) => outputOK r v

def shape (h : Linking.Head Ground) (x : Activation.Input) (f : Activation.Code) :=
  (h.inputs.zip x.args).all (fun (a,v) => inputOK a v) &&
    Scan.all {Activation.scan x f with result := fun _ => outputs h} f.fuel (Activation.start x f)

-- Recheck on this invocation, after argument evaluation. Each caller
-- continuation sees the returned storage of the selected body only.
def check (cat : Graph.Catalog Activation.Code) (u : Graph.Use) (x : Activation.Input)
    (cont : Resume.Caller) (ban := false) :=
  Activation.usable cat x u &&
    Targets.verify u.active u.guarded u.env u.expr fun k =>
      (Graph.find cat k).any fun row => shape (Graph.head cat row) x row.code &&
        Resume.verify x row.code cont ban

variable {cat : Graph.Catalog Activation.Code} {u : Graph.Use}
    {x : Activation.Input} {cont : Resume.Caller} {ban : Bool}
    {k : Callee}

theorem selected (ok : check cat u x cont ban) (active : u.active)
    (actual : Targets.Eval u.env u.expr (some k)) :
    ∃ node, Graph.find cat k = some node ∧ node.key = k ∧ node.family = u.family ∧
      (Graph.head cat node).inputs.length = x.args.length ∧ shape (Graph.head cat node) x node.code ∧
      Resume.verify x node.code cont ban := by
  obtain ⟨typed,valid⟩ := Bool.and_eq_true_iff.mp ok
  unfold Activation.usable at typed
  rw [active] at typed valid
  have ready := Targets.invoke typed actual
  have found := Targets.invoke valid actual
  cases hit : Graph.find cat k with
  | none => rw [hit] at ready; contradiction
  | some node =>
    rw [hit] at found
    simp only [hit,Option.any,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ready
    exact ⟨node,rfl,(Graph.unique hit).2.1,ready.1,ready.2,Bool.and_eq_true_iff.mp found⟩

theorem resultShape (ok : check cat u x cont ban) (active : u.active)
    (actual : Targets.Eval u.env u.expr (some k)) {node}
    (hit : Graph.find cat k = some node) {log q i vs}
    (ran : Safety.Recorded labels (Activation.start x node.code) log q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    outputs (Graph.head cat node) vs := by
  obtain ⟨_,chosen,_,_,_,typed,_⟩ := selected ok active actual
  cases chosen.symm.trans hit
  exact Scan.result (Bool.and_eq_true_iff.mp typed).2 ran done

-- Every attempted move of every accepted target, including a prefix
-- where that target never returns. Preserve the stored epoch of an alias.
theorem access (ok : check cat u x cont ban) (active : u.active)
    (actual : Targets.Eval u.env u.expr (some k)) {node}
    (hit : Graph.find cat k = some node) {log t e}
    (ran : Safety.Recorded labels (Activation.start x node.code) log t)
    (tried : Tried machine t e) :
    (∀ a, e.access = some a → Vetting.legal t.1 a) ∧
    (∀ a ∈ labels.paths t e, a.current t.1) ∧
    (ban → t.1.next = e.after.1.next) := by
  obtain ⟨_,chosen,_,_,_,_,verified⟩ := selected ok active actual
  cases chosen.symm.trans hit
  have yes := (Bool.and_eq_true_iff.mp verified).1
  have step := Review.attempted (Activation.checked yes) ran tried
  exact ⟨step.1,step.2,fun flag => Activation.noGrowth (flag ▸ yes) ran tried⟩

theorem transfer (ok : check cat u x cont ban) (active : u.active)
    (actual : Targets.Eval u.env u.expr (some k)) {node}
    (hit : Graph.find cat k = some node) {log q i vs}
    (ran : Safety.Recorded labels (Activation.start x node.code) log q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ c, (Activation.review x node.code).output q vs = some c ∧
      Functions.ReturnFrame x.heap (Publication.deliver c) ∧
      Safety.correct labels (Activation.start x node.code) q log vs (Publication.deliver c) ∧
      ∀ later t j ys, Safety.Recorded labels (Resume.resume cont c) later t →
        perform machine t.1 (machine.next t.2 j) = .inl (.returned ys) →
        ∃ out, (Resume.policy cont).output t ys = some out ∧
          ∀ path ref, At c.caller c.results path ref →
            Spec.Custody.owed c.caller (later.map Prod.fst) (Custody.escaping out) (origin ref) := by
  obtain ⟨_,chosen,_,_,_,_,verified⟩ := selected ok active actual
  cases chosen.symm.trans hit
  obtain ⟨c,got,frame,paid,settles⟩ := Resume.resumed verified ran done
  refine ⟨c,got,frame,paid,?_⟩
  intro later t j ys rest finish
  obtain ⟨out,sent,all⟩ := Resume.remaining settles rest finish
  refine ⟨out,sent,?_⟩
  intro path ref reachable
  obtain ⟨debt,charge,eq⟩ := Resume.imported cont c paid.2.2 reachable
  rw [← eq]
  exact all debt charge

end Practical.Calls.Dispatch
