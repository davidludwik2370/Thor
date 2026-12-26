import P3ExternalContracts

/- B9.3c. The source proof may reconstruct private evidence, never a
   different execution. One observer for the revision sees the request
   and the physical prefix. It has no access to future replies, private
   optimizer labels, expected judgments or a choice of machine. -/
namespace Production.Standard.Final.Boundary.Correspondence
open PartC (Platform Attempt Input Tree)
open Provision Provision.Process Production.Standard.Final.Boundary.Contracts
set_option autoImplicit false

-- Only these marks may be inserted. In particular issuing a runnable
-- image, printing a report and rewriting a file are real operations.
inductive Note where
  | select (s : External.Selection)
  | discard
  | beginVet (mains : Nat) (preflight : Bool)
  | evidence (item : Evidence)
  | dropVet

def signal : Note → External.Signal
  | .select s => .prepare s
  | .discard => .discard
  | .beginVet n b => .vet (.start n b)
  | .evidence item => .vet (.evidence item)
  | .dropVet => .vet .discard

def publicOp : External.Signal → External.Signal
  | .prepare _ | .discard => .internal
  | .vet (.printed _ body) => .vet (.printed false body)
  | .vet _ => .internal
  | op => op

abbrev Point := Snapshot × External.Signal

structure History where
  attempt : Attempt
  input : Input
  past : List (Point × External.Resume) := []

-- Finite insertions at each point. The Boolean reconstructs the private
-- startup check for an actual display. The body is never reconstructed.
abbrev Observer := History → Point → List Note × Bool

structure Pending where
  history : History
  notes : List Note
  startup : Bool

-- Do not feed the printed answer back into the evidence generator.
-- The renderer below still has to use the real report verbatim.
def point (v : ProcessView) (q : v.State) : Point :=
  let op := match v.current q with
    | .vet _ => External.Signal.internal
    | other => publicOp other
  (⟨v.files q,v.stdout q⟩,op)

def pending (o : Observer) (history : History) (now : Point) : Pending :=
  let (notes,startup) := o history now
  ⟨history,notes,startup⟩

def current (op : External.Signal) (state : Pending) : External.Signal :=
  match state.notes with
  | note::_ => signal note
  | [] => match publicOp op with
    | .vet (.printed _ body) => .vet (.printed state.startup body)
    | actual => actual

-- No fuel, alternate entry or substitute continuation. An inserted
-- note consumes no physical step. Children never enter the observer.
def annotated (h : Host) (o : Observer) : Host where
  view := {
    State := h.view.State × Option Pending
    files := fun s => h.view.files s.1
    stdout := fun s => h.view.stdout s.1
    current := fun (q,record) => match record with
      | none => publicOp (h.view.current q)
      | some r => current (h.view.current q) r
    resume := fun (q,record) reply => match record with
      | none => (h.view.resume q reply,none)
      | some r => match r.notes with
        | _::rest => (q,some {r with notes := rest})
        | [] =>
          let next := h.view.resume q reply
          let history := {r.history with past := (point h.view q,reply)::r.history.past}
          (next,some (pending o history (point h.view next)))
  }
  launch bytes files a x :=
    let (loaded,q) := h.launch bytes files a x
    (loaded,q,some (pending o ⟨a,x,[]⟩ (point h.view q)))
  application p image ctx := (h.application p image ctx,none)
  motion q tick := match tick with
    | .advance e next => next.2 = none ∧ h.motion q.1 (.advance e next.1)
    | .halt why shared => h.motion q.1 (.halt why shared)

def observed (w : World) (o : Observer) : World :=
  {w with host := annotated w.host o}

-- Track the selection at this invocation, even if the process later
-- replaces, edits or discards it. The physical transition (including
-- the cache delivery, child status or tool response) drives the prefix.
def update (op : External.Signal) (disk : Tree) (files : Option Tree) :=
  match op with
  | .prepare s => External.snapshot s disk
  | .discard => none
  | _ => files

inductive Prefix (w : World) (p : Platform) (x : Input) (initial : w.host.view.State) :
    Contracts.Cursor w → Option Tree → Prop where
  | start : Prefix w p x initial (some (initial,0)) none
  | next {q n files event after} :
    Prefix w p x initial (some (q,n)) files →
    step w p x.cwd (some (q,n)) event after →
    Prefix w p x initial after (update (w.host.view.current q) (w.host.view.files q) files)

end Production.Standard.Final.Boundary.Correspondence
