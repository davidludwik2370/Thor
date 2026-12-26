import P3Deployment

/- Source-level process operations. The compiled image and the Thor
   judgments are absent. A fault or divergence is observable defined
   behavior. Only the source rules may mark an operation undefined. -/
namespace Production.Standard.Final.Boundary.RustOps
open Production.Standard.Final.Boundary.Contracts
open Provision (Kit)
open PartC (Attempt Input Tree)
set_option autoImplicit false

inductive Step (σ : Type) where
  | next (event : Option Event) (after : σ)
  | exit (code : Int)
  | fault (why : String)
  | undefined

def legal {σ : Type} : Step σ → Bool
  | .undefined | .next (some (.exit _)) _ | .next (some (.fault _)) _ => false
  | _ => true

structure Machine where
  State : Type
  visible : State → Snapshot
  step : State → Step State → Prop
  -- Designate required alternatives only among actual paths.
  required : State → (Nat → Option State) → Trace → Prop

namespace Machine
variable (m : Machine)

inductive Reach (start : m.State) : m.State → Prop where
  | initial : Reach start start
  | advance {q r e} : Reach start q → m.step q (.next e r) → Reach start r

def Defined (start : m.State) : Prop :=
  ∀ q, m.Reach start q →
    (∃ op, m.step q op) ∧ ∀ op, m.step q op → legal op

-- Only a terminal transition may stop. Padding remains empty forever.
def frame (q : m.State) (e : Event) (r : m.State) : Frame :=
  ⟨m.visible q,e,m.visible r⟩

def emit (q : m.State) (event : Option Frame) (after : Option m.State) :
    Step m.State → Prop
  | .undefined => False
  | .exit n => event = some (m.frame q (.exit n) q) ∧ after = none
  | .fault why => event = some (m.frame q (.fault why) q) ∧ after = none
  | .next e r => legal (.next e r) ∧ after = some r ∧
      event = match e with
        | some msg => some (m.frame q msg r)
        | none => privateStep (m.visible q) (m.visible r)

def Path (start : m.State) (states : Nat → Option m.State) (raw : Trace) : Prop :=
  states 0 = some start ∧ ∀ i, match states i with
    | none => raw i = none ∧ states (i+1) = none
    | some q => ∃ op, m.step q op ∧ m.emit q (raw i) (states (i+1)) op

def outcomes (start : m.State) : Outcomes Trace where
  may t := ∃ states raw, m.Path start states raw ∧ Visible raw t
  must t := ∃ states raw, m.Path start states raw ∧ Visible raw t ∧ m.required start states raw

-- A build script has a stronger obligation than a running program.
-- Acc follows successors. It excludes infinite execution without fuel.
def Builds (read : m.State → Option Deployment.Expansion) (start : m.State)
    (product : Deployment.Expansion) : Prop :=
  m.Defined start ∧ Acc (fun r q => ∃ e, m.step q (.next e r)) start ∧
    ∀ q, m.Reach start q → ∀ op, m.step q op → match op with
      | .next .. => True
      | .exit 0 => read q = some product
      | _ => False

end Machine

-- Static Rust checks cannot see any later application argument or
-- scheduler choice. The same typed object determines all its executions.
inductive Source where
  | script (project : Deployment.Workspace)
  | binary (unit : Crate)

inductive Start where
  | script
  | application (installed : Tree) (attempt : Attempt) (input : Input)

structure Language where
  Object : Type
  elaborate : Kit → Source → Option Object
  machine : Object → Machine
  load : (obj : Object) → Start → Option (machine obj).State
  expansion : (obj : Object) → (machine obj).State → Option Deployment.Expansion

noncomputable def prepare (lang : Language) : Deployment.Prepare := by
  classical
  exact fun k project => do
    let obj ← lang.elaborate k (.script project)
    let first ← lang.load obj .script
    let result := (lang.machine obj).Builds (lang.expansion obj) first
    if h : ∃ unit, result unit ∧ ∀ other, result other → other = unit then
      some (Classical.choose h)
    else none

-- Successful script execution alone would require Cargo to build even
-- an ill-typed application. Check its own source before requiring an image.
def accepted (lang : Language) (k : Kit) (unit : Crate) : Option Crate := do
  let _ ← lang.elaborate k (.binary unit)
  return unit

noncomputable def resolve (lang : Language) (k : Kit) (files : Tree) (args : List String) :=
  (Deployment.resolve (prepare lang) k files args).bind (accepted lang k)

noncomputable def execution (lang : Language) (k : Kit) (unit : Crate) (files : Tree)
    (a : Attempt) (x : Input) : Option (Outcomes Trace) := by
  classical
  exact do
    let obj ← lang.elaborate k (.binary unit)
    let first ← lang.load obj (.application files a x)
    let m := lang.machine obj
    if m.Defined first ∧ (∃ t, (m.outcomes first).may t) then
      some (m.outcomes first)
    else none

end Production.Standard.Final.Boundary.RustOps
