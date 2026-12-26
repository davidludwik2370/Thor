import P3GeneralPackage
import P3GeneralOutcomes
import P3GeneralTyped

/- Apply the resolved rules to whole requests. A program specifies the
   entry trees and retained declarations, not an executable body table.
   At a valid leaf derive both the command behavior and the access model.
   File selection, host work and graph discovery may precede that leaf. -/
namespace Production.Standard.General.Reference
open PartC Reviewed Source
set_option autoImplicit false
variable {α : Type}

structure Program (α : Type) where
  width : Nat
  positive : 0 < width
  encode : List α → List Value
  api : Public
  required : Context → Observation → Prop
  domain : Context → Prop
  entries : Entries α
  entryRules : Rules α
  prepared : Prepared entryRules domain entries
  defs : Package.Declarations α
  rules : Package.Dictionary α
  covered : Package.Covered defs rules

namespace Program
variable (p : Program α)
def frame : Control.Project α :=
  ⟨p.width,p.positive,fun _ => none,fun _ => none,p.encode⟩
def selected := selectAll {p.frame with table := Package.byRule p.covered} p.entryRules p.entries
def source := evaluateAll {p.frame with table := Package.canonical p.defs} p.entries
def plan := p.selected.plan p.api p.required
def semantics (effects : List Effect) :=
  Flow.behavior p.source.machine p.api p.required effects

theorem same : p.selected = p.source := Package.assemble p.covered p.prepared p.frame
theorem admissible (c) : p.selected.entry c = none ↔ ¬p.domain c :=
  total p.prepared _ c
theorem outcome (w effects) :
    Flow.resolve w effects p.plan = some (.valid (p.semantics effects)) ∧
    (p.semantics effects).memory = Flow.memory p.selected.machine :=
  Package.commands p.covered p.prepared p.frame p.api p.required w effects
end Program

-- Keep plans that still depend on a supplied operation dictionary
-- distinct from the fixed scalar, storage and callback interpretation.
-- Every accepting branch of a fixed plan must use the fixed interpreter.
inductive Domain where
  | fragments (α : Type)
  | core

open Resolved.Core in
structure Main where
  files : Files
  root : Callee
  api : Public
  required : Context → Observation → Prop
  ready : formed files root

namespace Main
open Resolved.Core
variable (m : Main)

def project := Resolved.Core.main m.files m.root
theorem linked : assembled m.files m.root = some m.project := by
  have formedOK := m.ready
  simp only [formed,Bool.and_eq_true] at formedOK
  simp [assembled,formedOK.1.1,project]
theorem body {d} (h : d ∈ m.files.flatten) : shapeCheck m.files d :=
  checkedBody m.ready h
theorem fixed {k} (used : k ∈ Resolved.Core.required m.files m.root) :
    ∃ d, Linking.candidates (Resolved.graph operations m.files) k = [d] ∧
      d.header.key = k ∧ m.project.table k = some d.activate :=
  selection m.linked used
end Main

inductive Terminal : Domain → Type 1 where
  | package {β : Type} (p : Program β) : Terminal (.fragments β)
  | fixed (m : Main) : Terminal .core

namespace Terminal
variable {mode : Domain}
def plan : Terminal mode → Flow.Plan
  | .package p => p.plan
  | .fixed m => m.project.plan m.api m.required
def semantics : Terminal mode → List Effect → Behavior
  | .package p => p.semantics
  | .fixed m => Flow.behavior m.project.machine m.api m.required
def machine : Terminal mode → Flow.Machine
  | .package p => p.selected.machine
  | .fixed m => m.project.machine
theorem outcome (p : Terminal mode) (w effects) :
    Flow.resolve w effects p.plan = some (.valid (p.semantics effects)) ∧
    (p.semantics effects).memory = Flow.memory p.machine := by
  cases p with
  | package p => exact p.outcome w effects
  | fixed m => exact Control.Project.delivery m.project m.api m.required w effects
end Terminal

variable {mode : Domain}

-- The reader still owes the actual elaboration and all rejections.
-- In particular, no terminal success is allowed without a typed root
-- for every admitted context and every body in the selected table.
inductive FromRules (mode : Domain) : Flow.Plan → Prop where
  | program (p : Terminal mode) : FromRules mode p.plan
  | reject (first more) : FromRules mode (.reject first more)
  | ask {q k} : (∀ v, FromRules mode (k v)) → FromRules mode (.ask q k)
  | graph {root imports k} : (∀ v, FromRules mode (k v)) → FromRules mode (.graph root imports k)
  | demand {kind site job k} : (∀ vs s, FromRules mode (k vs s)) →
      FromRules mode (.demand kind site job k)

-- Trace the actual choices, including the sequence of host effects.
inductive Reaches (w : ThorShipReads.World) (p : Terminal mode) (all : List Effect) :
    Flow.Plan → List Effect → Prop where
  | done : Reaches w p all p.plan all
  | ask {q k es} : Reaches w p all (k (w q)) es → Reaches w p all (.ask q k) es
  | graph {root edges k es} : Reaches w p all (k (Discovery.discover w edges root)) es →
      Reaches w p all (.graph root edges k) es
  | demand {mode site job k z vs es} : Host.Process.result job = some z →
      Host.answer mode z.reason = some vs → Reaches w p all (k vs z.final) (es ++ z.effects) →
      Reaches w p all (.demand mode site job k) es

variable {w : ThorShipReads.World} {plan : Flow.Plan} {es : List Effect} {b : Behavior}

theorem extract (built : FromRules mode plan) (ok : Flow.resolve w es plan = some (.valid b)) :
    ∃ (p : Terminal mode) (all : List Effect), Reaches w p all plan es ∧ b = p.semantics all := by
  induction built generalizing es with
  | program p =>
    rw [(p.outcome w es).1] at ok
    cases ok
    exact ⟨p,es,.done,rfl⟩
  | reject => simp [Flow.resolve] at ok
  | ask _ ih =>
    rw [Flow.resolve] at ok
    obtain ⟨p,all,path,same⟩ := ih _ ok
    exact ⟨p,all,.ask path,same⟩
  | graph _ ih =>
    rw [Flow.resolve] at ok
    obtain ⟨p,all,path,same⟩ := ih _ ok
    exact ⟨p,all,.graph path,same⟩
  | @demand mode site job k _ ih =>
    rw [Flow.resolve] at ok
    cases hit : Host.Process.result job with
    | none => simp [hit] at ok
    | some z =>
      cases ans : Host.answer mode z.reason with
      | none => simp [hit, ans, Flow.badJob] at ok
      | some vs =>
        simp only [hit,ans] at ok
        obtain ⟨p,all,path,same⟩ := ih vs z.final ok
        exact ⟨p,all,.demand hit ans path,same⟩

theorem follows {p : Terminal mode} {all} (path : Reaches w p all plan es) :
    Flow.resolve w es plan = some (.valid (p.semantics all)) := by
  induction path with
  | done => exact (p.outcome w all).1
  | ask | graph => rwa [Flow.resolve]
  | demand hit ans _ ih => simp only [Flow.resolve,hit,ans,ih]

-- No arbitrary completion of an unsupported source can contribute a
-- runtime or a verdict here. The premise concerns the exact admitted
-- request, not a different profile with the same entry spelling.
theorem ordinary {env host request input} {read : Extension.Reader}
    (entry : Scope.Entry env host request input)
    (found : read host (canonical input) = some plan) (built : FromRules mode plan)
    (rest : Flow.Source) :
    language env (Extension.applyTo read rest) host request =
        some (input.settings host,.valid b) ↔
      ∃ (p : Terminal mode) (all : List Effect), Reaches (Physical.effective request) p all plan [] ∧
        b = p.semantics all ∧ b.memory = Flow.memory p.machine := by
  constructor
  · intro answer
    rw [language, Flow.selected entry] at answer
    simp only [Extension.applyTo,found,Option.getD_some] at answer
    obtain ⟨d,ok,e⟩ := Option.map_eq_some_iff.mp answer
    cases e
    obtain ⟨p,all,path,rfl⟩ := extract built ok
    exact ⟨p,all,path,rfl,(p.outcome (Physical.effective request) all).2⟩
  · rintro ⟨p,all,path,rfl,_⟩
    exact delivered entry (decided.mpr ⟨_,found,follows path⟩) rest

-- On this domain there is no supplied interpreter for operation nodes.
-- This fixes the scalar/control semantics only. Creating these trees from
-- source, checking permissions and establishing the interface remain due.
theorem fixedMeaning {env host request input} {read : Extension.Reader}
    (entry : Scope.Entry env host request input)
    (found : read host (canonical input) = some plan) (built : FromRules .core plan)
    (rest : Flow.Source)
    (answer : language env (Extension.applyTo read rest) host request =
        some (input.settings host,.valid b)) :
    ∃ (m : Main) (all : List Effect),
      Reaches (Physical.effective request) (.fixed m) all plan [] ∧
      b = Flow.behavior m.project.machine m.api m.required all ∧
      b.memory = Flow.memory m.project.machine ∧
      (∀ d ∈ m.files.flatten, Resolved.Core.shapeCheck m.files d) ∧
      ∀ k ∈ Resolved.Core.required m.files m.root,
        ∃ d, Linking.candidates (Resolved.graph Resolved.Core.operations m.files) k = [d] ∧
          d.header.key = k ∧ m.project.table k = some d.activate := by
  obtain ⟨p,all,path,sem,mem⟩ := (ordinary entry found built rest).mp answer
  cases p with
  | fixed m => exact ⟨m,all,path,sem,mem,fun _ h => m.body h,fun _ h => m.fixed h⟩

-- A failed shape check leaves this route open. It cannot on its own
-- manufacture a rejection or a default executable.
def prepare (files : Resolved.Core.Files) (root : Callee) (api : Public)
    (required : Context → Observation → Prop) : Option Main :=
  if h : Resolved.Core.formed files root then some ⟨files,root,api,required,h⟩ else none

theorem preparedExactly (files root api required) :
    (prepare files root api required).isSome ↔ Resolved.Core.formed files root := by
  unfold prepare
  split <;> simp_all

theorem preparedProgram {files root api required m}
    (ok : prepare files root api required = some m) :
    m.files = files ∧ m.root = root ∧ m.api = api ∧ m.required = required ∧
    FromRules .core (m.project.plan api required) := by
  unfold prepare at ok
  split at ok
  · rename_i ready
    cases ok
    exact ⟨rfl,rfl,rfl,rfl,.program (.fixed ⟨files,root,api,required,ready⟩)⟩
  · contradiction

end Production.Standard.General.Reference
