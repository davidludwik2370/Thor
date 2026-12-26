import P3GeneralSourceCalls

/- Local equations can be built bottom-up. Assign positions only after
   all implicit operations and operand groups have been selected. -/
namespace Production.Standard.General.Source.Equations
open PartC Control
set_option autoImplicit false

abbrev Operation (ρ α : Type) := ρ → Mixed.Owner → List (Term α) → Term α

inductive Layout (ρ α : Type) where
  | node (here : Occurrence) (out : Wiring.Pack) (law : Operation ρ α) (children : List (Layout ρ α))

namespace Layout
variable {ρ α : Type}

def result : Layout ρ α → Wiring.Pack
  | .node _ out _ _ => out

def form : Layout ρ α → List Nat → Wiring.Form
  | .node o out _ xs,p =>
    let fs := (xs.map form).mapIdx fun i f => f (i :: p)
    .atUse {o with position := p} (fs.map Wiring.output) out fs

def locate (root : Layout ρ α) : List Nat → Option (Layout ρ α)
  | [] => some root
  | i::p => do
    let .node _ _ _ xs ← locate root p
    xs[i]?

def rule (root : Layout ρ α) (env : ρ) : Rule α := fun owner o _ _ args => do
  let .node label _ law _ ← root.locate o.position
  guard (o == {label with position := o.position})
  return law env owner args

@[simp] theorem original (x : Layout ρ α) (p) : Mixed.position (x.form p) = p := by
  cases x; rw [form]; rfl

@[simp] theorem output (x : Layout ρ α) (p) : Wiring.output (x.form p) = x.result := by
  cases x; rw [form]; rfl

theorem positions (x : Layout ρ α) (p) : Mixed.branches (x.form p) := by
  cases x with
  | node o out law xs =>
    rw [form,Mixed.branches,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    constructor
    · apply List.ext_getElem
      · simp
      · intro i hl hr
        simp
    · intro valid mem
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
      simp only [List.length_map,List.length_mapIdx] at h
      simp only [List.getElem_map,List.getElem_mapIdx,id_eq]
      exact positions xs[i] (i :: p)
termination_by sizeOf x
decreasing_by
  have hi : i < xs.length := by simpa using h
  have small : sizeOf xs[i] < sizeOf xs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  rw [Layout.node.sizeOf_spec]
  omega

theorem positioned (x : Layout ρ α) : Mixed.positioned (x.form []) := by
  simp [Mixed.positioned,x.positions]

-- Local conditions have no global rule or supplied node dictionary.
inductive Valid (files : List Frontend.Unit) (cmd : Argv.Command) : Layout ρ α → Prop where
  | node {o : Occurrence} {out law xs owner} :
      FileRules.atSite files o.atSource = some o.source →
      admissible o → Mixed.route cmd o = some owner →
      (∀ child ∈ xs, Valid files cmd child) →
      Valid files cmd (.node o out law xs)

variable {files : List Frontend.Unit} {cmd : Argv.Command} {x : Layout ρ α}

theorem covered (valid : Valid files cmd x) (env : ρ) (root : Layout ρ α) (p)
    (atPath : root.locate p = some x) : Covered files cmd (root.rule env) (x.form p) := by
  induction valid generalizing p with
  | @node o out law xs owner file allows route _ ih =>
    rw [form]
    refine .node _ file allows route ?_ ?_
    · intro args _
      simp [rule,atPath,guard]
    · intro child mem
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
      simp only [List.length_map,List.length_mapIdx] at h
      simp only [List.getElem_mapIdx,List.getElem_map]
      apply ih _ (List.getElem_mem h)
      simp [locate,atPath,h]

theorem assembled (valid : Valid files cmd x) (env : ρ) :
    ∃ tree, Specified files cmd (x.rule env) (derive (x.rule env) (x.form [])) (x.form []) tree :=
  assemble x.positioned (covered valid env x [] rfl)

-- Keep the activation out of the static tree. Re-entry can change
-- the values and the storage serial, never the selected source wiring.
structure Activation (α : Type) where
  site : Site
  locals : Resolved.Env α
  serial : Nat
  -- Completed host jobs are immutable across activations and lexical slots.
  early : List (Site × List α)

abbrev Plan (α : Type) := Layout (Activation α) α

-- Global storage comes after the activation's own formal slots. It is
-- part of the frame, never an extra argument or part of the signature.
def withStorage (ambient : Resolved.Env α) (early : List (Site × List α)) {plan : Plan α} (ok : Valid files cmd plan)
    (head : Linking.Head Ground)
    (same : plan.result = head.signature.results.map (fun t => (t,.value))) :
    Procedure α files cmd where
  head := head
  form := plan.form []
  placed := plan.positioned
  output := by simp [same]
  rules := fun p inputs n => plan.rule ⟨p,inputs.map (fun x => (x.storage,x.value)) ++ ambient,n,early⟩
  covers := fun _ _ _ _ _ => covered ok _ plan [] rfl

def specialized (early : List (Site × List α)) {plan : Plan α} (ok : Valid files cmd plan)
    (head : Linking.Head Ground)
    (same : plan.result = head.signature.results.map (fun t => (t,.value))) :=
  withStorage [] early ok head same

def procedure {plan : Plan α} (ok : Valid files cmd plan)
    (head : Linking.Head Ground)
    (same : plan.result = head.signature.results.map (fun t => (t,.value))) :=
  specialized [] ok head same

-- Validate tags and source identities once when composing children.
-- Some value conversions have the same representation but require a
-- source-level permission proof. Keep the source slot and expected
-- interface until lexical binding and the body check can settle them.
inductive Origin where
  | localSlot (key : Callee)
  | declaration (key : Callee)
  | result (provider : Site)
  deriving DecidableEq

structure Transfer where
  atUse : Site
  origin : Origin
  offered : Signature Ground
  requested : Signature Ground

structure Checked (ρ α : Type) (files : List Frontend.Unit) (cmd : Argv.Command) where
  val : Layout ρ α
  property : Valid files cmd val
  transfers : List Transfer := []

-- A lexical continuation has the same static form every time.
-- Reopen it under the actual binding environment, never a sample value.
def instantiate (b : Checked ρ α files cmd) (env : ρ) : Term α :=
  (meaning cmd (b.val.rule env) (b.val.form [])).getD
    (Resolved.malformed "unformed continuation")

theorem atEnvironment (b : Checked ρ α files cmd) (env : ρ) :
    ∃ tree, Specified files cmd (b.val.rule env) (derive (b.val.rule env) (b.val.form []))
        (b.val.form []) tree ∧ instantiate b env = evaluate tree := by
  obtain ⟨tree,h⟩ := assembled b.property env
  exact ⟨_,h,by simp [instantiate,prescribed h]⟩

def compose (instances : List Callee) (atUse : Site) (kind : Source.Rule)
    (children : List (Checked ρ α files cmd)) (out : Wiring.Pack) (law : Operation ρ α) :
    Option (Checked ρ α files cmd) :=
  match origin : FileRules.atSite files atUse with
  | none => none
  | some mode =>
    let o : Occurrence := ⟨atUse,mode,kind,instances,[]⟩
    if good : admissible o then
      match route : Mixed.route cmd o with
      | none => none
      | some _ =>
        some ⟨.node o out law (children.map Checked.val),.node origin good route (by
          intro child mem
          obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
          exact c.property),children.flatMap Checked.transfers⟩
    else none

end Layout
end Production.Standard.General.Source.Equations
