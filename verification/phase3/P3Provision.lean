import P3Installation
import P3PrimaryFields

/- The external tools are fixed before the language or its proofs. A
   machine's tools table records the executable resolved for a command
   spelling, including PATH aliases. SDK files are a separate snapshot.
   No successful compilation of Thor or of a user's program is required
   for the command to be in scope. -/
namespace Production.Standard.Provision
open PartC
open ThorInput (Bytes)
set_option autoImplicit false

def defaultTool (p : Platform) := Origins.tool p ⟨.build,".",[],[],[]⟩

theorem selected {p : Platform} {c : Argv.Command} (plain : Client.Reading c) :
    Origins.tool p c = defaultTool p := by
  unfold defaultTool Origins.tool
  rw [plain.toolDefault]
  rfl

-- The word is the lookup key, not the implementation. Only one
-- nonempty sequence of bytes may be attached to it. No truncation of
-- out-of-range numbers, no fallback after an ambiguous binding.
def binary (p : Platform) (word : String) : Option Bytes := do
  let [(name,bs)] := p.tools.filter (fun f => f.1 == word) | none
  if name = word ∧ word ≠ "" ∧ bs ≠ [] ∧ bs.all (· < 256) then some bs else none

theorem physical {p word bs} (hit : binary p word = some bs) :
    word ≠ "" ∧ p.tools.filter (fun f => f.1 == word) = [(word,bs)] ∧ bs ≠ [] ∧ Scope.bytes bs := by
  unfold binary at hit
  split at hit <;> try contradiction
  rename_i name body eq
  split at hit <;> try contradiction
  rename_i yes
  obtain ⟨rfl,nonempty,present,range⟩ := yes
  cases hit
  exact ⟨nonempty,eq,present,by simpa [Scope.bytes,List.all_eq_true] using range⟩

-- Only the process host, tool images, native SDK and explicitly
-- installed dependencies are offered to the external support policy.
-- It cannot see stdin, CLI entry, compilation choices or user files.
structure Kit where
  host : String × String
  tools : Tree
  sdk : Tree
  environment : List (String × String)

def kit (p : Platform) : Kit := ⟨p.host,p.tools,p.sdk,p.environment⟩

structure Catalog where
  available : Kit → String → Bytes → Prop
  collections : Kit → String → List String → Prop
  extra : Kit → Scope.Profile → Prop

def Ready (r : Catalog) (p : Platform) (word : String) :=
  ∃ bs, binary p word = some bs ∧ r.available (kit p) word bs

-- One independently provisioned 64-bit installation suffices to exercise
-- the reference grammar. The other platforms need not use that grammar.
structure Deployment where
  registry : Catalog
  site : Platform
  width : ["amd64","arm64","aarch64"].contains site.host.2
  defaultReady : Ready registry site (defaultTool site)

-- The trusted Odin semantics must interpret the executable actually
-- denoted by the command. A failed lookup is a failed service, not an
-- Odin rejection. The Rust and native event interface remains explicit.
abbrev Reader := Bytes → Platform → String → ThorShipCall.Call → Tree →
  ThorShipReads.Task (Option Program)

def engine (read : Reader) : Odin.Engine := fun p cwd call tree =>
  match binary p call.1 with
  | none => .fail
  | some bs => read bs p cwd call tree

-- The Rust build consumes the installation kit and source tree. It
-- has no access to a project, build history, or requested verdict.
-- An absent compiler stays in scope and fails the issuance obligation.
structure Artifact where
  first : UInt8
  rest : List UInt8

def Artifact.bytes (a : Artifact) : Bytes := (a.first::a.rest).map UInt8.toNat

theorem Artifact.physical (a : Artifact) : a.bytes ≠ [] ∧ Scope.bytes a.bytes := by
  refine ⟨by simp [bytes],?_⟩
  intro b member
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp member
  exact n.toNat_lt

structure Host where
  State : Type
  rust : Kit → Revision.SourceTree → List String → Option Artifact
  start : Native.Invocation → State
  step : State → Native.Instruction State
  execute : Platform → Native.Binary → Context → Observation → Prop
  resume : State → Native.Spawn → Observation → Option Int → Prop

-- Follow dispatch through every continuation. Reject the observation
-- at the first incorrect invocation, even if the compiler would retry
-- with the correct tool. An observation failure cannot prove refusal.
structure Monitor (h : Host) where
  expected : Option String
  core : h.State

def expected (j : Native.Invocation) :=
  (Argv.parse j.args).map (Origins.tool j.attempt.platform)

def agrees (word : Option String) : Option Native.Event → Bool
  | some (.invoke c) => word == some c.1
  | _ => true

def advance {h : Host} (word : Option String) :
    Native.Instruction h.State → Native.Instruction (Monitor h)
  | .memo op v k => .memo op v (fun reply => ⟨word,k reply⟩)
  | .next e q => if agrees word e then .next e ⟨word,q⟩ else .fault "unexpected Odin executable"
  | .fault why => .fault why
  | .exit code result => .exit code result

def Host.processor (h : Host) : Native.Processor where
  State := Monitor h
  build p src args := (h.rust (kit p) src args).map Artifact.bytes
  start job := ⟨expected job,h.start job⟩
  step q := advance q.expected (h.step q.core)
  execute p image ctx out :=
    Scope.bytes image.contents ∧ image.contents ≠ [] ∧ h.execute p image ctx out
  resume q := h.resume q.core

structure System where
  depot : Deployment
  native : Host
  read : Reader

def System.install (s : System) : Installation where
  processor := s.native.processor
  odin := engine s.read
  supported p word flags := Ready s.depot.registry p word ∧
    (flags = [] ∨ s.depot.registry.collections (kit p) word flags)
  special p profile := Ready s.depot.registry p profile.tool ∧ s.depot.registry.extra (kit p) profile

abbrev System.tools (s : System) := s.install.tools

variable {s : System} {p : Platform} {q : Scope.Profile} {cmd : Argv.Command}

theorem regular (standard : Installation.standard cmd) :
    s.tools.equipment p (Scope.profile p cmd) ↔
      Ready s.depot.registry p (defaultTool p) ∧
      (cmd.flags = [] ∨ s.depot.registry.collections (kit p) (defaultTool p) cmd.flags) := by
  have grouped : Installation.family (Scope.profile p cmd) := standard
  rw [System.tools,Installation.shared grouped]
  change Ready s.depot.registry p (Origins.tool p cmd) ∧
    (cmd.flags = [] ∨ s.depot.registry.collections (kit p) (Origins.tool p cmd) cmd.flags) ↔ _
  rw [selected (Installation.reading standard)]

theorem baseline (s : System) (standard : Installation.standard cmd) (bare : cmd.flags = []) :
    s.tools.equipment s.depot.site (Scope.profile s.depot.site cmd) :=
  (regular standard).mpr ⟨s.depot.defaultReady,.inl bare⟩

theorem actual (admitted : s.tools.equipment p q) :
    ∃ bs, binary p q.tool = some bs ∧ s.depot.registry.available (kit p) q.tool bs := by
  by_cases h : Installation.family q
  · exact ((Installation.shared h).mp admitted).1
  · exact ((Installation.separate (Bool.eq_false_iff.mpr h)).mp admitted).1

theorem interpreter {call : ThorShipCall.Call} (admitted : s.tools.equipment p q)
    (selectedTool : call.1 = q.tool) (cwd tree) :
    ∃ bs, binary p q.tool = some bs ∧
      s.tools.odin p cwd call tree = s.read bs p cwd call tree := by
  obtain ⟨bs,hit,_⟩ := actual admitted
  exact ⟨bs,hit,by change engine s.read p cwd call tree = _; simp [engine,selectedTool,hit]⟩

-- Adding support for more configurations cannot invalidate existing
-- activation. No choice of special policy can remove a regular request.
theorem independent {r : System} (same : r.depot.registry.available = s.depot.registry.available)
    (std : Installation.standard cmd) (bare : cmd.flags = []) :
    r.tools.equipment p (Scope.profile p cmd) ↔ s.tools.equipment p (Scope.profile p cmd) := by
  simp only [regular std,bare,true_or,and_true]
  unfold Ready
  rw [same]

end Production.Standard.Provision
