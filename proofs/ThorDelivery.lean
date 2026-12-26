import ThorRunPackage

/- Concrete package boundary. The source request is fixed before emission.
   A candidate is untrusted and distinct from the directory observed at the
   Odin call. The OS adapter must enumerate that directory faithfully. -/
namespace ThorDelivery
open ThorInput (Bytes word)
open ThorPackage (File Config Output join)

abbrev Archive := List (Bytes × Bytes)

-- A closed superset of the native dependencies of these readers. Each
-- identity binds the corresponding contract as well as its implementation.
def required := ["sdk/base","sdk/core","thor/runtime","interfaces","allocsize","big",
  "comprehension","format","numeric","pure","scoped","sequence","sets",
  "temporaries","typeinfo","workers"].map word

structure Context where
  env : ThorReuse.Env
  home : Bytes
  sdk : Bytes
  libraries : Archive
  assets : ThorReuse.Files
  deriving DecidableEq

structure Request where
  config : Config
  files : List File
  observations : Archive
  context : Context

structure Invocation where
  project : Bytes
  files : Archive
  context : Context
  deriving DecidableEq

def bytes (os : List Output) : Archive := os.map fun o => (o.path,o.raw)
def inputs (fs : List File) : Archive := fs.map fun f => (f.src,f.raw)

def approved (r : Request) : Bool :=
  let env := r.context.env
  let cfg := r.config
  env.schema == 1 && env.target == join cfg.system cfg.arch && env.host == env.target &&
  [word "arm64",word "amd64",word "riscv64"].contains cfg.arch &&
  ThorPackage.systems.contains cfg.system &&
  !env.debug && env.flags.isEmpty && env.tools.length == 2 && env.tools.all (·.length == 32) &&
  !r.context.home.isEmpty && !r.context.sdk.isEmpty &&
  decide (r.context.libraries.map Prod.fst = required) &&
  r.context.libraries.all (·.2.length == 32) &&
  decide (r.observations.map Prod.snd = r.context.assets.map Prod.fst)

def inventory (r : Request) (os : List Output) : Bool :=
  !r.files.isEmpty && decide (r.files.map File.src).Nodup &&
  decide (r.files.map File.dst).Nodup && decide (os.map Output.path = r.files.map File.dst) &&
  (r.files.zip os).all (fun (f,o) => (f.selected && !f.native) || decide (f.raw = o.raw))

def matchesCall (r : Request) (os : List Output) (call : Invocation) : Bool :=
  decide (call.project = r.config.project) && decide (call.context = r.context) &&
  decide (call.files = bytes os)

-- A selected Odin unit and an excluded file are copied verbatim. In
-- particular an unknown inactive file cannot silently introduce a helper.
def Delivered (r : Request) (os : List Output) (call : Invocation) : Prop :=
  call.project = r.config.project ∧ call.context = r.context ∧
  call.context.env.host = join r.config.system r.config.arch ∧
  call.context.libraries.map Prod.fst = required ∧
  call.context.assets.map Prod.fst = r.observations.map Prod.snd ∧
  call.files = bytes os ∧ (inputs r.files |>.map Prod.fst).Nodup ∧
  (call.files.map Prod.fst).Nodup ∧ call.files.map Prod.fst = r.files.map File.dst ∧
  ∀ f o, (f,o) ∈ r.files.zip os → (f.selected = false ∨ f.native = true) → f.raw = o.raw

theorem delivery {r os call} (cfg : approved r) (inv : inventory r os)
    (same : matchesCall r os call) : Delivered r os call := by
  simp only [matchesCall,Bool.and_eq_true,decide_eq_true_eq] at same
  simp only [approved,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cfg
  simp only [inventory,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at inv
  have path : call.files.map Prod.fst = r.files.map File.dst := by
    rw [same.2,bytes,List.map_map]
    exact inv.1.2
  refine ⟨same.1.1,same.1.2,?_,?_,?_,same.2,?_,?_,path,?_⟩
  · rw [same.1.2]; grind
  · rw [same.1.2]; exact cfg.1.1.2
  · rw [same.1.2]; exact cfg.2.symm
  · rw [inputs,List.map_map]; exact inv.1.1.1.2
  · rw [path]; exact inv.1.1.2
  · intro f o pair off
    have ok := inv.2 (f,o) pair
    rcases off with h | h <;> simpa [h] using ok

theorem unique_call {r os a b} (ha : Delivered r os a) (hb : Delivered r os b) :
    a = b := by
  have pr := ha.1.trans hb.1.symm
  have ctx := ha.2.1.trans hb.2.1.symm
  have entries := ha.2.2.2.2.2.1.trans hb.2.2.2.2.2.1.symm
  cases a; cases b; congr

-- The proof applies to an independently supplied file list, not to a
-- name or a checksum purported to describe it.
theorem injective {os other} (h : bytes os = bytes other) : os = other := by
  have eq := congrArg (List.map (fun p => Output.mk p.1 p.2)) h
  simpa [bytes,List.map_map,Function.comp_def] using eq

end ThorDelivery
