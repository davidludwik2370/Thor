import ThorScalarExecution
import ThorScalarRust

/- Project::start at the normalized build request boundary. Keys are physical
   entry identities at the cleanup pass, after file replacement. Alternate
   spellings of a published name must refer to the same key. A manifest and
   its ordinary output are distinct. The backend opens only its -file input.
   The native platform obligations are recorded in translation-scalar.md. -/
namespace ThorScalarDelivery
open ThorScalar ThorScalarExecution ThorBoundary

abbrev Files := Nat → Option Bytes

structure History where
  outputs : Files
  obsolete : List Nat
  cache : List Bytes

-- The live check must precede removal, including case-only renames.
def retire (live : Nat) (files : Files) : List Nat → Files
  | [] => files
  | k::ks =>
    if k == live then retire live files ks
    else retire live (fun i => if i == k then none else files i) ks

theorem survives (live files old) : retire live files old live = files live := by
  induction old generalizing files with
  | nil => rfl
  | cons id rest ih =>
    rw [retire]
    split
    · apply ih
    · next diff =>
      rw [ih]
      simp at diff
      simp [Ne.symm diff]

def publish (h : History) (k : Nat) (out : Bytes) :=
  retire k (fun i => if i == k then some out else h.outputs i) h.obsolete

inductive Flag where
  | object | noEntry | singleModule | out (path : String)
  | speed | size | plain | noAssert | noBounds | noTypeAssert | other
  deriving DecidableEq

structure Request where
  object : Bool
  flags : List Flag
  file : Nat
  history : History

def ordinary (r : Request) :=
  r.flags.all (· != .other) &&
  (r.flags.contains .object == r.object) && (r.flags.contains .noEntry == r.object)

inductive Argument where
  | build | path (identity : Nat) | file | option (f : Flag) | backend
  deriving DecidableEq

def command (r : Request) : List Argument :=
  [.build, .path r.file, .file] ++ r.flags.map Argument.option ++ [.backend]

-- A directory build could see other files. Never infer a single-file
-- observation from it. Check the complete ordered option list as well.
def consume (r : Request) (args : List Argument) (files : Files) : Option Bytes :=
  match args with
  | .build :: .path k :: .file :: tail =>
    if tail == (r.flags.map Argument.option ++ [.backend]) then files k else none
  | _ => none

theorem delivered (r : Request) (out) :
    consume r (command r) (publish r.history r.file out) = some out := by
  simp [command,consume,publish,survives]

abbrev Fallback := Request → Bytes → Option Bytes

def build (other : Fallback) (r : Request) (s : Bytes) : Option Bytes :=
  if ordinary r && s.length ≤ 65536 then
    match ThorScalarRust.execute (r.flags.contains .object) s with
    | none => other r s
    | some out => consume r (command r) (publish r.history r.file out)
  else other r s

def domain (r : Request) (s : Bytes) :=
  ordinary r = true ∧ s.length ≤ 65536 ∧
    ∃ f, admissible r.object f = true ∧ text .thor r.object f = s

theorem path {r s f} (other : Fallback) (opts : ordinary r) (size : s.length ≤ 65536)
    (ok : admissible r.object f) (src : text .thor r.object f = s) :
    build other r s = some (text .odin r.object f) := by
  have route : r.flags.contains .object = r.object := by
    simp only [ordinary,Bool.and_eq_true_iff,beq_iff_eq] at opts
    exact opts.1.2
  have h := ThorScalarNative.recognized.mpr ⟨f,ok,src,rfl⟩
  rw [build,route,ThorScalarRust.compiled,h]
  simp [opts,size,delivered]

theorem independent {r s} (ok : domain r s) (other other' h) :
    build other {r with history := h} s = build other' r s := by
  obtain ⟨opts,size,f,valid,src⟩ := ok
  rw [path (r := {r with history := h}) other opts size valid src,path other' opts size valid src]

-- Validity, ABI and observations are over the input and delivered bytes.
-- Carry any caller state through the invocation, including event histories.
abbrev Interface := Option (Nat × Bool × Bytes × Bytes × Bytes)
abbrev Model (w : Nat) (World : Type) :=
  Meaning Bytes Request (Call w × World) Interface (Result × World)

def source (w : Nat) (World : Type) : Model w World where
  valid := domain
  api r s := (read .thor r.object s).map (api w r.object)
  permits r _ i := permit r.object i.1
  observes r s i o := ∃ f, admissible r.object f = true ∧ text .thor r.object f = s ∧
    o = (sourceRun f i.1,i.2)

def target (w : Nat) (World : Type) : Model w World where
  valid r t := ∃ f, read .odin r.object t = some f
  api r t := (read .odin r.object t).map (api w r.object)
  permits r t i := ∃ f, read .odin r.object t = some f ∧ permit r.object i.1
  observes r t i o := ∃ f, read .odin r.object t = some f ∧
    targetRun f i.1 = some o.1 ∧ o.2 = i.2

theorem refines {w f} (width : 32 ≤ w) (World : Type) (r : Request)
    (ok : admissible r.object f) :
    Refines (source w World) (target w World) r (text .thor r.object f) (text .odin r.object f) := by
  have src : read .thor r.object (text .thor r.object f) = some f := exact_read.mpr ⟨ok,rfl⟩
  have dst : read .odin r.object (text .odin r.object f) = some f := exact_read.mpr ⟨ok,rfl⟩
  refine ⟨⟨f,dst⟩,by simp [source,target,src,dst],fun i h => ⟨f,dst,h⟩,?_,?_⟩
  · intro i _
    exact ⟨(sourceRun f i.1,i.2),f,dst,execution width ok i.1,rfl⟩
  · rintro i _ o ⟨g,hg,run,world⟩
    rw [dst] at hg
    cases hg
    rw [execution width ok] at run
    exact ⟨f,ok,rfl,Prod.ext (Option.some.inj run).symm world⟩

theorem ordinary_build {w} (width : 32 ≤ w) (World : Type) (other : Fallback) :
    Correct (source w World) (target w World) (build other) := by
  rintro r s ⟨opts,size,f,ok,rfl⟩
  exact ⟨_,path other opts size ok rfl,refines width World r ok⟩

end ThorScalarDelivery
