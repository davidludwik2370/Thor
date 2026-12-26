import P3GeneralSourceData

/- A complete execution includes package hooks and the same heap at
   the runtime and vet boundaries. The scope here has no external
   requests, scheduling choices or host jobs. Every defined source
   observation in this deterministic scope is required. -/
namespace Production.Standard.General.Source.Raw.Process
open PartC (Callee Public Context Effect Platform)
open Sequence.Fold Check
set_option autoImplicit false

-- Both entry forms feed the same observation and memory rules.
-- Static projects retain their complete body table. Stateful ones
-- obtain it only once startup has allocated the file slots.
inductive Execution where
  | direct (project : Control.Project Resolved.Core.Item)
  | startup (program : Startup.Data.Program)

def Execution.machine : Execution → Flow.Machine
  | .direct p => p.machine
  | .startup p => p.machine

structure Image where
  project : Execution
  publicNames : Public

def Image.runtime (x : Image) : Flow.Runtime :=
  ⟨x.project.machine,x.publicNames,fun _ _ => True⟩

-- Classify only covered leaves. None is an incomplete interpretation,
-- kept outside Flow.Plan and distinct from a diverging source job.
inductive Leaf where
  | executable (x : Image)
  | invalid (cause : Cause) (others : List Cause)

def Leaf.plan : Leaf → Flow.Plan
  | .executable x => .accept x.runtime
  | .invalid c others => .reject c others

def image (i : Origins.Prepared) (s : Universe) : Option Image := do
  let (k,ms) ← Startup.prepare s i
  guard (ms.all retained)
  let a := Question.answers (← Question.solve s)
  let api ← expose a (← i.entries.head?).dir ms
  return ⟨.direct (Startup.program ms k),api⟩

def interpret (i : Origins.Prepared) (s : Universe) : Option Leaf :=
  match review s i with
  | .ready => (image i s).map .executable
  | .invalid c cs => some (.invalid c cs)
  | .incomplete => none

theorem origin {s i x} (h : interpret i s = some (.executable x)) :
    review s i = .ready ∧ ∃ k ms ds e,
      Startup.prepare s i = some (k,ms) ∧
      (∀ m ∈ ms, retained m) ∧
      Question.solve s = some ds ∧ i.entries.head? = some e ∧
      expose (Question.answers ds) e.dir ms = some x.publicNames ∧
      x.project = .direct (Startup.program ms k) := by
  unfold interpret at h
  cases ok : review s i <;> rw [ok] at h
  · cases h
  · cases h
  simp only [image,Option.map_eq_some_iff,Bind.bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Leaf.executable.injEq] at h
  obtain ⟨_,⟨⟨k,ms⟩,plan,_,ret,ds,solve,e,first,api,found,rfl⟩,rfl⟩ := h
  exact ⟨rfl,k,ms,ds,e,plan,List.all_eq_true.mp (by simpa [guard] using ret),solve,first,found,rfl⟩

theorem refused {s i c cs} :
    interpret i s = some (.invalid c cs) ↔ review s i = .invalid c cs := by
  simp only [interpret]
  cases review s i <;> simp

theorem contexts {s i x} (h : interpret i s = some (.executable x)) (es : List Effect)
    (args state name vs) :
    let b := Flow.runtime x.runtime es
    b.permits (.start args state) ∧ ¬ b.permits (.invoke name vs state) ∧
      b.publicNames = x.publicNames ∧ (∀ log, b.host log ↔ log = es) ∧
      b.memory = Flow.memory x.project.machine := by
  obtain ⟨_,k,ms,_,_,_,_,_,_,_,eq⟩ := origin h
  change (Flow.enter x.project.machine _).isSome ∧ ¬ (Flow.enter x.project.machine _).isSome ∧ _
  refine ⟨?_,?_,rfl,fun _ => Iff.rfl,rfl⟩
  · rw [eq]; rfl
  · rw [eq]; exact Bool.false_ne_true

theorem observed {x : Image} {n i q answer}
    (start : Flow.enter x.project.machine i = some q) (run : Flow.finish n q = some answer) (es) :
    let b := Flow.runtime x.runtime es
    let result := PartC.Observation.finite answer.output answer.result answer.shared
    b.must i result ∧ b.may i result := by
  have obs := Flow.observed run
  exact ⟨⟨trivial,_,start,obs⟩,_,start,.inl obs⟩

end Production.Standard.General.Source.Raw.Process
