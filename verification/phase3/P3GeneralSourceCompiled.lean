import P3GeneralSourceRefinement
import P3GeneralSourceDeadline
import P3GeneralSourceResponse

namespace Production.Standard.General.Source.Raw.Compile
open PartC (Platform Effect Input)
open ThorShipReads (World)
set_option autoImplicit false

-- Distinguish supported target and option syntax from actual demand.
-- A finite deadline observes only a reached execution.
def native (p : Platform) (i : Origins.Prepared) :=
  Process.supported p i &&
  (config p (Requests.key i)).any (fun img => (img.system,img.arch) == p.host) &&
  (Deadline.limit (Requests.key i).command).isSome

def interpret (p : Platform) (i : Origins.Prepared) (files : Option Universe) (extra := 0) : Script :=
  match files with
  | some s => Deadline.apply p i.command (Initial.start i s extra)
  | none => .gap

noncomputable def source (w : World) (p : Platform) (i : Origins.Prepared) (extra := 0) : Script :=
  if native p i then interpret p (Requests.key i) (Raw.collect w p (Requests.key i)) extra
  else .gap

-- Import diagnostics use only original reads, before host jobs or
-- entry selection. This is independent of the requested native command.
theorem importFailure {w p i s pos} (supported : native p i)
    (read : Raw.collect w p (Requests.key i) = some s)
    (bad : Openings.fault s = some pos) :
    source w p i = .finish (.invalid ⟨"check","names-import",pos,[]⟩ []) := by
  have ok := (Bool.and_eq_true_iff.mp supported).2
  simp [source,supported,read,interpret,Initial.rejectedOpening (initial read) (unselected read) bad,Deadline.plain ok]

theorem common (w : World) (p : Platform) {i j} (same : Requests.Same i j) (extra := 0) :
    source w p i extra = source w p j extra := by
  simp only [source,native,Process.supported,Requests.key,same.1,same.2.1,ite_true,same.2.2]

def extend (rest : Flow.Source) (extra := 0) : Flow.Source := fun p i =>
  let j := Requests.key i
  if native p i then
    Replies.fetch p j fun ds => (interpret p j ds extra).plan (rest p i)
  else rest p i

theorem agreement {extra : Nat} (w : World) (p : Platform) (i : Origins.Prepared) (rest : Flow.Source) (es) :
    Flow.resolve w es (extend rest extra p i) =
      Flow.resolve w es ((source w p i extra).plan (rest p i)) := by
  unfold source extend
  simp only
  split
  · exact Replies.collected _ _ _ _ _
  · rfl

-- Finite discovery and execution provide evidence for the same
-- unbounded meaning, through the actual CLI and physical-file inputs.
def probe (w : World) (p : Platform) (i : Origins.Prepared) (depth steps : Nat) (extra := 0) :
    Option Sample := do
  guard (native p i)
  let j := Requests.key i
  let img ← config p j
  let q := Discovery.after w (follow p j img) j.root depth
  let fs ← finish img q
  (interpret p j (Replies.index p j fs w) extra).sample steps [] []

theorem witnessed {p i w n steps sample extra} (hit : probe w p i n steps extra = some sample) :
    (source w p i extra).sample steps [] [] = some sample := by
  simp only [probe,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,enabled,img,cfg,fs,files,ok⟩ := hit
  have support : native p i := by simpa [guard] using enabled
  have done : (Discovery.after w (follow p (Requests.key i) img) (Requests.key i).root n).pending = [] := by
    simp [finish,guard,Option.bind_eq_some_iff] at files
    exact files.1
  have stop := Discovery.atDepth (w := w) (follow := follow p (Requests.key i) img)
    (root := (Requests.key i).root) (n := n) rfl (.inl done)
  unfold source Raw.collect Raw.read
  rw [ite_eq_left support]
  simpa only [Replies.index,cfg,stop,files,Bind.bind,Option.bind_some] using ok

def trial (p : Platform) (x : Input) (depth steps : Nat) (extra := 0) := do
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare p (Origins.request x))
  probe w p (Reviewed.canonical i) depth steps extra

theorem fromBytes {env p x i n steps sample extra} (start : Scope.Entry env p x i)
    (hit : trial p x n steps extra = some sample) (rest : Flow.Source) :
    language env (extend rest extra) p x = some (i.settings p,sample.decision) := by
  rw [language,Flow.selected start,agreement]
  rw [sound _ _ (witnessed (p := p) (i := Reviewed.canonical i) (w := Physical.effective x)
    (n := n) (steps := steps) (sample := sample) (extra := extra) (by simpa [trial,start.1] using hit))]
  rfl

-- A forbidden import is independent of the truth of every enclosing
-- condition, any host jobs in them, and the native command.
theorem misplacedImport {w p i s pos} (supported : native p i)
    (read : Raw.collect w p (Requests.key i) = some s)
    (bad : Question.conditionalImport s = some pos) :
    source w p i = .finish (.invalid ⟨"check","names-import",pos,[]⟩ []) := by
  exact importFailure supported read (by simp [Openings.fault,bad])

end Production.Standard.General.Source.Raw.Compile
