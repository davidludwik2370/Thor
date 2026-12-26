import P3GeneralSourceProcess
import P3FlowChecks

/- Give the partial reader a precise interface to Flow.Source. On a
   covered request, any continuation for missing rules yields the same
   command meaning. An uncovered request still needs the continuation. -/
namespace Production.Standard.General.Source.Raw.Process
open PartC (Effect Platform Input)
open ThorShipReads (World)
set_option autoImplicit false

def supported (p : Platform) (i : Origins.Prepared) :=
  Requests.executable i.command &&
    (config p (Requests.key i)).any (fun img => ["amd64","arm64","aarch64"].contains img.arch)

noncomputable def source (w : World) (p : Platform) (i : Origins.Prepared) : Option Leaf :=
  if supported p i then
    (Raw.collect w p (Requests.key i)).bind (interpret (Requests.key i))
  else none

def extend (rest : Flow.Source) : Flow.Source := fun p i =>
  let j := Requests.key i
  if supported p i then
    Replies.fetch p j fun ms => ((ms.bind (interpret j)).map Leaf.plan).getD (rest p i)
  else rest p i

theorem agreement (w : World) (p : Platform) (i : Origins.Prepared) (rest : Flow.Source) (es) :
    Flow.resolve w es (extend rest p i) =
      Flow.resolve w es (((source w p i).map Leaf.plan).getD (rest p i)) := by
  unfold source extend
  simp only
  split
  · exact Replies.collected _ _ _ _ _
  · rfl

theorem shared (w : World) (p : Platform) {i j} (same : Requests.Same i j) :
    source w p i = source w p j := by
  simp only [source,supported,Requests.key,same.1,same.2.1,ite_true,same.2.2]

def Leaf.decision : Leaf → Decision
  | .executable x => .valid (Flow.runtime x.runtime [])
  | .invalid c cs => .invalid c cs

theorem determined {p i w leaf} (h : source w p i = some leaf) (rest : Flow.Source) :
    Flow.resolve w [] (extend rest p i) = some leaf.decision := by
  rw [agreement,h]
  cases leaf <;> rfl

theorem missing {p i w} (h : source w p i = none) (rest : Flow.Source) :
    Flow.resolve w [] (extend rest p i) = Flow.resolve w [] (rest p i) := by
  rw [agreement,h]; rfl

theorem command {env p x i leaf} (start : Scope.Entry env p x i)
    (found : source (Physical.effective x) p (Reviewed.canonical i) = some leaf)
    (rest : Flow.Source) :
    language env (extend rest) p x = some (i.settings p,leaf.decision) := by
  rw [language,Flow.selected start,determined found]
  rfl

-- A test may witness a finite number of discovery steps. Finishing
-- with pending work never counts as discovery, even for an empty entry.
def probe (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Leaf := do
  guard (supported p i)
  let j := Requests.key i
  let img ← config p j
  let q := Discovery.after w (follow p j img) j.root n
  let fs ← finish img q
  interpret j (← Replies.index p j fs w)

theorem witnessed {p i w n leaf} (h : probe w p i n = some leaf) :
    source w p i = some leaf := by
  simp only [probe,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,enabled,img,cfg,fs,files,s,indexed,ok⟩ := h
  have support : supported p i := by simpa [guard] using enabled
  have done : (Discovery.after w (follow p (Requests.key i) img) (Requests.key i).root n).pending = [] := by
    simp [finish,guard,Option.bind_eq_some_iff] at files
    exact files.1
  have stop := Discovery.atDepth (w := w) (follow := follow p (Requests.key i) img)
    (root := (Requests.key i).root) (n := n) rfl (.inl done)
  unfold source Raw.collect Raw.read
  rw [ite_eq_left support]
  simp only [cfg,stop,files,Bind.bind,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨s,indexed,ok⟩

def trial (p : Platform) (x : Input) (n : Nat) := do
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare p (Origins.request x))
  probe w p (Reviewed.canonical i) n

theorem fromBytes {env p x i n leaf} (start : Scope.Entry env p x i)
    (h : trial p x n = some leaf) (rest : Flow.Source) :
    language env (extend rest) p x = some (i.settings p,leaf.decision) := by
  exact command start (witnessed (n := n) (by simpa [trial,start.1] using h)) rest

end Production.Standard.General.Source.Raw.Process
