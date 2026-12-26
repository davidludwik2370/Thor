import P3GraphMemory

/- The graph reader issues a call inside an arbitrary enclosing block.
   Treat a detected fault as a separate outcome, never as permission to
   return an unrelated value. On success, require the history of actual
   reservations and the identity laws for the exact list sent to fill. -/
namespace Production.Standard.Graph
open PartC Blocks
set_option autoImplicit false

def Frame.startCall (f : Frame) (src : Nat) (goal : Goal) :=
  {f.rest with frames := ⟨.graph f.site f.size (.walk src goal) :: f.todo,f.pending⟩ :: f.outer}

theorem starts (f : Frame) (src : Nat) (root : Ref) (goal : Goal)
    (bound : f.rest.graphRef src = some root) :
    step (f.startCall src goal) = step (f.resume.again (.scan root goal ⟨[root],[]⟩)) := by
  rw [issued]
  change (graphStep f.rest f.outer f.todo f.pending f.site f.size (.walk src goal)).getD _ = _
  simp only [graphStep,bound]
  rfl

structure Copy (s : Script) (f : Frame) (h : Heap) (root : Ref) (dst : Nat)
    (cs : Cells) (k : Heap) (m : Moved) : Prop where
  once : (keys cs).Nodup
  liveSet : ∀ a, a ∈ keys cs ↔ Path h f.size root a
  source : ∀ a v, (a,v) ∈ cs → image h f.size a = some v
  count : k.next = h.next + cs.length
  allocate : Steps (Flow.motion (machine s)) (Reserve s f root dst cs h cs []) []
        (Reserve s f root dst cs k [] m)
  complete : rebuild m cs = some (rewriteCells m cs)
  locations : ∀ offsets, path (rewriteCells m cs) (moved m root) offsets =
    (path cs root offsets).map (moved m)
  independent : ∀ offsets r, path cs root offsets = some r → ¬live h.shared (moved m r)
  alias : ∀ left right a b, path cs root left = some a → path cs root right = some b →
    (path (rewriteCells m cs) (moved m root) left =
      path (rewriteCells m cs) (moved m root) right ↔ a = b)
  stores : Steps (Flow.motion (machine s)) (scanAt s h f root (.copy dst) ⟨[root],[]⟩) []
        ((rewriteCells m cs).foldl (storeCell f.size) k,f.resume.bind dst (some (moved m root)))

theorem deepclone (s : Script) (f : Frame) (h : Heap) (root : Ref) (dst : Nat)
    (fresh : Fresh h) (base : origin root = root) :
    Fails s (scanAt s h f root (.copy dst) ⟨[root],[]⟩) ∨
      ∃ cs k m, Copy s f h root dst cs k m := by
  rcases copy s f h root dst base with bad | ⟨cs,k,m,border,ok,sep,count,reserve,stores⟩
  · exact .inl bad
  have hroot : origin root ∈ keys cs := by rw [base]; exact (exactReach border _).mpr .here
  exact .inr ⟨cs,k,m,border.distinct,exactReach border,border.captured,count,reserve,
    ok.materialized,topology ok sep hroot,
    fun _ _ hit => sep.fresh rfl fresh (ok.move (follows ok hroot hit)),
    fun _ _ _ _ x y => sharing ok sep hroot x y,stores⟩

end Production.Standard.Graph
