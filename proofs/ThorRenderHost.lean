import ThorProjectProgram
import ThorHelperProgram

/- Consume the demanded stream in order. Compare actual materialization in a
   growing pool to reading the original frozen snapshots. The site stream
   distinguishes residual code, refusals, pending computations and repeats. -/
namespace ThorRenderHost
open ThorStageSnapshot (Frozen count)
open ThorStageMaterial (Output emit execute allocate issued)
open ThorStageExecute (Result)
open ThorStageSchedule (Stream schedule spec)
open ThorStagePlan (discover demand)
open ThorPlaceMemory (Cells)

def valid : Output → Bool
  | .literal v => v.valid
  | .constructor v => v.valid

def prepared : Result → Bool
  | .ready out => valid out
  | _ => true

theorem published (facts answer) : prepared (ThorStageExecute.publish facts answer) = true := by
  cases answer with
  | none => rfl
  | some a =>
    cases a with
    | error => rfl
    | ok v =>
      simp only [ThorStageExecute.publish]
      split
      · rfl
      · cases h : emit facts.constant v with
        | none => rfl
        | some o =>
          cases hv : v.valid <;> simp [emit,hv] at h
          split at h <;> split at h <;> simp at h <;> subst o <;> exact hv

theorem reviewed (f ready js) :
    ∀ item ∈ spec f ready js, prepared item.2 = true := by
  induction js with
  | nil => simp [spec]
  | cons j js ih =>
    intro item mem
    simp only [spec,List.mem_cons] at mem
    rcases mem with eq | tail
    · subst item
      unfold ThorStageSchedule.record
      simp only [ThorStageSchedule.step,ThorStageExecute.stage]
      split <;> first | exact published _ _ | rfl
    · split at tail
      · exact ih item tail
      · cases tail

def read (native : Bool) (pool : List Cells) (out : Output) : Option Frozen × List Cells :=
  if native then execute pool out
  else match out with
  | .literal v => (some v,pool)
  | .constructor v => (some v,(allocate v pool).2)

theorem delivered (pool out) (good : valid out = true) :
    read true pool out = read false pool out := by
  cases out with
  | literal => rfl
  | constructor v =>
    have h := (ThorStageMaterial.fresh v pool [] good).1
    simp only [List.append_nil] at h
    simp [read,execute,h]

abbrev Trace := List (ThorTyped.Site × Result × Option Frozen)
-- Do not collapse duplicate sites into a map. A repeated read executes a
-- constructor again, even if the first request hit the staging cache.
def consume (native : Bool) : Stream → List Cells → Trace × List Cells
  | [],pool => ([],pool)
  | (site,r)::rs,pool =>
    let (v,next) := match r with
      | .ready out => read native pool out
      | _ => (none,pool)
    let later := if ThorStageSchedule.proceed r then consume native rs next else ([],next)
    ((site,r,v)::later.1,later.2)

theorem stream (xs : Stream) (ok : ∀ x ∈ xs, prepared x.2 = true) (pool) :
    consume true xs pool = consume false xs pool := by
  induction xs generalizing pool with
  | nil => rfl
  | cons x xs ih =>
    have head := ok x (by simp)
    have rest := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    rcases x with ⟨site,r⟩
    cases r with
    | ready out => simp only [consume,delivered _ out head,rest]
    | _ => simp only [consume,rest]

theorem project {w jobs ready p db}
    (ok : ThorProjectProgram.Prepared w jobs ready (demand p))
    (inv : ThorStageCache.Sound (ThorStageProgram.evaluate true (ThorProjectProgram.env w jobs)) db)
    (enabled index pool) :
    consume true (schedule (ThorStageProgram.evaluate true (ThorProjectProgram.env w jobs))
      ready enabled index db (discover p false [])) pool =
    consume false (spec (ThorStageProgram.evaluate false (ThorProjectProgram.env w jobs))
      ready (demand p)) pool := by
  rw [ThorProjectProgram.replay ok inv]
  exact stream _ (reviewed _ _ _) pool

theorem helpers {rt env db} (ok : ThorStageCache.Sound (ThorHelperProgram.answer false rt env) db)
    (ready enabled index p pool) :
    consume true (schedule (ThorHelperProgram.answer true rt env)
      ready enabled index db (discover p false [])) pool =
    consume false (spec (ThorHelperProgram.answer false rt env) ready (demand p)) pool := by
  rw [ThorHelperProgram.replay ok]
  exact stream _ (reviewed _ _ _) pool

-- Constructors at different positions are fresh even with an arbitrary
-- non-empty gap. Releasing an earlier block cannot alter the later one.
theorem separated (a b : Frozen) (pre gap : List Cells) {i j}
    (old : i ∈ issued a pre) (newer : j ∈ issued b ((allocate a pre).2 ++ gap)) :
    i ≠ j := by
  simp only [issued,List.mem_range',allocate,List.length_append] at old newer
  omega

end ThorRenderHost
