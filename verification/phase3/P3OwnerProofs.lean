import P3CallSteps

namespace Production.Standard.Calls.Owners
open PartC
set_option autoImplicit false

-- The cleanup invariant quantifies over every tracked allocation, not
-- over names. Creating another local alias does not change this debt.
theorem accounted {s : Ledger} {transfer : Option Site}
    (ok : (s.discharge transfer).issue = none)
    (c : Claim) (present : c ∈ s.claims) (named : c.name.isSome)
    (unreleased : c.released = none) :
    transfer = some c.origin := by
  unfold Ledger.discharge at ok
  split at ok
  · contradiction
  · rename_i absent
    have miss := List.find?_eq_none.mp absent c present
    simpa [leaves,named,unreleased] using miss

theorem loan {s : Ledger} {param} (v : s.stack = [.input param]) (whereAt atExit) :
    s.exit whereAt atExit =
      some {s with issue := some ⟨"check","fn-result",whereAt,[param]⟩} := by
  simp [Ledger.exit,v]

theorem afterRelease {s : Ledger} {c : Claim} {p cleanup}
    (v : s.stack = [.whole p]) (held : s.find p = some c)
    (closed : c.released = some cleanup) (whereAt atExit) :
    s.exit whereAt atExit = some {s with issue := some ⟨"check","storage-clean",atExit,[cleanup,c.origin]⟩} := by
  simp [Ledger.exit,v,held,closed]

theorem intact {s : Ledger} {c : Claim} {p}
    (v : s.stack = [.whole p]) (held : s.find p = some c)
    (live : c.released = none) (whereAt atExit) :
    s.exit whereAt atExit = some (s.discharge (some p)) := by
  simp [Ledger.exit,v,held,live]

theorem successfulOwner {s z : Ledger} {p whereAt atExit}
    (v : s.stack = [.whole p]) (outcome : s.exit whereAt atExit = some z)
    (ok : z.issue = none) :
    (∃ c, s.find p = some c ∧ c.released = none) ∧
    ∀ c ∈ s.claims, c.name.isSome → c.released = none → c.origin = p := by
  cases held : s.find p with
  | none => simp [Ledger.exit,v,held] at outcome
  | some c =>
    cases ready : c.released with
    | some cleanup =>
      rw [afterRelease v held ready] at outcome
      cases outcome
      contradiction
    | none =>
      rw [intact v held ready] at outcome
      cases outcome
      refine ⟨⟨c,rfl,ready⟩,?_⟩
      intro d present named live
      exact (Option.some.inj (accounted ok d present named live)).symm

-- An internal return cannot allocate another buffer, reticket the
-- owner or change the generation. It restores the suspended expression
-- with the very same window and the same shared heap.
theorem forward (f parent : Frame) (saved : List Frame) (w : Window)
    (slot : f.stack = [.view w]) (fs : Package) (heap : Heap) :
    Flow.perform (machine fs) heap (Flow.Instruction.advance none none
      (State.mk {parent with stack := f.stack ++ parent.stack} saved)) =
      .inr ⟨none,none,none,heap,⟨{parent with stack := .view w::parent.stack},saved⟩⟩ ∧
    resume f (parent::saved) = some (.advance none none
      ⟨{parent with stack := .view w::parent.stack},saved⟩) := by
  rw [slot]
  constructor
  · rfl
  · simp [resume,slot]

-- The successful judgment is universal over the paths the source
-- walker constructs. An empty search, unknown statement or outstanding
-- path cannot establish the premise of a later proof.
theorem everyExit {t : Table} {h : Header} {code : List Step} (pureBody : h.pureFn = true)
    (relevant : ownsResult h.result ∨ h.params.any (·.2.ty == Ty.slice) ∨ storage t code)
    (success : judge t h code = some []) :
    ∃ paths, walk t h h.weight code (initial h) = some paths ∧ paths ≠ [] ∧
      ∀ s ∈ paths, s.closed = true ∧ s.issue = none := by
  have skip : (!h.pureFn || (!ownsResult h.result && !h.params.any (·.2.ty == .slice) &&
      !storage t code)) = false := by
    rcases relevant with a|a|a <;> simp [pureBody,a]
  unfold judge at success
  rw [skip] at success
  simp only [Bool.false_eq_true,↓reduceIte] at success
  obtain ⟨paths,hit,ok⟩ := Option.bind_eq_some_iff.mp success
  simp only [guard] at ok
  split at ok
  case isFalse => contradiction
  rename_i ready
  split at ok
  case isFalse => contradiction
  have empty : paths.filterMap Ledger.issue = [] := Option.some.inj ok
  simp only [Bool.and_eq_true] at ready
  refine ⟨paths,hit,?_,?_⟩
  · rintro rfl
    contradiction
  · intro s mem
    have clear : s.issue = none := by
      cases bad : s.issue with
      | none => rfl
      | some e =>
        have shown : e ∈ paths.filterMap Ledger.issue :=
          List.mem_filterMap.mpr ⟨s,mem,bad⟩
        rw [empty] at shown
        contradiction
    have finished := List.all_eq_true.mp ready.2 s mem
    exact ⟨by simpa [Ledger.finished,clear] using finished,clear⟩

theorem releaseAlias {s : Ledger} {id slot} {c : Claim}
    (top : s.cells.lookup slot = some (.whole id)) (found : s.find id = some c)
    (identity : c.origin = id) (live : c.released = none)
    (location : Site) :
    ∃ next, s.release location slot = some next ∧
      next.live (.whole id) = false ∧ ∀ atView, next.live (.part id atView) = false := by
  subst id
  refine ⟨s.change {c with released := some location},?_,?_,?_⟩
  · simp [Ledger.release,top,found,guard,live,Ledger.change]
  · simp [Ledger.live,Ledger.find,Ledger.change]
  · intro atView
    simp [Ledger.live,Ledger.find,Ledger.change]

end Production.Standard.Calls.Owners
