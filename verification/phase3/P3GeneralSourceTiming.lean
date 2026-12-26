import P3GeneralSourceAudit

/- Time changes only the first outstanding demand that actually misses
   its deadline. After such a miss no later call or fallback is used. -/
namespace Production.Standard.General.Source.Raw.Deadline
open PartC (Site)
open Compile
set_option autoImplicit false

variable {service : Nat → Nat} {ns n : Nat} {site : Site} {s : Script}

-- Relate the external service number to observations of one execution.
-- The reading is the number of completed source transitions at a poll,
-- never a conversion factor between Lean steps and elapsed nanoseconds.
structure Poll where
  elapsed : Nat
  steps : Nat

def Observed (job : Host.Process) (ns progress : Nat) (previous : List Poll) (last : Poll) :=
  progress = last.steps ∧
  (previous ++ [last]).Pairwise (fun a b => a.elapsed ≤ b.elapsed ∧ a.steps ≤ b.steps) ∧
  (∀ p ∈ previous, p.elapsed < ns ∧ job.eval p.steps 0 job.initial = none) ∧
  (ns ≤ last.elapsed ∨ (job.eval last.steps 0 job.initial).isSome)

theorem firstMiss {job : Host.Process} {prior last}
    (polls : Observed job ns (service (slot n ns)) prior last) :
    job.eval (service (slot n ns)) 0 job.initial = none ↔
    ns ≤ last.elapsed ∧ job.eval last.steps 0 job.initial = none ∧
      ∀ p ∈ prior, p.elapsed < ns := by
  rw [polls.1]
  constructor
  · intro failed
    exact ⟨polls.2.2.2.resolve_right (by simp [failed]),failed,fun p h => (polls.2.2.1 p h).1⟩
  · exact fun h => h.2.1

-- Each preceding job must have completed with the *right* result arity.
-- Select the actual continuation with both the returned value and heap.
inductive Miss (work : Nat → Nat) (duration : Nat) : Nat → Script → Site → Prop where
  | here {p job next i} : Host.Process.eval job (work (slot i duration)) 0 job.initial = none →
      Miss work duration i (.request p job next) p
  | later {p job next z vs i failed} :
      Host.Process.eval job (work (slot i duration)) 0 job.initial = some z →
      Host.answer .value z.reason = some vs →
      Miss work duration (i+1) (next vs z.final) failed →
      Miss work duration i (.request p job next) failed

theorem rejects (late : Miss service ns n s site) (tail w es) :
    Flow.resolve w es ((monitor service ns n s).plan tail) =
      some (.invalid (expired site) []) := by
  induction late generalizing es with
  | here stopped => rw [monitor,stopped]; rfl
  | @later p job next z vs i failed hit answer _ ih =>
    simp only [monitor,hit,Option.isSome_some,↓reduceIte]
    exact (delivers (Host.Process.finished.mpr ⟨_,hit⟩) answer _ _ _).trans (ih _)

theorem unique {other} (a : Miss service ns n s site) (b : Miss service ns n s other) :
    site = other := by
  let tail := Flow.Plan.reject (expired site) []
  let w : ThorShipReads.World := fun _ => none
  have same := (rejects a tail w []).symm.trans (rejects b tail w [])
  simpa [expired] using same

theorem preserves (ok : ∀ pos, ¬Miss service ns n s pos) (tail w es) :
    Flow.resolve w es ((monitor service ns n s).plan tail) =
      Flow.resolve w es (s.plan tail) := by
  induction s generalizing n es with
  | gap | finish => rfl
  | request p job next ih =>
    cases hit : job.eval (service (slot n ns)) 0 job.initial with
    | none => exact (ok p (.here hit)).elim
    | some z =>
      have real := Host.Process.finished.mpr ⟨_,hit⟩
      simp only [monitor,hit,Option.isSome_some,↓reduceIte]
      cases out : Host.answer .value z.reason with
      | none => rw [failure real out, failure real out]
      | some vs =>
        rw [delivers real out, delivers real out]
        exact ih vs z.final (fun pos bad => ok pos (.later hit out bad)) _

-- The only new answer is an error at the first missed site.
theorem result (service ns n s) :
    (∀ tail w es, Flow.resolve w es ((monitor service ns n s).plan tail) =
        Flow.resolve w es (s.plan tail)) ∨
    ∃ p, Miss service ns n s p ∧ ∀ tail w es,
      Flow.resolve w es ((monitor service ns n s).plan tail) =
        some (.invalid (expired p) []) := by
  by_cases late : ∃ p, Miss service ns n s p
  · obtain ⟨p,bad⟩ := late
    exact .inr ⟨p,bad,rejects bad⟩
  · exact .inl (preserves (fun p h => late ⟨p,h⟩))

-- Earlier replies still reach the same continuations if every actual
-- job gets at least as much service.
theorem increase {other : Nat → Nat} {m}
    (more : ∀ i, service (slot i ns) ≤ other (slot i m))
    (ok : ∀ p, ¬Miss service ns n s p) (p) : ¬Miss other m n s p := by
  intro bad
  induction bad with
  | @here p job next i hit =>
    apply ok p
    apply Miss.here
    cases old : job.eval (service (slot i ns)) 0 job.initial with
    | none => rfl
    | some z =>
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (more i)
      rw [e,Host.Process.stable old k] at hit
      contradiction
  | @later p job next z vs i failed hit answer _ ih =>
    cases old : job.eval (service (slot i ns)) 0 job.initial with
    | none => exact ok p (.here old)
    | some z' =>
      cases Host.Process.unique hit old
      exact ih (fun pos h => ok pos (.later old answer h))

theorem reached (hole : Audit.Needs (monitor service ns n s)) : Audit.Needs s := by
  induction s generalizing n with
  | gap => exact .gap
  | finish => cases hole
  | request p job next ih =>
    rw [monitor] at hole
    split at hole
    · cases hole with
      | after hit answer missing => exact .after hit answer (ih _ _ missing)
    · cases hole

-- A finite deadline always produces a finite witness or exposes an
-- unfinished source rule. The test witness bound does not pick a timeout.
theorem finite (service ns n s es seen) :
    (∃ k out, (monitor service ns n s).sample k es seen = some out) ∨
      Audit.Needs (monitor service ns n s) := by
  induction s generalizing n es seen with
  | gap => exact .inr .gap
  | finish f => exact .inl ⟨0,⟨f,es,seen.reverse⟩,rfl⟩
  | request p job next ih =>
    let k := service (slot n ns)
    cases hit : job.eval (service (slot n ns)) 0 job.initial with
    | none =>
      rw [monitor,hit]
      exact .inl ⟨0,⟨_,es,seen.reverse⟩,rfl⟩
    | some z =>
      simp only [monitor,hit,Option.isSome_some,↓reduceIte]
      cases status : Host.answer .value z.reason with
      | none =>
        exact .inl ⟨k,⟨.invalid (Flow.jobCause p z.reason) [],es,((p,[])::seen).reverse⟩,
          by simp [k,Script.sample,hit,status]⟩
      | some vs =>
        rcases ih vs z.final (n+1) (es ++ z.effects) ((p,vs)::seen) with ⟨r,out,completed⟩|missing
        · left
          refine ⟨k+r,out,?_⟩
          have enough := Audit.longer completed k
          rw [Nat.add_comm] at enough
          simpa [k,Script.sample,Host.Process.stable hit r,status] using enough
        · exact .inr (.after (Host.Process.finished.mpr ⟨_,hit⟩) status missing)

-- Lift to the actual source request. In particular a deadline cannot
-- substitute a different successful value, heap, ABI, trace or verdict.
theorem command {env p x i ms} (entry : Scope.Entry env p x i)
    (on : Compile.native p (Reviewed.canonical i))
    (timed : limit (Requests.key (Reviewed.canonical i)).command = some (ms+1)) :
    let j := Requests.key (Reviewed.canonical i)
    let w := Physical.effective x
    let before := match Raw.collect w p j with
      | none => Script.gap
      | some b => Initial.start j b
    (∀ tail, language env (extend tail) p x =
      (Flow.resolve w [] (before.plan (tail p (Reviewed.canonical i)))).map (i.settings p,·)) ∨
    ∃ pos, Miss p.budget (ms+1) 0 before pos ∧
      ∀ tail, language env (extend tail) p x =
        some (i.settings p,.invalid (expired pos) []) := by
  intro j w before
  have eq : source w p (Reviewed.canonical i) = monitor p.budget (ms+1) 0 before := by
    simp only [source,on,↓reduceIte,before,j]
    cases Raw.collect w p (Requests.key (Reviewed.canonical i)) <;>
      simp [interpret,apply,timed,monitor]
  rcases result p.budget (ms+1) 0 before with same|⟨pos,late,refusal⟩
  · exact .inl (fun tail => by
      rw [language,Flow.selected entry,agreement,eq,same])
  · exact .inr ⟨pos,late,fun tail => by
      rw [language,Flow.selected entry,agreement,eq,refusal]; rfl⟩


end Production.Standard.General.Source.Raw.Deadline
