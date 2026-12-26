import P3DriverImports

namespace Production.Load.Bound
open PartC Physical
open ThorShipReads (World run capture)
set_option autoImplicit false
set_option maxHeartbeats 1400000

-- Distinguish a failed request with a physical response from an
-- unavailable observation. Only the former justifies an incomplete view.
structure Interrupted (p : Platform) (x : Input) (src : Origins.Prepared)
    (img : ThorFrontDiscovery.Image) (q : Walk) : Prop where
  entry : run (effective x) (Origins.prepare p (Origins.request x)) = some src
  go : launches x src.command
  selected : Syntax.config p x src = some img
  visited : Walked (effective x) (Imports.queue (Imports.library p src.root) img) src.root q
  pending : q.pending ≠ []
  stopped : run (effective x)
    (Search.recover (advance (Imports.queue (Imports.library p src.root) img) q)) = some none

variable {p : Platform} {x : Input} {src : Origins.Prepared} {img : ThorFrontDiscovery.Image} {q : Walk}

theorem Interrupted.failed (h : Interrupted p x src img q) :
    run (effective x) (advance (Imports.queue (Imports.library p src.root) img) q) = none := by
  cases test : run (effective x) (advance (Imports.queue (Imports.library p src.root) img) q) with
  | none => rfl
  | some next =>
    have same := Search.hit test
    rw [h.stopped] at same
    cases same

theorem Interrupted.incomplete (h : Interrupted p x src img q) :
    ∃ depth, run (effective x) (Syntax.read p src depth) = some (.incomplete q) := by
  have walk : Walked (effective x)
      (Imports.queue (Imports.library p src.root) {img with overlay := []}) src.root q := h.visited
  have config := Syntax.eraseOverlay h.selected
  simp only at config
  unfold Syntax.read
  rw [config]
  apply Syntax.arrival (n := 1) walk
  rw [Syntax.visit,ite_eq_right h.pending,ThorShipReads.chain]
  have stop : run (effective x) (Search.recover (advance
      (Imports.queue (Imports.library p src.root) {img with overlay := []}) q)) = some none := h.stopped
  rw [stop]
  rfl

theorem Interrupted.refused {a : Attempt} (h : Interrupted a.platform x src img q)
    (fail : Early) :
    execute (loader (driver fail)) a x = .refused (report fail a.platform x (.incomplete q)) := by
  obtain ⟨log,_,beginAt⟩ := starts h.entry h.go h.selected fail
  let start := session a.platform x src img log
  obtain ⟨log',arrive⟩ := liftWalk (s := start) h.visited (driver fail) a
  have stopped : capture (effective x)
      (advance (Imports.queue (Imports.library a.platform src.root) img) q) = none := by
    have bad := h.failed
    rw [← ThorShipReads.agreement] at bad
    exact Option.map_eq_none_iff.mp bad
  apply reached
  refine .next (t := State.directory (enqueue start)) ?_ (arrive _ (.halt ?_))
  · simp [loader,step,beginAt,start]
  · simp [loader,step,h.pending,expand,start,session,stopped,driver]

theorem Interrupted.observe (h : Interrupted p x src img q) (rules : Locals.Rules)
    {c cs} (negative : run (effective x) (rules.failure p src (.incomplete q)) = some (some (c,cs))) :
    ∃ trace, Origins.observe (Locals.judge rules) p x =
      some ((src.settings p,.rejects c cs),trace) ∧ ThorShipReads.valid (effective x) trace := by
  obtain ⟨n,seen⟩ := h.incomplete
  have ok : run (effective x) (Origins.job (Locals.judge rules) p (Origins.request x) n) =
      some (src.settings p,.rejects c cs) := by
    simp [Origins.job,ThorShipReads.chain,h.entry,seen,Locals.judge,negative,Locals.failureReading,run]
  rw [← ThorShipReads.agreement] at ok
  obtain ⟨⟨r,log⟩,read,eq⟩ := Option.map_eq_some_iff.mp ok
  change r = _ at eq
  subst r
  have found := Origins.finite.mpr ⟨n,read⟩
  exact ⟨log,found,Origins.validLog found⟩

open Standard.Packages in
theorem Interrupted.diagnostic {a : Attempt} (h : Interrupted a.platform x src img q)
    {rows e} (found : importsAt a.platform src q = some rows)
    (bad : run (effective x) (Missing.first rows) = some (some e)) (rules : Locals.Rules) :
    Origins.classify (Locals.judge (withImports rules)) a.platform x =
      .rejects (Missing.cause e) [] ∧
    ∃ ds, execute (loader (driver (withImports rules).failure)) a x = .refused ds ∧
      ds.map Production.cause = [Missing.cause e] := by
  have one := negative found bad rules.failure
  obtain ⟨log,seen,_⟩ := h.observe (withImports rules) one
  exact ⟨by simp [Origins.classify,seen],
    _,h.refused (withImports rules).failure,causes _ _ _ _ h.entry one⟩

end Production.Load.Bound
