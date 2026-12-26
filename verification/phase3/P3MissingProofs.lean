import P3DriverFailure
import P3PackageProofs
import P3Ordinary

namespace Production.Standard.Packages.Missing
open PartC Physical
open ThorShipReads (World run)
set_option autoImplicit false

-- A depth witnesses a halted frontier. Arriving at an arbitrary prefix
-- or having no reply at all is insufficient to select this source rule.
def detected (w : World) (p : Platform) (i : Origins.Prepared) (n : Nat) : Option Origin := do
  guard (admits p i)
  let _ ← i.entries.head?
  let c := context p i
  let q := Discovery.after w (requests c) i.root n
  guard (!q.pending.isEmpty)
  let .none ← run w (Search.recover (advance (requests c) q)) | none
  missingAt w c q

theorem decision {w p i n edge} (hit : detected w p i n = some edge)
    (more : Flow.Source) (es : List Effect) :
    Flow.resolve w es (extend more p i) = some (.invalid (cause edge) []) := by
  by_cases ok : admits p i = true
  · cases entry : i.entries.head? with
    | none => simp [detected,guard,failure,ok,entry] at hit
    | some e =>
      let c := context p i
      let q := Discovery.after w (requests c) i.root n
      by_cases pending : q.pending = []
      · simp [detected,guard,failure,ok,entry,show Discovery.after w (requests (context p i)) i.root n = q from rfl,
          pending] at hit
      have cond : (!q.pending.isEmpty) = true := by simp [pending]
      simp only [detected,guard,ok,entry,↓reduceIte,bind,pure,Option.bind_some] at hit
      rw [ite_eq_left cond] at hit
      simp only [Option.bind_some] at hit
      cases reply : run w (Search.recover (advance (requests c) q)) with
      | none => rw [reply] at hit; contradiction
      | some r =>
        rw [reply] at hit
        cases r with
        | some => contradiction
        | none =>
          have stop : run w (advance (requests c) q) = none := by
            cases h : run w (advance (requests c) q) with
            | none => rfl
            | some => have bad := Search.hit h; rw [reply] at bad; cases bad
          have endAt := Discovery.atDepth (n := n) (q := q) rfl (.inr stop)
          simp only [extend,entry,ok,↓reduceIte,Flow.resolve]
          rw [endAt]
          exact whenIncomplete pending hit e.dir (more p i) es
  · simp [detected,guard,failure,ok] at hit

structure Applies (env : Scope.Equipment) (p : Platform) (x : Input)
    (i : Origins.Prepared) (n : Nat) (edge : Origin) : Prop where
  entry : Scope.Entry env p x i
  scalar : Reference.readFile p i = none
  block : Blocks.recognize p i = none
  calls : Calls.recognize p (Reviewed.canonical i) = none
  diagnosed : detected (effective x) p (Reviewed.canonical i) n = some edge

theorem fixed {env p x i n e} (found : Applies env p x i n e) (more : Flow.Source) :
    Reviewed.standard env more p x = some (i.settings p,.invalid (cause e) []) := by
  rw [Reviewed.afterScalar found.entry found.scalar]
  simp only [Blocks.extend,found.block,Reviewed.sharedSource,Calls.extend,found.calls]
  rw [decision found.diagnosed]
  rfl

theorem ordinary {t : Tools} {more : Flow.Source} {a : Attempt} {x i n e act cmd}
    (correct : Correct (Reviewed.standard t.equipment more) t)
    (fair : Schedule.Fair a.choices)
    (found : Applies t.equipment a.platform x i n e)
    (mode : act ∈ [.build,.run,.vet]) (req : Client.Request x cmd act) :
    Reviewed.Denial t a x [cause e] :=
  Reviewed.denial correct fair (fixed found more) mode req

end Production.Standard.Packages.Missing
