import P3GeneralActivation
import P3FlowChecks

/- A source history must be recoverable from the very transitions that
   supply the command observation. Missing provenance or an expired
   ticket prevents certification. Neither alters the source outcome. -/
namespace Production.Standard.General.History.Recorded
open PartC Lifetime
set_option autoImplicit false

def identified (r : Row) : Bool :=
  match accessed r.op, r.routes with
  | none, [] => true
  | some w, [a] =>
    a.allocation == w && a.epoch.isSome &&
      r.before.shared.owners.lookup (Production.origin w.base) == a.epoch
  | _, _ => false

theorem authorizedRow {r : Row} (ok : identified r) : current r := by
  unfold identified at ok
  split at ok
  · rename_i miss empty
    simp [current,miss,empty]
  · rename_i w a hit only
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨?_,?_⟩
    · intro u found
      rw [hit] at found
      cases found
      exact ⟨a,by simp [only],ok.1.1⟩
    · intro b mem
      rw [only] at mem
      obtain rfl := List.mem_singleton.mp mem
      simp [AccessPath.current,ok.1.1,ok.2]
  · contradiction

variable {m : Flow.Machine}

-- Fuel bounds a finite witness, never the program. This records the
-- default successor. A separate outer choice enumerates caller paths.
def collect (locate : Resolve m) :
    Nat → Flow.Config m → Option (List Row × Flow.Answer)
  | 0, _ => none
  | n+1, q =>
    match Flow.first (m := m) q with
    | .inl result => some ([],⟨[],result,q.1.shared⟩)
    | .inr e => do
      let step := row locate q e
      guard (Flow.passes q.1 e.access && identified step)
      let (xs,a) ← collect locate n e.after
      return (step :: xs,{a with output := e.out.toList ++ a.output})

variable {locate : Resolve m} {n : Nat} {q : Flow.Config m} {xs : List Row} {a : Flow.Answer}

theorem exactTrace (ran : collect locate n q = some (xs,a)) :
    Flow.finish (m := m) n q = some a ∧ authorized xs ∧
    ∃ last, Segment locate q xs last ∧ Flow.first (m := m) last = .inl a.result ∧
      last.1.shared = a.shared := by
  induction n generalizing q xs a with
  | zero => contradiction
  | succ n ih =>
    rw [collect] at ran
    cases hit : Flow.first (m := m) q with
    | inl result =>
      rw [hit] at ran
      cases ran
      exact ⟨by simp [Flow.finish,hit],by simp [authorized],q,.done _,hit,rfl⟩
    | inr e =>
      rw [hit] at ran
      obtain ⟨_,passed,more⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨tail,answer⟩,later,last⟩ := Option.bind_eq_some_iff.mp more
      cases last
      simp [guard,failure] at passed
      obtain ⟨computed,valid,u,path,done,heap⟩ := ih later
      refine ⟨by simp [Flow.finish,hit,passed.1,computed],?_,u,
        .more ⟨0,hit⟩ (Flow.passesIff.mp passed.1) path,done,heap⟩
      intro step mem
      rcases List.mem_cons.mp mem with rfl|used
      · exact authorizedRow passed.2
      · exact valid step used

theorem traceUnique {ys b} (x : collect locate n q = some (xs,a))
    (y : collect locate n q = some (ys,b)) : xs = ys ∧ a = b :=
  Prod.mk.inj (Option.some.inj (x.symm.trans y))

end Production.Standard.General.History.Recorded
