import P3VetDelivery

/- A complete bounded search admits an independent inductive derivation.
   The certificate counts paths, not procedures or loop iterations. -/
namespace Production.Vetting.Replay
open Native PartC
set_option autoImplicit false

inductive Complete : Nat → List Visit → Prop
  | done : Complete 0 []
  | leaf {n vs} : Complete n vs → Complete (n+1) (.ended :: vs)
  | fork {n vs} : Complete (n+2) vs → Complete (n+1) (.fork :: vs)

theorem exactQueue {n fuel blocked xs} (ok : visit n fuel blocked xs = some .exhausted) :
    blocked = false ∧ xs.length ≤ fuel ∧ Complete n xs := by
  induction xs generalizing n fuel blocked with
  | nil =>
    cases n <;> cases blocked <;> simp [visit] at ok
    exact ⟨rfl,Nat.zero_le _,.done⟩
  | cons v vs ih =>
    cases n with
    | zero => simp [visit] at ok
    | succ n =>
      cases v with
      | fork | ended | blocked =>
        cases fuel with
        | zero => simp [visit] at ok
        | succ k =>
          simp only [visit,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] at ok
          obtain ⟨clear,bound,rest⟩ := ih ok
          first
          | contradiction
          | exact ⟨clear,Nat.succ_le_succ bound,.fork rest⟩
          | exact ⟨clear,Nat.succ_le_succ bound,.leaf rest⟩
      | violation | invariant | budget =>
        simp only [visit,Nat.succ_ne_zero,↓reduceIte] at ok
        split at ok <;> cases ok

theorem Complete.run {n xs} (proof : Complete n xs) {fuel} (enough : xs.length ≤ fuel) :
    visit n fuel false xs = some .exhausted := by
  induction proof generalizing fuel with
  | done => rfl
  | leaf h ih | fork h ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at enough
      exact ih enough

theorem exhaustion (a : Analysis) :
    run a = some .exhausted ↔
      a.mains = 1 ∧ a.visits.length ≤ pathLimit ∧ Complete 1 a.visits := by
  unfold run
  by_cases h : a.mains = 1
  · simp only [h,↓reduceIte,true_and]
    exact ⟨fun ok => (exactQueue ok).2,fun ⟨enough,closed⟩ => closed.run enough⟩
  · simp [h]

theorem Complete.count {n xs} (proof : Complete n xs) :
    xs.count .ended = n + xs.count .fork := by
  induction proof with
  | done => rfl
  | leaf _ ih | fork _ ih =>
    simp at *
    omega

theorem completedPaths {a : Analysis} (ok : run a = some .exhausted) :
    a.visits.length ≤ 32 ∧ a.visits.count .ended = 1 + a.visits.count .fork :=
  ⟨((exhaustion a).mp ok).2.1, ((exhaustion a).mp ok).2.2.count⟩

-- Even the last queued gap is enough to prevent exhaustion.
theorem Complete.noGap {n xs} (proof : Complete n xs) : Visit.blocked ∉ xs := by
  induction proof with
  | done => simp
  | leaf _ ih | fork _ ih => simpa using ih

-- A replaced prefix is recorded as invariant, never as an
-- unresolved path followed by a second, independent success.
theorem whole {n fuel blocked xs} (ok : visit n fuel blocked xs = some .invariant) :
    blocked = false ∧ Visit.blocked ∉ xs ∧ Visit.invariant ∈ xs := by
  induction xs generalizing n fuel blocked with
  | nil => cases n <;> cases blocked <;> cases ok
  | cons v vs ih =>
    cases n with
    | zero => simp [visit] at ok
    | succ n =>
      cases v with
      | fork | ended | blocked =>
        cases fuel with
        | zero => simp [visit] at ok
        | succ k =>
          simp only [visit,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] at ok
          obtain ⟨clear,valid,cap⟩ := ih ok
          first | contradiction | simp [clear,valid,cap]
      | violation | budget =>
        simp only [visit,Nat.succ_ne_zero,↓reduceIte] at ok
        split at ok <;> cases ok
      | invariant => cases blocked <;> cases vs <;> simp [visit] at ok ⊢

theorem noGap {c r} (ok : consistent c r) (safe : r.verdict = .safe) :
    Visit.blocked ∉ r.analysis.visits := by
  rcases alternatives ok safe with paths|other
  · exact ((exhaustion _).mp paths).2.2.noGap
  · unfold run at other
    split at other
    · exact (whole other).2.1
    · split at other <;> cases other

-- Close the connection through the command on the selected source.
-- A fallback must really have been observed. The proof cannot select
-- this alternative simply because a search failed to finish.
theorem discharged {book t a x opt b c answer log n r}
    (correct : Standard.Correct book t)
    (fair : Schedule.Fair a.choices) (valid : book a.platform x = some (opt,.valid b))
    (cmd : Client.Request x c .vet) (actual : Client.Exit t.processor a x answer log n)
    (sent : log.reports = [r]) (safe : r.verdict = .safe) :
    Safe b.memory ∧ Visit.blocked ∉ r.analysis.visits ∧
    ((r.analysis.visits.length ≤ 32 ∧ Complete 1 r.analysis.visits) ∨
     Visit.invariant ∈ r.analysis.visits) := by
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,_,_,_,report,sound,_,ok⟩ :=
    correct.vet _ _ _ _ _ fair valid cmd
  obtain ⟨rfl,rfl,_⟩ := Client.unique actual seen
  cases (List.cons.inj (sent.symm.trans report)).1
  rw [Sound,safe] at sound
  refine ⟨sound.2.2.2,noGap ok safe,?_⟩
  rcases alternatives ok safe with paths|other
  · exact .inl ((exhaustion _).mp paths).2
  · unfold run at other
    split at other
    · exact .inr (whole other).2.2
    · split at other <;> cases other

end Production.Vetting.Replay
