import P3Publish

namespace Production
open PartC
set_option autoImplicit false

namespace FinitePass
variable {X Y K : Type} {m : Machine X Y K} {a : Attempt}
  {x : X} {s : m.State} {y : Answer Y}

theorem tail (path : Reach m a x s) (ran : Runs m a (m.enter a x) y) :
    Runs m a s y := by
  induction path with
  | initial => exact ran
  | advance _ step ih =>
    cases ih with
    | halt stop => rw [step] at stop; contradiction
    | next follow rest => rw [step] at follow; cases follow; exact rest

theorem finite (ran : Runs m a s y) : ∃ n, Duration m a s n := by
  induction ran with
  | halt stop => exact ⟨0,.stop stop⟩
  | next step _ ih =>
    obtain ⟨n,du⟩ := ih
    exact ⟨n+1,.advance step du⟩

theorem branches {d : Domain X} {src : Language X} {dst : Language Y}
    (ok : ∀ a x, demanded d src a x →
      ∃ result, Runs m a (m.enter a x) result ∧ ExitOK src dst a.platform x result) :
    Development.Branches m d src dst := by
  intro k
  constructor
  · intro a x s t req path _ step
    obtain ⟨_,run,_⟩ := ok a x req
    exact finite (tail (.advance path step) run)
  · intro a x s res req path _ stop
    obtain ⟨y,run,valid⟩ := ok a x req
    rwa [runUnique _ _ _ _ _ (.halt stop) (tail path run)]

end FinitePass

namespace Publication
open Delivery

-- The printer executes precisely four states on a successful request.
-- Storage and worker behavior belongs to the execution of the program.
-- A proof of those behaviors cannot come from a nonexistent print state.
theorem stages (assets : Assets) (s : Work) :
    (emitter assets).kind s ≠ .storage ∧ (emitter assets).kind s ≠ .worker := by
  cases s <;> simp [emitter]

def Files (assets : Assets) (d : Domain Lowered) (src : Language Lowered) :=
  ∀ a l, demanded d src a l →
    ∃ rs, ThorShipReads.run a.platform.resources (assets l) = some rs ∧
      ((sources l.pieces ++ l.helpers ++ rs).map Prod.fst).Nodup

def Compatible (assets : Assets) (d : Domain Lowered) (src : Language Lowered) :=
  ∀ a l rs, d a l → src.valid a.platform l →
    ThorShipReads.run a.platform.resources (assets l) = some rs →
      Cut.Consistent d src (execute (emitter assets)) a.platform (assembled l rs)

theorem run {assets a l rs} (read : ThorShipReads.run a.platform.resources (assets l) = some rs)
    (unique : ((sources l.pieces ++ l.helpers ++ rs).map Prod.fst).Nodup) :
    Runs (emitter assets) a ((emitter assets).enter a l) (.done (assembled l rs)) := by
  refine .next rfl (.next rfl (.next (t := Work.finish l (assembled l rs)) ?_ (.halt ?_)))
  · simp [emitter,read,assembled]
  · change Move.halt (finish (assembled l rs)) = _
    unfold finish
    split
    · rfl
    · exact absurd unique (by assumption)

theorem branches {assets d src} (files : Files assets d src)
    (same : Compatible assets d src) :
    Development.Branches (emitter assets) d src (Cut.language d src (execute (emitter assets))) := by
  apply FinitePass.branches
  intro a l req
  obtain ⟨rs,read,unique⟩ := files a l req
  have actual := run read unique
  have fromL : Cut.From d (execute (emitter assets)) a.platform (assembled l rs) l :=
    ⟨a,rfl,req.1,reached actual⟩
  refine ⟨_,actual,?_,?_⟩
  · intro valid
    exact Cut.carries (same a l rs req.1 valid read) ⟨fromL,valid⟩
  · intro bad
    exact ⟨⟨l,fromL,bad⟩,fun _ ds => ds l ⟨fromL,bad⟩⟩

end Publication
end Production
