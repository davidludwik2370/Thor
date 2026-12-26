import ThorRunOutput

/- Tie the static phase, diagnostic, exact emitted bytes and every possible
   checked reuse of these inputs to a single source derivation. -/
namespace ThorRunInput
open ThorInput (Bytes Edit word)
open ThorRunOutput (Hints render Success)
open ThorReuse (Inputs Env fresh derive covered)
open ThorFresh (Result)

structure Unit where
  plan : ThorRunParse.Plan
  src : Bytes
  path : Bytes
  dependencies : List Bytes := []
  imports : List Edit := []

def inputs (env : Env) (u : Unit) (deps : List ThorReuse.Unit) (assets : ThorReuse.Files) : Inputs :=
  ⟨env,⟨u.path,u.src,u.dependencies,[]⟩ :: deps,assets,u.plan.job⟩

def emit (env : Env) (h : Hints) (u : Unit) (answer : Result) :=
  render u.src h u.plan env.debug u.imports answer

def acceptsUnit (env : Env) (h : Hints) (u : Unit) (deps : List ThorReuse.Unit)
    (assets : ThorReuse.Files) (dst : Bytes) :=
  let i := inputs env u deps assets
  covered i && env.target == env.host &&
    decide (emit env h u (derive i) = some dst)

def Bound (env : Env) (h : Hints) (u : Unit) (deps : List ThorReuse.Unit)
    (assets : ThorReuse.Files) (dst : Bytes) :=
  let i := inputs env u deps assets
  covered i ∧ env.target = env.host ∧ Success (fresh i) ∧
    emit env h u (fresh i) = some dst ∧
    (∀ candidate, emit env h u (ThorReuse.use i candidate) = some dst) ∧
    (∀ v, fresh i = .folded v →
      ThorReuse.check i ⟨i,ThorFresh.wire v⟩ = some v ∧
      ThorRunOutput.stores v = v.fields.map Int.ofNat ∧
      (ThorRunOutput.renderTree u.src h env.debug v true u.plan.job.expr true 0).sites =
        [ThorFresh.select env.debug u.plan.job.expr]) ∧
    (∀ r v, ThorReuse.check i r = some v → r.packet = ThorFresh.wire v ∧
      fresh i = .folded v ∧
      ∀ k, let a := ThorFresh.restore v k
           let b := ThorFresh.restore v (k + ThorStorage.count (ThorFresh.storage v))
           ThorStorage.flatten a = ThorFresh.storage v ∧ ThorStorage.flatten b = ThorFresh.storage v ∧
           (ThorStorage.roots a ++ ThorStorage.roots b).Nodup)

theorem unit_checked {env h u deps assets dst}
    (ok : acceptsUnit env h u deps assets dst) : Bound env h u deps assets dst := by
  simp [acceptsUnit,ThorReuse.cold] at ok
  refine ⟨ok.1.1,ok.1.2,ThorRunOutput.success ok.2,ok.2,?_,?_,?_⟩
  · intro candidate
    rw [ThorReuse.warm]
    exact ok.2
  · intro v done
    exact ⟨ThorReuse.publishable ok.1.1 ok.1.2 done,(ThorRunOutput.written v).1,
      ThorRunOutput.selected_once _ _ _ _ _ _ true _⟩
  · intro r v hit
    exact ⟨(ThorReuse.valid hit).2.2.2.2,(ThorReuse.restored hit 0).1,
      fun k => (ThorReuse.restored hit k).2⟩

theorem diagnostic {env h u deps assets} (bad : ¬ Success (fresh (inputs env u deps assets)))
    (dst : Bytes) : acceptsUnit env h u deps assets dst = false := by
  cases e : acceptsUnit env h u deps assets dst with
  | false => rfl
  | true => exact (bad (unit_checked e).2.2.1).elim

def read (src path : Bytes) : Option Unit := do
  let plan ← ThorRunParse.read src
  guard (ThorRunOutput.supported plan)
  return {plan,src,path}

def supported (env : Env) (u : Unit) :=
  ThorFresh.evaluate u.plan.job env.debug env.mode != .outside

def accepts (env : Env) (src path dst : Bytes) (h : Hints) :=
  match read src path with
  | none => false
  | some u => acceptsUnit env h u [] [] dst

theorem checked {env src path dst h} (ok : accepts env src path dst h) :
    ∃ u, read src path = some u ∧ Bound env h u [] [] dst := by
  unfold accepts at ok
  split at ok
  · contradiction
  · exact ⟨_,by assumption,unit_checked ok⟩

-- Concrete canonical packets can be checked independently of the cache
-- namespace, lookup mechanism and any digest or metadata in a record.
def packet (env : Env) (src path value : Bytes) : Bool :=
  match read src path with
  | none => false
  | some u =>
    let i := inputs env u [] []
    (ThorReuse.check i ⟨i,value⟩).isSome

theorem serialized {env src path value} (ok : packet env src path value) :
    ∃ u v, read src path = some u ∧ fresh (inputs env u [] []) = .folded v ∧
      value = ThorFresh.wire v := by
  unfold packet at ok
  split at ok
  · contradiction
  · obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,v,by assumption,(ThorReuse.valid h).2.2.2⟩

end ThorRunInput
