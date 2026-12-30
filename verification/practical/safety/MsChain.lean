import MsBundle

namespace Practical.Memory.Chain
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Stack Practical.CheckedFn Practical.Calls Practical.Cleanup.Publication

-- Every attempt advances the raw trace. The target semantics does
-- not rely on an existing certificate for the source or for the callee.
inductive Raw (f : Stack.Frame) (b : Stack.Block) : Point → Safety.Trace → Point → Prop
  | nil {q} : Raw f b q [] q
  | cons {q e log t i} : Target.step q i = .inr e → Raw f b e.after log t →
      Raw f b q (Review.event (policy f b) q e::log) t

structure Done (s : Stack.Source) (f : Stack.Frame) (b : Stack.Block)
    (xs : Safety.Trace) (q : Point) (vs : List Value) : Prop where
  fromBlock : ∃ i, s.block f.key f.pc i = b
  prefixRun : Raw f b (start f b) xs q
  returned : ∃ i, Target.step q i = .inl (.returned vs)

structure Enter (s : Stack.Source) (f : Stack.Frame) (a : Stack.Call) (q : Point)
    (xs : Safety.Trace) (x : Activation.Input) (key : Callee) : Prop where
  cut : ∃ b vs, Done s f b xs q vs ∧ b.target = some a
  saved : parameters a q = some x
  selected : Dispatch.selected a.use (some key)

inductive Run (s : Stack.Source) : Stack.Frame → Safety.Trace → Proposal → Prop
  | leave {f b xs q vs out} : Done s f b xs q vs → b.target = none →
      Bundle.publish b.copy f.arg.heap q.1 (state q) vs = some out → Run s f xs out
  | call {f a q xs x k child out middle rest} : Enter s f a q xs x k →
      Run s (entry k x) middle child →
      Run s (back f a q (balance f xs) child) rest out → Run s f (xs ++ rest) out

inductive Seen (s : Stack.Source) : Stack.Frame → Point → Prop
  | current {f b xs q} : (∃ i, s.block f.key f.pc i = b) →
      Raw f b (start f b) xs q → Seen s f q
  | inside {f a q xs x k t} : Enter s f a q xs x k →
      Seen s (entry k x) t → Seen s f t
  | after {f a q xs x k child t middle} : Enter s f a q xs x k →
      Run s (entry k x) middle child →
      Seen s (back f a q (balance f xs) child) t → Seen s f t

variable {s : Stack.Source} {f : Stack.Frame} {a : Stack.Call} {b : Stack.Block}
  {xs : Safety.Trace} {q p : Point} {vs : List Value} {x : Activation.Input} {k : Callee}
  {out : Proposal}

theorem segment : Raw f b p xs q ↔ Segment.Raw (policy f b) p xs q := by
  constructor
  · intro path
    induction path with
    | nil => exact .nil
    | @cons q e _ _ i here _ tail => exact .cons ⟨i,(Target.one q i).symm.trans here⟩ tail
  · intro path
    induction path with
    | nil => exact .nil
    | cons hit _ tail =>
      obtain ⟨i,here⟩ := hit
      exact .cons ((Target.one _ i).trans here) tail

theorem terminal : Done s f b xs q vs ↔ Finish s f b xs q vs := by
  constructor
  · rintro ⟨block,path,i,stop⟩
    exact ⟨block,segment.mp path,i,(Target.one q i).symm.trans stop⟩
  · rintro ⟨block,path,i,stop⟩
    exact ⟨block,segment.mpr path,i,(Target.one q i).trans stop⟩

theorem entering : Enter s f a q xs x k ↔ Pause s f a q xs x k := by
  constructor
  · rintro ⟨⟨b,vs,d,t⟩,saved,chosen⟩
    exact ⟨⟨b,vs,terminal.mp d,t⟩,saved,(Dispatch.matchesSource ..).mp chosen⟩
  · rintro ⟨⟨b,vs,d,t⟩,saved,chosen⟩
    exact ⟨⟨b,vs,terminal.mpr d,t⟩,saved,(Dispatch.matchesSource ..).mpr chosen⟩

theorem protectedNil {c : Certificate} (closed : Closed s c) (inside : c.region f)
    (ran : Done s f b xs q vs) (site : b.target = some a)
    (selected : Dispatch.selected a.use none) : a.use.guarded :=
  Stack.guarded closed inside (terminal.mp ran) site ((Dispatch.matchesSource ..).mp selected)

theorem results : Run s f xs out ↔ Returns s f xs out := by
  constructor
  · intro run
    induction run with
    | leave done stop sent =>
      rw [Bundle.installed] at sent
      exact .leave (terminal.mp done) stop sent
    | call called _ _ child resume => exact .invoke (entering.mp called) child resume
  · intro run
    induction run with
    | leave done stop sent =>
      refine .leave (terminal.mpr done) stop ?_
      rw [Bundle.installed]
      exact sent
    | invoke called _ _ child resume => exact .call (entering.mpr called) child resume

theorem attempts : Seen s f q ↔ Visit s f q := by
  constructor
  · intro path
    induction path with
    | current hit ran => exact .localRun hit (segment.mp ran)
    | inside called _ child => exact .nested (entering.mp called) child
    | after called ran _ rest => exact .resumed (entering.mp called) (results.mp ran) rest
  · intro path
    induction path with
    | localRun hit ran => exact .current hit (segment.mpr ran)
    | nested called _ child => exact .inside (entering.mpr called) child
    | resumed called ran _ rest => exact .after (entering.mpr called) (results.mpr ran) rest

end Practical.Memory.Chain
