import P3GeneralConditions
import P3GeneralCommandLink

/- A statically selected call. The same candidate supplies the query
   signature, substituted instance, effects and host invocation. A
   discarded arm does not instantiate overloads. -/
namespace Production.Standard.General.Source.Sequence.Static
open PartC Application Application.Callable
set_option autoImplicit false
variable {α : Type}

structure SiteInfo where
  atUse : Site
  need : Staging.Need
  program : Functions.Program
  -- No proposal list until every visible candidate has an answer.
  candidates : Option (List Conditions.Proposal)
  arguments : Callee → Inputs
  host : Callee → Host.Process

noncomputable def job (s : SiteInfo) (h : Header) : Job :=
  ⟨true,s.need,work (Functions.graph s.program) h (s.arguments h.key),s.atUse,s.host h.key⟩

-- None is missing evidence. Only complete formation and eligibility
-- for this resolved group establish no match or a genuine tie.
noncomputable def compile (s : SiteInfo) (active : Bool)
    (off keep : Steps α) (next : List Value → Shared → Steps α) : Option (Steps α) :=
  if !active then some off else
  match s.candidates.bind Conditions.collect with
  | none => none
  | some cs =>
    match Names.best cs with
    | [] => some (.invalid ⟨"check","fn-specialize",s.atUse,[]⟩ [])
    | [_] =>
      match choose s.program.head cs with
      | none => none
      | some cell => some (.stage (job s cell.declared) off keep next)
    | a::b::more => some (.invalid ⟨"check","fn-specialize",s.atUse,
        (a::b::more).map fun c => c.declaration.1⟩ [])

theorem inactive (s off keep next) :
    compile (α := α) s false off keep next = some off := rfl

theorem missing {s : SiteInfo} (gap : s.candidates = none) off keep (next) :
    compile (α := α) s true off keep next = none := by simp [compile,gap]

theorem pending {s : SiteInfo} {ps p} (complete : s.candidates = some ps) (member : p ∈ ps)
    (gap : Conditions.allowed p = none) (off keep : Steps α) (next) :
    compile s true off keep next = none := by
  simp [compile,complete,Conditions.blocked member gap]

theorem builds {s : SiteInfo} {ps cell} (complete : s.candidates = some ps)
    (choice : Conditions.select s.program.head ps = some cell)
    (off keep : Steps α) (next) :
    compile s true off keep next = some (.stage (job s cell.declared) off keep next) := by
  obtain ⟨cs,members,selected⟩ := Option.bind_eq_some_iff.mp choice
  obtain ⟨h,got,_,_⟩ := exactly.mp selected
  have best : ∃ c, Names.best cs = [c] := by
    unfold pick Names.resolve at got
    split at got
    · rename_i win eq
      exact ⟨win,eq⟩
    · contradiction
  obtain ⟨c,win⟩ := best
  simp [compile,complete,members,win,selected]

-- Conversely a scheduled call must have passed every gate. Merely
-- finding an eligible lowered body elsewhere is insufficient.
theorem authorized {s : SiteInfo} {off keep : Steps α} {next j}
    (chosen : compile s true off keep next = some (.stage j off keep next)) :
    ∃ ps, s.candidates = some ps ∧ ∃ p ∈ ps, Conditions.allowed p = some true ∧
      s.program.head p.header.key = some p.header ∧ j = job s p.header ∧
      ∀ q ∈ ps, Conditions.allowed q = some true → p.rank ≤ q.rank := by
  cases available : s.candidates with
  | none => simp [compile,available] at chosen
  | some ps =>
    refine ⟨ps,rfl,?_⟩
    cases cs : Conditions.collect ps with
    | none => simp [compile,available,cs] at chosen
    | some rows =>
      cases best : Names.best rows with
      | nil => simp [compile,available,cs,best] at chosen
      | cons c tail =>
        cases tail with
        | cons => simp [compile,available,cs,best] at chosen
        | nil =>
          cases found : choose s.program.head rows with
          | none => simp [compile,available,cs,best,found] at chosen
          | some cell =>
            have ok : Conditions.select s.program.head ps = some cell := by
              simp [Conditions.select,cs,found]
            obtain ⟨p,mem,passed,linked,rfl,rank⟩ := Conditions.justified ok
            simp [compile,available,cs,best,found] at chosen
            exact ⟨p,mem,passed,linked,chosen.symm,rank⟩

theorem permitted {s : SiteInfo} {off keep : Steps α} {next j cfg demand}
    (chosen : compile s true off keep next = some (.stage j off keep next))
    (scheduled : policy cfg j = .execute demand) :
    ∃ h, s.program.head h.key = some h ∧ j.process = s.host h.key ∧
      ∀ effect, Staging.Has (Functions.graph s.program) h.key effect →
        Staging.allowed cfg.mode (s.need == .explicitValue || s.need == .statement || h.pureFn)
          effect := by
  obtain ⟨_,_,p,_,_,linked,rfl,_⟩ := authorized chosen
  refine ⟨p.header,linked,rfl,fun effect reached => ?_⟩
  exact Staging.transitive (allEffects _ _ _) scheduled reached

end Production.Standard.General.Source.Sequence.Static

