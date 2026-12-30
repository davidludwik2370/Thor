import VtInputChecks
import VtCallChecks

namespace Practical.Verdicts.ProjectChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases InputChecks CallChecks General General.Source

-- The resolved presence of a conditional declaration selects the tail
-- of this example. The loop and the caller are specified by hand.
def text := "package main\nwhen FLAG { revisit :: 1 }\nmain :: proc() {}\n"
def revisit (p : Startup.Project) :=
  (Raw.resolve p.input.files p.input.answers ⟨site 0,"revisit",none,[]⟩).isSome

def semantics (p : Startup.Project) := execute (revisit p)

def split (b : Bool) : Probe.Plan (execute b) where
  fork frame := match frame with | Frame.reader _ => true | _ => false
  covers := by
    intro pc i
    change Frame at pc
    cases pc <;> cases i <;> first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩

def sample (b : Bool) (xs : List Path.Start) : Search.Search (execute b) :=
  ⟨split b,none,6,xs⟩

def paths : (b : Bool) → Alternative.Review (execute b)
  | false => ⟨sample false [Cases.main,another],.composed proof⟩
  | true => ⟨sample true [Cases.main,another],.absent⟩

def review (p : Startup.Project) (a : Startup.Audit) : Decision.Review semantics :=
  ⟨p,a,paths (revisit p)⟩

-- samples
#guard (Search.result (sample true [⟨[],[256]⟩])).answer == .unresolved &&
  (Search.result (sample false [Cases.main,another])).answer == .unresolved &&
  (Search.result (sample true [⟨[],[255]⟩])).answer ==
    .witnessed [site 1,site 6,site 2,site 3,site 4]
-- incomplete
#guard (Search.result {(search {}) with domain := none,samples := [Cases.main,another]}).answer ==
    .unresolved &&
  (Search.result {(search {extra := .nilCall}) with domain := none,samples := [Cases.main]}).answer ==
    .unresolved

-- activeContinuation
#guard (src text (some false)).any fun safe =>
  (src text (some true)).any fun bad =>
    let goodRun := review safe (recognized safe)
    let wrong := review bad (recognized safe)
    let fault := review bad (recognized bad)
    Decision.verdict goodRun == .safe &&
      Decision.result goodRun == .invariant &&
      Decision.verdict wrong == .undetermined && Decision.shownTrace wrong == [] &&
      Decision.verdict fault == .unsafeCode && Report.status fault == 3 &&
      Guarantee.confirms fault ⟨Cases.main,[0,0,1,0],0⟩ &&
      !Guarantee.confirms fault ⟨Cases.main,[0,0,0,0],0⟩ &&
      Replay.consistent basic (Report.render goodRun []) &&
      Replay.consistent basic (Report.render fault [])

theorem complete {p a} (good : Decision.verdict (review p a) = .safe) :
    revisit p = false ∧ ∀ w, Path.clear (semantics p) w := by
  refine ⟨?_,(Guarantee.clear _ good).2⟩
  have ok : Safe (memory (execute (revisit p))) := Decision.allEntries _ good
  cases h : revisit p
  · rfl
  · rw [h] at ok; exact (cannotIgnoreCaller ok).elim

end Practical.Verdicts.ProjectChecks
