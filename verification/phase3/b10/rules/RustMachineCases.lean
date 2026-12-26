import RustSegmentMachine

namespace Production.Standard.Final.Binding.PackageOps.Segment.Tests
open Boundary Boundary.Contracts
set_option autoImplicit false

-- One preliminary transition, then an observable exit. Both the
-- intermediate and the terminal choices matter for preparation.
private abbrev demo (extra : RustOps.Step Nat → Prop) (stop : RustOps.Step Nat) : RustOps.Machine where
  State := Nat
  visible _ := ⟨[],[]⟩
  step s op := if s = 0 then op = .next none 1 ∨ extra op else op = stop
  required _ _ _ := False

private abbrev chain := demo (fun _ => False)
private def value : Deployment.Expansion := ⟨"file.rs",[],[],[]⟩

theorem forced (op : RustOps.Step Nat) : Advance (chain op) 0 1 := by
  refine Advance.step (m := chain op) (e := none) (b := 1) rfl ?_ (.done _)
  intro step
  simp [chain,demo]

theorem faultChoice :
    ¬ Advance (demo (· = .fault "write") (.exit 0)) 0 1 := by
  intro path
  cases path with
  | step _ only _ =>
    have eq := (only (.fault "write")).mp (by simp [demo])
    cases eq

theorem terminalResult (f : Nat → Option Deployment.Expansion)
    (status : Int) :
    (chain (.exit status)).Builds f 0 value ↔ status = 0 ∧ f 1 = some value := by
  rw [builds _ _ _ (forced _)]
  have only (op) : (chain (.exit status)).step 1 op ↔ op = .exit status := by
    simp [chain,demo]
  have last (q) (r : (chain (.exit status)).Reach 1 q) : q = 1 := by
    induction r with
    | initial => rfl
    | advance _ step ih =>
      subst_vars
      cases (only _).mp step
  constructor
  · intro ok
    have h := ok.2.2 _ .initial _ ((only _).mpr rfl)
    split at h
    · contradiction
    · rename_i eq
      exact ⟨RustOps.Step.exit.inj eq,h⟩
    · contradiction
  · rintro ⟨rfl,hit⟩
    refine ⟨?_,.intro _ ?_,?_⟩
    · intro q r
      cases last q r
      refine ⟨⟨_,(only _).mpr rfl⟩,?_⟩
      intro op step
      rw [(only _).mp step]
      rfl
    · rintro _ ⟨_,step⟩
      cases (only _).mp step
    · intro q r op step
      cases last q r
      rw [(only _).mp step]
      exact hit

theorem noLoop (f : Nat → Option Deployment.Expansion) :
    ¬(chain (.next none 1)).Builds f 0 value := by
  rw [builds _ _ _ (forced _)]
  intro yes
  have self : (chain (.next none 1)).step 1 (.next none 1) := by simp [chain,demo]
  have impossible {α : Type} {r : α → α → Prop} {x} (a : Acc r x) (h : r x x) : False := by
    induction a with
    | intro y _ ih => exact ih y h h
  exact impossible yes.2.1 ⟨none,self⟩

end Production.Standard.Final.Binding.PackageOps.Segment.Tests
