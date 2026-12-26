import CargoBinding

namespace Production.Standard.Final.Binding.CargoPilot
open Boundary Boundary.Contracts Provision
open Independent.Cargo
set_option autoImplicit false

-- A consistency witness for this fragment only. None outside the fragment
-- does not classify the unsupported program as invalid in the rule.
def model : Rust.Primitives where
  Body := Unit
  Registers := Snapshot
  typecheck _ src := do
    let v ← match src with
      | .script w => classify w.script
      | .binary c => judgment c
    guard (v = .returnsUnit)
  script _ w := ⟨w.files,[]⟩
  enter _ _ disk _ _ := ⟨disk,[]⟩
  snapshot := id
  instruction _ _ i := i = .exit 0
  obligatory _ _ _ := True
  cargo _ w s := if s = ⟨w.files,[]⟩ then simple w else none

private theorem op (obj : Rust.Typed model) (q : Snapshot) (i : RustOps.Step Snapshot) :
    (Rust.machine model obj).step q i ↔ RustOps.Step.exit 0 = i := by
  change (∃ a : Rust.Instruction Snapshot, a = .exit 0 ∧ Rust.decode a = i) ↔ _
  simp [Rust.decode]

private theorem defined (obj : Rust.Typed model) (q : Snapshot) :
    (Rust.machine model obj).Defined q := by
  intro r _
  exact ⟨⟨_,(op obj r _).mpr rfl⟩,fun i h => by rw [← (op obj r i).mp h]; rfl⟩

private theorem builds (k : Kit) (w : Deployment.Workspace) (u : Deployment.Expansion) :
    let obj : Rust.Typed model := ⟨k,.script w,()⟩
    (Rust.machine model obj).Builds (Rust.product model obj) ⟨w.files,[]⟩ u ↔
      simple w = some u := by
  intro obj
  constructor
  · intro h
    have r := h.2.2 _ .initial _ ((op obj _ _).mpr rfl)
    change (if (⟨w.files,[]⟩ : Snapshot) = ⟨w.files,[]⟩ then simple w else none) = some u at r
    simpa using r
  · intro h
    refine ⟨defined obj _, Acc.intro _ ?_, ?_⟩
    · rintro q ⟨e,next⟩
      cases (op obj _ _).mp next
    · intro q seen i s
      rw [← (op obj _ _).mp s]
      cases seen with
      | initial =>
        change (if (⟨w.files,[]⟩ : Snapshot) = ⟨w.files,[]⟩ then simple w else none) = some u
        simpa using h
      | advance _ next => cases (op obj _ _).mp next

private theorem prepare (k : Kit) (w : Deployment.Workspace) (u : Deployment.Expansion)
    (h : simple w = some u) :
    RustOps.prepare (Rust.language model) k w = some u := by
  classical
  have good : classify w.script = some .returnsUnit := by
    apply Classical.byContradiction
    intro bad
    simp [simple,bad,guard,show (failure : Option Unit) = none from rfl] at h
  have typed : (Rust.language model).elaborate k (.script w) =
      some (⟨k,.script w,()⟩ : Rust.Typed model) := by
    simp [Rust.language,Rust.elaborate,model,good,guard]
  let obj : Rust.Typed model := ⟨k,.script w,()⟩
  let result := (Rust.machine model obj).Builds (Rust.product model obj) ⟨w.files,[]⟩
  have existsUnique : ∃ t, result t ∧ ∀ v, result v → v = t :=
    ⟨u,(builds k w u).mpr h,fun v hv => Option.some.inj (((builds k w v).mp hv).symm.trans h)⟩
  unfold RustOps.prepare
  rw [typed]
  change (if g : ∃ t, result t ∧ ∀ v, result v → v = t then some (Classical.choose g) else none) = some u
  rw [dite_eq_left existsUnique]
  exact ((builds k w _).mp (Classical.choose_spec existsUnique).1).symm.trans h

-- Preparation in the witness depends on actual script typing and the
-- unique expansion, with no workspace size limit.
theorem prepareModel (k : Kit) (w : Deployment.Workspace) :
    RustOps.prepare (Rust.language model) k w = simple w := by
  classical
  cases h : simple w with
  | some u => exact prepare k w u h
  | none =>
    cases answer : model.typecheck k (.script w) with
    | none =>
      have e : (Rust.language model).elaborate k (.script w) = none := by
        change Rust.elaborate model k (.script w) = _
        unfold Rust.elaborate
        rw [answer]
        rfl
      unfold RustOps.prepare
      rw [e]
      rfl
    | some b =>
      have e : (Rust.language model).elaborate k (.script w) =
          some (⟨k,.script w,()⟩ : Rust.Typed model) := by
        change Rust.elaborate model k (.script w) = _
        change Unit at b
        cases b
        unfold Rust.elaborate
        rw [answer]
        rfl
      let obj : Rust.Typed model := ⟨k,.script w,()⟩
      let result := (Rust.machine model obj).Builds (Rust.product model obj) ⟨w.files,[]⟩
      unfold RustOps.prepare
      rw [e]
      change (if g : ∃ t, result t ∧ ∀ v, result v → v = t then some (Classical.choose g) else none) = none
      split
      · rename_i yes
        obtain ⟨u,hit,_⟩ := yes
        have bad := (builds k w u).mp hit
        rw [h] at bad
        contradiction
      · rfl

private theorem out (obj : Rust.Typed model) (s : Snapshot) (t : Trace) :
    ((Rust.machine model obj).outcomes s).may t ↔ t = exitTrace s :=
  onlyExit (Rust.machine model obj) s 0 (op obj s) t

theorem consistent : Rule model := by
  classical
  refine ⟨prepare,?_,?_⟩
  · intro k c h
    have typed : (Rust.language model).elaborate k (.binary c) =
        some (⟨k,.binary c,()⟩ : Rust.Typed model) := by
      simp [Rust.language,Rust.elaborate,model,h,guard]
    refine ⟨by unfold RustOps.accepted; rw [typed]; rfl,?_⟩
    intro disk a x
    let s : Snapshot := ⟨disk,[]⟩
    let obj : Rust.Typed model := ⟨k,.binary c,()⟩
    let m := Rust.machine model obj
    refine ⟨m.outcomes s,disk,?_,out obj s⟩
    unfold RustOps.execution
    rw [typed]
    change (if m.Defined s ∧ (∃ t, (m.outcomes s).may t) then some (m.outcomes s) else none) = _
    exact ite_eq_left ⟨defined obj s,_,(out obj s _).mpr rfl⟩
  · intro k c h
    simp [RustOps.accepted,Rust.language,Rust.elaborate,model,h,guard,show (failure : Option Unit) = none from rfl]

end Production.Standard.Final.Binding.CargoPilot
