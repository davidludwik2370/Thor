import JointCall
import JointEdit

namespace Practical.Joint
open PartC Production Production.Standard.General
set_option autoImplicit false
variable {α : Type} {c : Call α} {e : EditRun} {bytes : α → Expr.Bytes}

-- The link is to the source value, before capture, specialization, edits
-- or emission. Do not assume that the actual local has the expected bytes.
def InputMatch (c : Call α) (e : EditRun) (bytes : α → Expr.Bytes) :=
  ∃ v ∈ c.packs.flatten, c.decode v = some c.loan ∧
    bytes v = Expr.copies (e.reply.result.map UInt8.ofNat) e.count

def LocalMatch (c : Call α) (e : EditRun) (bytes : α → Expr.Bytes) :=
  ∃ row ∈ c.locals, c.decode row.value = some c.loan ∧
    (ThorShipReads.run (afterEdit e).source (e.program e.key)).map
      (fun a => repeated e a.result) = some (bytes row.value)

structure Results (c : Call α) (e : EditRun) (bytes : α → Expr.Bytes) : Prop where
  loan : Rights c
  actuals : Captured c
  unwind : Cleaned c
  stage : Staged e
  instanceKey : Specialization c
  resolution : Ranked c
  cache : Cached e
  result : Transformed e
  edits : Stable e
  argument : LocalMatch c e bytes

theorem compose (r : Ready c) (p : Prepared e) (same : InputMatch c e bytes) :
    Results c e bytes := by
  obtain ⟨rights,args,special,rank,clean⟩ := through_call c r
  obtain ⟨stage,cache,value,edit⟩ := through_edit e p
  refine ⟨rights,args,clean,stage,special,rank,cache,value,edit,?_⟩
  obtain ⟨v,mem,access,expected⟩ := same
  rw [← args.1] at mem
  obtain ⟨row,localHit,rfl⟩ := List.mem_map.mp mem
  exact ⟨row,localHit,access,expected.symm ▸ value⟩

theorem projections (all : Results c e bytes) :
    Rights c ∧ Captured c ∧ Cleaned c ∧ Staged e ∧ Specialization c ∧ Ranked c ∧
    Cached e ∧ Transformed e ∧ Stable e ∧ LocalMatch c e bytes :=
  ⟨all.loan,all.actuals,all.unwind,all.stage,all.instanceKey,all.resolution,
    all.cache,all.result,all.edits,all.argument⟩

end Practical.Joint
