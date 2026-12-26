import ExitHandoff

namespace Practical.Exit.Apply
open PartC Production Production.Native Production.Corrections
open Production.Standard Production.Standard.Final
set_option autoImplicit false

variable {x : Input} {ws next : Batch} {p : Platform}

theorem idempotent (x : Input) (ws : Batch) :
    revised (revised x ws) ws = revised x ws := by
  suffices eq : applyDisk ws (applyDisk ws x.source) = applyDisk ws x.source by
    simp only [revised,eq]
  funext query
  cases query <;> try rfl
  simp only [applyDisk]
  split <;> rfl

-- No change of arguments, target settings or stdin edits another address.
theorem untouched {log : Record} {cmd prep disk} (allowed : permits x cmd)
    (retained : Boundary.Correspondence.Retained x prep cmd log disk)
    {entry} (seen : entry ∈ prep.entries)
    (old : (entry.dir,entry.name) ∉ log.sourceWrites.map address) (argv data) :
    ∃ bytes, x.source (.file entry.dir entry.name) = some (.data bytes) ∧
       External.bytesAt disk (Origins.key entry.dir entry.name) = some bytes ∧
       (revised {x with argv,stdin:=data} log.sourceWrites).source (.file entry.dir entry.name) =
         some (.data bytes) := by
  obtain ⟨bytes,eq,physical⟩ := (retained.2 allowed).2 _ seen
  exact ⟨bytes,(Editing.unchanged old).symm.trans eq,physical,eq⟩

theorem changed {log : Record} {cmd prep disk w} (allowed : permits x cmd)
    (retained : Boundary.Correspondence.Retained x prep cmd log disk)
    (batch : Bound p x log.sourceWrites) (hit : w ∈ log.sourceWrites) :
    x.source (.file w.dir w.file) = some (.data w.prior) ∧
    External.bytesAt disk (Origins.key w.dir w.file) = some w.updated ∧ w.prior ≠ w.updated := by
  obtain ⟨_,_,_,facts⟩ := batch
  exact ⟨(facts w hit).1,(retained.2 allowed).1 _ hit,(facts w hit).2.2.2.2.1⟩

-- Different parses or modes may enumerate the same requested final
-- contents in different orders or ask for only some of them. A new
-- actual write still has to name current, different bytes.
theorem settled {prior : Attempt} {settings input}
    (original : Bound prior.platform x ws)
    (again : Bound p (revised {x with argv:=settings,stdin:=input} ws) next)
    (targets : ∀ update ∈ next, ∃ old ∈ ws, address update = address old ∧
      update.updated = old.updated) :
    next = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro update mem
  obtain ⟨old,used,equal,bytes⟩ := targets update mem
  obtain ⟨_,_,_,get⟩ := again
  obtain ⟨current,_,_,_,diff,_⟩ := get update mem
  have value := (Editing.agree (a:=prior) original used).2
  obtain ⟨_,_,_,src⟩ := original
  simp only [Physical.effective,revised,(src old used).2.1] at value
  obtain ⟨dir,file⟩ := Prod.mk.inj equal
  simp only [revised,dir,file] at current
  exact diff ((ThorShipReads.Value.data.inj (Option.some.inj (current.symm.trans value))).trans bytes.symm)

end Practical.Exit.Apply

