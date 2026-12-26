import P3CacheErasure

namespace Practical.Memo
open PartC Production Production.Journal ThorShipReads ThorShipStore
set_option autoImplicit false

-- Logical inputs BEFORE the disk address is computed. Normalize only
-- the private helper destination, and retain ordered flags, source maps
-- and the contents of every contributing input.
structure Inputs where
  layer : Layer
  installation : List (String × ThorInput.Bytes)
  flags : List String
  target : String
  resources : Trace
  helper : List (String × ThorInput.Bytes)
  sources : List (String × ThorInput.Bytes)
  locations : List (Site × Site)

structure Reply where
  result : ThorInput.Bytes
  effects : List Effect
  mapped : List Notice

variable {α : Type}
-- The task may branch on a binding, absence or directory listing. Only
-- answers on the original trace need to be supplied again.
theorem fresh {i j : Inputs} {w v rs} {reply : α}
    (compute : Inputs → ThorShipReads.Task α)
    (layer : i.layer = j.layer) (tools : i.installation = j.installation)
    (options : i.flags = j.flags) (target : i.target = j.target)
    (resources : i.resources = j.resources) (generated : i.helper = j.helper)
    (source : i.sources = j.sources) (maps : i.locations = j.locations)
    (before : capture w (compute i) = some (reply,rs))
    (fixed : ∀ q x, (q,x) ∈ rs → v q = some x) :
    capture v (compute j) = some (reply,rs) ∧
    run w (compute i) = run v (compute j) := by
  have same : i = j := by cases i; cases j; simp_all only
  subst j
  have after := ThorShipReads.replay before (observed.mpr fixed)
  exact ⟨after,by rw [← ThorShipReads.agreement w,← ThorShipReads.agreement v,before,after]⟩

theorem accepted {p : Program α} {k w d s r dec}
    (start : sound p dec d) (found : Journal.read dec d s k w = some r) :
    ∃ raw tr, d.published s = some raw ∧ dec raw = some (k,r,tr) ∧
      capture w (p k) = some (r,tr) := by
  simp only [Journal.read,Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨⟨other,v,tr⟩,⟨bs,visible,packet⟩,test⟩ := found
  simp [guard] at test
  obtain ⟨⟨rfl,valid⟩,rfl⟩ := test
  obtain ⟨_,origin⟩ := start _ _ _ visible packet
  exact ⟨bs,tr,visible,packet,ThorShipReads.replay origin valid⟩

end Practical.Memo
