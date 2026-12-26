import MemoKey

namespace Practical.Memo
open PartC Production Production.Journal ThorShipReads ThorShipStore
set_option autoImplicit false

theorem exact_reply {p : Program Reply} {w d dec s k x}
    (disk : sound p dec d) (hit : Journal.read dec d s k w = some x) :
    (run w (p k)).map Reply.result = some x.result ∧
    (run w (p k)).map Reply.effects = some x.effects ∧
    (run w (p k)).map Reply.mapped = some x.mapped := by
  rw [equivalent disk hit]
  exact ⟨rfl,rfl,rfl⟩

variable {α : Type} {dec : Decode α} {d : Disk} {s : String}

theorem bypass {raw k w} (p : Program α)
    (visible : d.published s = some raw)
    (reject : ∀ packet, dec raw = some packet → packet.1 ≠ k ∨
      ∃ q v, (q,v) ∈ packet.2.2 ∧ w q ≠ some v) :
    Journal.read dec d s k w = none ∧ choose p dec d s k w = run w (p k) := by
  have off : Journal.read dec d s k w = none := by
    cases got : dec raw with
    | none => simp [Journal.read,visible,got]
    | some packet =>
      rcases reject _ got with diff|⟨q,v,seen,gap⟩
      · simp [Journal.read,visible,got,diff,guard]
      · simp [Journal.read,visible,got,invalid seen gap,guard]
  exact ⟨off,by simp [Journal.choose,off]⟩

theorem published {p : Program α} {edits}
    (start : sound p dec d) (writes : admissibleWrites p dec d edits) (k w) :
    let disk := edits.foldl change d
    (choose p dec disk s k w = run w (p k)) ∧
    (Journal.read dec disk s k w = none ∨
      ∃ x raw rs, disk.published s = some raw ∧ dec raw = some (k,x,rs) ∧
        capture w (p k) = some (x,rs) ∧ Journal.read dec disk s k w = some x) := by
  have ok := history start writes
  refine ⟨chooseEq _ _ _ _ _ _ ok,?_⟩
  cases got : Journal.read dec (edits.foldl change d) s k w with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨raw,tr,h,eq,good⟩ := accepted ok got
    exact .inr ⟨x,raw,tr,h,eq,good,rfl⟩

-- No prefix, even a decodable prefix, is visible through this writer.
def chunks (d : Disk) (n : Nat) (xs : List ThorInput.Bytes) :=
  (xs.map (Edit.chunk n)).foldl change d

theorem accumulated {n raw} (ready : d.pending n = some (s,raw)) (xs) :
    (chunks d n xs).published = d.published ∧
    (chunks d n xs).pending n = some (s,raw ++ xs.flatten) := by
  induction xs generalizing d raw with
  | nil => exact ⟨rfl,by simpa [chunks] using ready⟩
  | cons x xs ih =>
    have next : (change d (.chunk n x)).pending n = some (s,raw ++ x) := by
      simp [change,stage,ready]
    simpa only [chunks,List.map_cons,List.foldl_cons,List.flatten_cons,List.append_assoc,
      (invisible d n s x).2.1]
      using ih next

theorem atomic (d : Disk) (s n xs) :
    let t := chunks (change d (.beginWrite s n)) n xs
    t.published = d.published ∧
    (change (change t .restart) (.commit s n)).published = d.published ∧
    (change t (.commit s n)).published s = some xs.flatten ∧
    ∀ j, j ≠ s → (change t (.commit s n)).published j = d.published j := by
  intro t
  have started : (change d (.beginWrite s n)).pending n = some (s,[]) := by simp [change,stage]
  obtain ⟨seen,all⟩ := accumulated started xs
  have old : t.published = d.published := seen
  have whole := publish t s n xs.flatten all
  exact ⟨old,by rw [(interrupted t s n).1]; exact old,whole.1,fun j ne =>
    (whole.2.2.1 j ne).trans (congrFun old j)⟩

end Practical.Memo
