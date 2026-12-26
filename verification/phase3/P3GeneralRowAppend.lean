import P3GeneralRowStore

/- The list descriptor carries its length independently of spare bytes.
   The next store only needs a vacant *logical* position, not a nil
   header. Unused capacity may contain the old contents of a popped row. -/
namespace Production.Standard.General.Resolved.Core.Transfer.Lists
open PartC Control
set_option autoImplicit false

variable {h : Heap} {outer w : Window} {v raw : Value} {xs : List Window} {t : Nat}

theorem encodable {storage} (arg : Incoming h storage xs w) :
    ∃ r, physical w = some r := by
  obtain ⟨n,holds,_⟩ := arg.full.1.2.2.1
  let q := capture w.base w n
  have owner : q.owner = w := by
    have write := arg.full.1.2.1
    change Window.mk w.base w.size true (some n) = w
    rw [← write,← holds]
  have ok : Authority.CanEnd h q.owner := owner.symm ▸ arg.full
  obtain ⟨r,made,_⟩ := Option.bind_eq_some_iff.mp (restore ok arg.aligned arg.fits)
  exact ⟨r,made⟩

theorem insert (old : Loaded h (some outer) v xs)
    (arg : Incoming h (some outer) xs w) (ticket : w.owner = some t)
    (img : physical w = some raw) (fits : xs.length * 16 + 16 ≤ v.bits.length) :
    let block := Production.overwrite 8 v (xs.length*16) raw
    let after := written h outer w t block
    writeWindow 8 (Flow.reissue h w.base t) outer (xs.length*16) raw = some after ∧
      Loaded after (some outer) block (xs ++ [Flow.successor w t]) ∧
      after.shared.objects.lookup w.base = h.shared.objects.lookup w.base ∧
      ¬Authority.CanEnd after w := by
  obtain ⟨tag,width,refs⟩ := layout (q := capture w.base w 0) img
  have room : xs.length * 16 + raw.bits.length ≤ v.bits.length := by rwa [width]
  have size := overwriteSize 8 v raw _ room
  have away := arg.outside outer rfl
  let block := Production.overwrite 8 v (xs.length*16) raw
  have full := transferred arg.full away t block
  refine ⟨stored old.backing room w t,?_,full.2,?_⟩
  · refine ⟨backingWrite old.backing away size t,?_,?_,?_,?_⟩
    · unfold Shape
      rw [size,List.length_append]
      exact ⟨by simp; omega,old.shape.2⟩
    · exact List.pairwise_append.mpr ⟨old.unique,by simp,by
        intro u mem y pos
        obtain rfl := List.mem_singleton.mp pos
        exact arg.separate u mem⟩
    · intro u mem
      rcases List.mem_append.mp mem with left|right
      · obtain ⟨owns,out⟩ := old.owned u left
        exact ⟨(prior owns (out outer rfl) (arg.separate u left) t block).1,out⟩
      · obtain rfl := List.mem_singleton.mp right
        exact ⟨full.1,arg.outside⟩
    · intro i u hit
      by_cases earlier : i < xs.length
      · rw [List.getElem?_append_left earlier] at hit
        unfold cell
        rw [Space.before 8 raw room _ _ _ (by omega)]
        exact old.packed _ _ hit
      · have len := (List.getElem?_eq_some_iff.mp hit).choose
        simp only [List.length_append,List.length_singleton] at len
        have ix : i = xs.length := by omega
        subst i
        rw [List.getElem?_append_right (by omega)] at hit
        simp at hit
        subst u
        have landed := Records.exactWrite (by decide : 0 < 8) room refs
        rw [width,tag] at landed
        unfold cell
        rw [landed]
        exact img
  · intro still
    obtain ⟨j,same,held⟩ := still.1.2.2.1
    cases Option.some.inj (ticket.symm.trans same)
    simp [written,Flow.reissue] at held

end Production.Standard.General.Resolved.Core.Transfer.Lists
