import P3GeneralRowCoverage
import P3GeneralListPaths

/- Read only the live prefix of the allocation. The cursor supplies the
   backing region. Rows and tickets are reconstructed from past source
   transfers, independently of the bytes they must match. -/
namespace Production.Standard.General.History.Origins.Storage
open PartC Resolved.Core Transfer Lists
set_option autoImplicit false

def packed (v : Value) (xs : List Window) : Bool :=
  (List.range xs.length).all fun i =>
    (xs[i]?.bind physical) == some (cell v i)

def load (h : Heap) (block : Window) (xs : List Window) : Option Value := do
  let v ← h.shared.objects.lookup block.base
  guard (Flow.endable h block)
  guard (xs.length*16 ≤ v.bits.length ∧ v.bits.length % 16 = 0 ∧ v.bits.length < 2^63)
  guard ((block::xs).Pairwise fun a b => ¬sameAllocation a.base b.base)
  guard (xs.all (Flow.endable h))
  guard (packed v xs)
  return v

theorem loaded {h block xs v} (read : load h block xs = some v) :
    Loaded h (some block) v xs := by
  unfold load at read
  obtain ⟨raw,found,t⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,full,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,size,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,apart,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,owners,t⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,entries,t⟩ := Option.bind_eq_some_iff.mp t
  cases t
  simp [guard,failure,Flow.endableIff] at full size apart owners
  have encoded : packed v xs := by simpa [guard,failure] using entries
  refine ⟨⟨full.1,found⟩,size,by simpa [Separate] using apart.2,?_,?_⟩
  · intro w mem
    refine ⟨owners w mem,?_⟩
    intro b eq same
    cases eq
    exact apart.1 w mem same.1.symm same.2.symm
  · intro i w row
    have index := (List.getElem?_eq_some_iff.mp row).choose
    have matchAt := List.all_eq_true.mp encoded i (List.mem_range.mpr index)
    simpa [row] using matchAt

theorem recoverable {h block xs v} (read : load h block xs = some v) :
    ∀ i w, xs[i]? = some w →
      ∃ t, w.owner = some t ∧
        let s := slotAt h block i
        recover s h (Transfer.capture s.part.base w t) = some w :=
  fun _ _ row => regain (loaded read) row

-- No row can be substituted just because its header still has the
-- right length. Exact pointer bytes and the allocation generation
-- must still agree with the original transfer.
theorem noSubstitution {h block xs v i w} (read : load h block xs = some v)
    (row : xs[i]? = some w) :
    (cell v i).references = [(0,w.base)] ∧ Authority.CanEnd h w := by
  have good := loaded read
  have held := (good.owned w (List.mem_of_getElem? row)).1
  have encoded := good.packed i w row
  unfold physical image at encoded
  obtain ⟨raw,_,encoded⟩ := Option.bind_eq_some_iff.mp encoded
  have eq := Option.some.inj encoded
  rw [← eq]
  exact ⟨rfl,held⟩

end Production.Standard.General.History.Origins.Storage
