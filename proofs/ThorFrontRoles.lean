import ThorIndexFrontend

/- Role links are selected by byte interval and ancestry, not by spelling,
   contiguous child ids, or the first matching row anywhere in a file. -/
namespace ThorFrontRoles
open ThorIndexFrontend ThorIndexRoute

def Parent (w : Wire) (i p : Nat) := (w[i]?.bind Row.parent) = some p
def Ordered (w : Wire) := ∀ i p, Parent w i p → p < i

inductive Below (w : Wire) (owner : Nat) : Nat → Prop where
  | direct {i} : Parent w i owner → Below w owner i
  | trans {i p} : Parent w i p → Below w owner p → Below w owner i

variable {w : Wire} {o i k : Nat}

theorem sound (h : descends w o k i = true) : Below w o i := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [descends] at h
    split at h
    · contradiction
    · rename_i p hp
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      rcases h with rfl|h
      · exact .direct hp
      exact .trans hp (ih h)

theorem complete (ordered : Ordered w) (h : Below w o i) (bound : i < k) :
    descends w o k i = true := by
  induction h generalizing k with
  | direct hp =>
    cases k with
    | zero => omega
    | succ k =>
      unfold Parent at hp
      simp [descends,hp]
  | @trans i p hp _ ih =>
    have smaller := ordered _ _ hp
    cases k with
    | zero => omega
    | succ k =>
      unfold Parent at hp
      simp [descends,hp,ih (k := k) (by omega)]

def candidates (w : Wire) (o : Nat) (s : Span) :=
  w.zipIdx.filterMap fun (n,j) => if n.span == s && j != o then some j else none

theorem eligible {s} (h : i ∈ candidates w o s) :
    i < w.length ∧ i ≠ o ∧ ∃ n, w[i]? = some n ∧ n.span = s := by
  obtain ⟨⟨row,j⟩,mem,eq⟩ := List.mem_filterMap.mp h
  have pos := List.mem_zipIdx mem
  simp only [Nat.zero_add,Nat.sub_zero] at pos
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at eq
  split at eq
  · rename_i guard
    cases eq
    exact ⟨pos.2.1,guard.2,row,List.getElem?_eq_some_iff.mpr ⟨pos.2.1,pos.2.2.symm⟩,guard.1⟩
  · contradiction

theorem descendant {s} (ordered : Ordered w) (h : i ∈ candidates w o s) :
    descends w o w.length i = true ↔ Below w o i :=
  ⟨sound,fun b => complete ordered b (eligible h).1⟩

theorem first {s before after} (ordered : Ordered w)
    (ids : candidates w o s = before ++ i :: after)
    (earlier : ∀ j ∈ before, ¬Below w o j) (child : Below w o i) :
    resolveSpan w o s = some i := by
  change prefer _ (candidates w o s) = _
  rw [ids]
  apply priority
  · apply List.find?_eq_none.mpr
    exact fun j hj found => earlier j hj (sound found)
  · exact (descendant ordered (s := s) (by simp [ids])).mpr child

theorem fallback {s} (ordered : Ordered w)
    (missing : ∀ j ∈ candidates w o s, ¬Below w o j) :
    resolveSpan w o s = (candidates w o s).head? := by
  have none : (candidates w o s).find? (descends w o w.length) = Option.none :=
    List.find?_eq_none.mpr fun j hj found => missing j hj ((descendant ordered hj).mp found)
  change prefer _ (candidates w o s) = _
  rw [prefer,none]
  rfl

end ThorFrontRoles
