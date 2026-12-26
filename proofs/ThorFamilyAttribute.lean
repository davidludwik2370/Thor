import ThorFamilyProject

/- export is also a legal user spelling. At the attribute site only the
   file frame is visible. A same-named local or parameter cannot leak
   out of the procedure. The marker is still an attribute either way. -/
namespace ThorFamilyAttribute
open ThorFamilyRegistry
open ThorFamilyBindings (symbol entries)
open ThorFamilyProject (slot lookup lift)
open ThorFamilyScope (hit)
open ThorFrontFrames (tag)
open ThorFrontResolve (links candidates)
open ThorFamilyWords (token)
open ThorFamilyMarks (info)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def expected (f : File) : Option (Nat × Nat) :=
  if label f.symbol = "export" then some (1,4) else none

theorem lower (p x xs t) (m : t ∈ (info p x xs).muts) : p < t := by
  induction xs generalizing p x with
  | nil => contradiction
  | cons a as ih =>
    rw [info] at m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have h := ih _ _ m
      unfold ThorFamilyLex.next at h
      omega

theorem immutable (f) : 1 ∉ (input true f).mutableRows := by
  intro m
  obtain ⟨⟨row,i⟩,atRow,eq⟩ := List.mem_filterMap.mp m
  simp only at eq
  split at eq <;> try contradiction
  rename_i check
  cases eq
  have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp check).2
  have pos := (List.mem_zipIdx atRow).2.2
  have loc : row.span.1 = 8+f.pkg.length+1 := by rw [pos]; rfl
  have bad := lower (ThorFamilyLex.pivot true f) f.param f.steps row.span.1 mem
  rw [loc] at bad
  unfold ThorFamilyLex.pivot ThorFamilyLex.symbolAt at bad
  omega

theorem onlyFile (w l ms i f) :
    candidates w l ms (entries true f) i 0 = [hit w l ms i (symbol true f)] := by
  have ignore (j xs) : candidates w l ms (ThorFamilyLocals.locals (o true+9) j xs) i 0 = [] := by
    induction xs generalizing j with
    | nil => rfl
    | cons a as ih =>
      rw [ThorFamilyLocals.locals]
      exact ih (j+5)
  have rest : candidates w l ms (entries true f) i 0 =
      hit w l ms i (symbol true f) ::
        candidates w l ms (ThorFamilyLocals.locals (o true+9) (o true+10) f.steps) i 0 := by
    simp only [entries,ThorFamilyBindings.globals,ite_true,List.append_nil]
    rfl
  rw [rest,ignore]

theorem lexical {f} (ok : admissible true f) : slot true f 3 = expected f := by
  have h := (segments true f).1
  have z := h.get 0 rfl
  have d := h.get 1 rfl
  have a := h.get 2 rfl
  have n := h.get 3 rfl
  simp only [Nat.zero_add] at z d a n
  have o := ordered ok
  have root := ThorFamilyScope.root z rfl
  have top := ThorFamilyScope.passive o d rfl root (by intros; rfl)
  have attr := ThorFamilyScope.passive o a rfl top (by intros; rfl)
  have path := ThorFamilyScope.passive o n rfl attr (by intros; rfl)
  have hi := (List.getElem?_eq_some_iff.mp n).choose
  have live : ThorFrontLookup.eligible (hit (wire true f) (links (input true f))
      (input true f).mutableRows 3 (symbol true f)) := by
    rw [ThorFrontLookup.eligible,Bool.and_eq_true,ThorFrontPolicy.correct]
    simp [ThorFrontPolicy.Visible,hit,path.parents _ hi,symbol,ThorFrontResolve.binderHeader,
      tag,a,d,z,immutable]
  change ThorFamilyLookup.answer (input true f) 3 = _
  rw [ThorFamilyLookup.observed n rfl (by exact Nat.lt_add_of_pos_right (by exact of_decide_eq_true rfl)),
    ThorFrontResolve.matchingSearch,show ThorFrontResolve.rows (input true f) = wire true f from rfl,ThorFrontFrames.compressed o hi hi hi,path.lex _ hi,
    ThorFamilyBindings.registered ok]
  change (ThorFrontLookup.search "export"
    [candidates (wire true f) (links (input true f)) (input true f).mutableRows (entries true f) 3 0]).map
    (fun c => (c.declaration,c.slot)) = _
  rw [onlyFile]
  have eq (w l ms) : (hit w l ms 3 (symbol true f)).spelling = label f.symbol := rfl
  by_cases isExport : label f.symbol = "export"
  · simp only [ThorFrontLookup.search,List.filter_cons,eq,isExport,beq_self_eq_true,ite_true,
      List.find?_cons,live,expected]
    rfl
  · simp [ThorFrontLookup.search,eq,isExport,expected]

theorem both {f} (ok : admissible true f) : lookup true f 3 = lift (expected f) := by
  have row := (segments true f).1.get 3 rfl
  simp only [Nat.zero_add] at row
  have h := lexical ok
  unfold expected at *
  split <;> rename_i hx
  · rw [ite_eq_left hx] at h
    exact ThorFamilyProject.found row rfl (Nat.lt_add_of_pos_right (by exact of_decide_eq_true rfl))
      (by exact of_decide_eq_true rfl) rfl h
  · rw [ite_eq_right hx] at h
    exact ThorFamilyProject.absent ok row rfl (Nat.lt_add_of_pos_right (by exact of_decide_eq_true rfl))
      (by exact of_decide_eq_true rfl) rfl h hx (by exact of_decide_eq_true rfl)

end ThorFamilyAttribute
