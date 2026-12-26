import ThorFamilyRoles

/- The header and body below will each build these paths from raw parents.
   A step through a passive node must not invent a lexical frame. -/
namespace ThorFamilyScope
open ThorIndexFrontend
open ThorFrontFrames
open ThorFrontResolve
open ThorFrontRoles (Ordered)
open ThorFrontLookup (search eligible)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Path (w : Wire) (i : Nat) (ps fs : List Nat) : Prop where
  lex : ∀ k, i < k → lexical w k i = fs
  parents : ∀ k, i < k → ancestors w k i = ps

theorem root {w : Wire} {r} (row : w[0]? = some r) (par : r.parent = none) :
    Path w 0 [] [0] := by
  constructor <;> rintro (_|k) hk
  · omega
  · simp [lexical]
  · omega
  · simp [ancestors,row,par]

theorem extend {w : Wire} {i r j ps fs} (order : Ordered w)
    (row : w[i]? = some r) (par : r.parent = some j) (prev : Path w j ps fs) :
    Path w i (j::ps) (if opensAt w i then i::fs else fs) := by
  have hp : (w[i]?.bind Row.parent) = some j := by simp [row,par]
  have lt := order _ _ hp
  constructor <;> rintro (_|k) hk
  · omega
  · rw [lexical,ite_eq_right (show i ≠ 0 by omega)]
    simp only [upId,hp,Option.getD_some,prev.lex k (by omega)]
  · omega
  · simp [ancestors,hp,prev.parents k (by omega)]

theorem passive {w : Wire} {i r j ps fs} (order : Ordered w)
    (row : w[i]? = some r) (par : r.parent = some j) (prev : Path w j ps fs)
    (closed : ∀ parent grand, ThorFrontSyntax.opens r.kind parent grand = false) :
    Path w i (j::ps) fs := by
  have h := extend order row par prev
  have no : opensAt w i = false := by
    unfold opensAt
    rw [show tag w i = r.kind by simp [tag,row],closed]
  simpa only [no,Bool.false_eq_true,ite_false] using h

theorem opened {w : Wire} {i r j ps fs} (order : Ordered w)
    (row : w[i]? = some r) (par : r.parent = some j) (prev : Path w j ps fs)
    (yes : opensAt w i = true) : Path w i (j::ps) (i::fs) := by
  simpa only [yes,ite_true] using extend order row par prev

theorem outer {w : Wire} {i r j} (order : Ordered w) (row : w[i]? = some r)
    (par : r.parent = some j) (opens : opensAt w j = true) :
    outerAt (build w w.length) i = j := by
  have hi := (List.getElem?_eq_some_iff.mp row).choose
  have hp : (w[i]?.bind Row.parent) = some j := by simp [row,par]
  have lt := order _ _ hp
  have hj := Nat.lt_trans lt hi
  rw [outerAt,exactEntry order (by omega) hi]
  change headAt (build w w.length) (upId w i) = _
  simp [upId,hp,headAt,built w hj,entry,opens]

theorem unique {ds : List Binding} {b} (one : (ds.map Binding.text).Nodup) (mem : b ∈ ds) :
    matching ds b.text = [b] := by
  obtain ⟨a,t,rfl⟩ := List.mem_iff_append.mp mem
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at one
  have before : a.filter (·.text == b.text) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k m
    have h := one.2.2 _ (List.mem_map_of_mem (f:=Binding.text) m)
    simp at h
    simpa using h.1
  have after : t.filter (·.text == b.text) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k m
    simp only [beq_iff_eq]
    intro same
    exact one.2.1.1 (List.mem_map.mpr ⟨k,m,same⟩)
  simp [matching,before,after]

def hit (w : Wire) (l : Links) (ms : List Nat) (i : Nat) (b : Binding) :
    ThorFrontLookup.Candidate :=
  let parents := ancestors w w.length i
  let site := interval w i
  let localVar := fun j => tag w j == "Declaration" && ms.contains j
  let own := parents.find? fun j => localVar j && !(ids l j).contains i
  let param := parents.find? fun j =>
    tag w j == "Field" && ["type","default"].any fun k =>
      (edge l j k).any fun child =>
        let part := interval w child
        part.1 ≤ site.1 && site.2 ≤ part.2
  let later := decide (site.1 ≥ (interval w b.decl).2)
  let facts : ThorFrontPolicy.Facts := fun
    | .binderHeader => binderHeader w l i b.decl parents
    | .initializer => own == some b.decl
    | .fileScope => b.frame == 0
    | .ordered => localVar b.decl
    | .after => later
    | .declarationName => localVar b.decl && !later && (ids l b.decl).contains i
    | .fieldInput => param.any fun j => (ids l j).contains b.nameId
  ⟨b.text,0,b.decl,b.nameId,facts,true⟩

theorem singleton (w l ms i f b) : candidates w l ms [b] i f =
    if f = b.frame then [hit w l ms i b] else [] := by
  by_cases h : f = b.frame
  · subst f
    simp only [candidates,List.filterMap_cons,beq_self_eq_true,guard,ite_true]
    rfl
  · simp [candidates,h,guard]

theorem searchOne {w l ms i} {b : Binding} {fs : List Nat} (mem : b.frame ∈ fs)
    (visible : eligible (hit w l ms i b)) :
    search b.text (fs.map (candidates w l ms [b] i)) = some (hit w l ms i b) := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.map_cons,search,singleton]
    by_cases h : f = b.frame
    · rw [ite_eq_left h]
      have text : (hit w l ms i b).spelling = b.text := rfl
      simp [text,visible]
    · rw [ite_eq_right h]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

end ThorFamilyScope
