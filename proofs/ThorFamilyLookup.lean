import ThorFamilyScope

namespace ThorFamilyLookup
open ThorIndexFrontend
open ThorFrontFrames
open ThorFrontResolve
open ThorFamilyScope
open ThorFrontLookup (eligible search)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def fieldSite (w : Wire) (l : Links) (i j : Nat) :=
  tag w j == "Field" && ["type","default"].any fun k =>
    (edge l j k).any fun child =>
      let part := interval w child
      let site := interval w i
      part.1 ≤ site.1 && site.2 ≤ part.2

theorem visible {w l i ps} {b : Binding} (ms : List Nat)
    (parents : ancestors w w.length i = ps)
    (ordinary : tag w b.decl = "Declaration" ∨ tag w b.decl = "Field")
    (clean : ∀ j ∈ ps, tag w j ≠ "Field" ∨ fieldSite w l i j = false)
    (other : b.decl ∉ ps ∨ i ∈ ids l b.decl)
    (available : b.frame = 0 ∨ tag w b.decl = "Field" ∨
      (interval w b.decl).2 ≤ (interval w i).1 ∨ i ∈ ids l b.decl) :
    eligible (hit w l ms i b) = true := by
  let own := fun j => (tag w j == "Declaration" && ms.contains j) && !(ids l j).contains i
  have noSelf : ps.find? own ≠ some b.decl := by
    intro eq
    rcases other with h | h
    · exact h (List.mem_of_find?_eq_some eq)
    · have ok := (List.find?_eq_some_iff_append.mp eq).1
      simp [own,h] at ok
  have noParam : ps.find? (fieldSite w l i) = none := by
    apply List.find?_eq_none.mpr
    intro j m
    rcases clean j m with h | h
    · simp [fieldSite,h]
    · simp [h]
  have first : binderHeader w l i b.decl ps = false := by
    rcases ordinary with h | h <;> simp [binderHeader,h]
  rw [eligible,Bool.and_eq_true,ThorFrontPolicy.correct]
  refine ⟨⟨?_,?_,?_,?_⟩,rfl⟩
  · change binderHeader w l i b.decl _ = false
    rw [parents,first]
  · change ((ancestors w w.length i).find? own == some b.decl) = false
    rw [parents]; exact beq_eq_false_iff_ne.mpr noSelf
  · change (b.frame == 0) = true ∨ (tag w b.decl == "Declaration" && ms.contains b.decl) = false ∨
      decide ((interval w i).1 ≥ (interval w b.decl).2) = true ∨
      ((tag w b.decl == "Declaration" && ms.contains b.decl) &&
        !(decide ((interval w i).1 ≥ (interval w b.decl).2)) && (ids l b.decl).contains i) = true
    rcases available with h|h|h|h
    · simp [h]
    · simp [h]
    · simp [h]
    · cases e : (tag w b.decl == "Declaration" && ms.contains b.decl) <;> simp [h] <;> omega
  · change ((ancestors w w.length i).find? (fieldSite w l i)).any _ = false
    rw [parents,noParam]; rfl

def table (p : Input) := bindings (rows p) (build (rows p) (rows p).length) (links p) p.promoted
def answer (p : Input) (i : Nat) := (observe p)[i]?.bind (·.2.2.1)

theorem observed {p i r} (atRow : (rows p)[i]? = some r) (id : r.kind = "Ident")
    (width : r.span.1 < r.span.2) :
    answer p i = (search r.name
      ((walk (build (rows p) (rows p).length) (rows p).length
        (headAt (build (rows p) (rows p).length) i)).map
      (candidates (rows p) (links p) p.mutableRows (matching (table p) r.name) i))).map
        fun c => (c.declaration,c.slot) := by
  simp only [answer,observe,observations,List.getElem?_map,List.getElem?_zipIdx,atRow,
    Nat.zero_add,Option.map_some,id,beq_self_eq_true,decide_eq_true width,Bool.and_self,
    ite_true,Option.bind_some,table]

theorem selected {p i r ps fs} {b : Binding} (order : ThorFrontRoles.Ordered (rows p))
    (atRow : (rows p)[i]? = some r) (id : r.kind = "Ident") (width : r.span.1 < r.span.2)
    (path : Path (rows p) i ps fs) (one : ((table p).map Binding.text).Nodup)
    (mem : b ∈ table p) (text : r.name = b.text) (frame : b.frame ∈ fs)
    (ok : eligible (hit (rows p) (links p) p.mutableRows i b)) :
    answer p i = some (b.decl,b.nameId) := by
  have hi := (List.getElem?_eq_some_iff.mp atRow).choose
  rw [observed atRow id width,compressed order hi hi hi,path.lex _ hi,text,unique one mem,
    searchOne frame ok]
  rfl

theorem absent {p i r} (atRow : (rows p)[i]? = some r) (id : r.kind = "Ident")
    (width : r.span.1 < r.span.2) (missing : r.name ∉ (table p).map Binding.text) :
    answer p i = none := by
  have no : matching (table p) r.name = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m
    simp only [beq_iff_eq]
    exact fun e => missing (List.mem_map.mpr ⟨x,m,e⟩)
  have empty (fs : List Nat) :
      search r.name (fs.map (candidates (rows p) (links p) p.mutableRows [] i)) = none := by
    induction fs with
    | nil => rfl
    | cons f fs ih => exact ih
  rw [observed atRow id width,no,empty]
  rfl

end ThorFamilyLookup
