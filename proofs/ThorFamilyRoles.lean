import ThorFrontResolve

/- Derive individual role and group links from preorder positions. An
   interval can occur on several rows. Only earlier *descendants* can
   preempt a direct child. No hypothesis of globally unique spans. -/
namespace ThorFamilyRoles
open ThorIndexFrontend
open ThorFrontRoles
open ThorFrontFrames
open ThorFrontResolve (links ids)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Segment (w : Wire) (i : Nat) (rs : Wire) :=
  ∀ j r, rs[j]? = some r → w[i+j]? = some r

theorem Segment.get {w i rs} (h : Segment w i rs) (j : Nat) {r} (e : rs[j]? = some r) :
    w[i+j]? = some r := h j r e

theorem Segment.split {w i rs ts} (h : Segment w i (rs ++ ts)) :
    Segment w i rs ∧ Segment w (i+rs.length) ts := by
  constructor
  · intro j r e
    apply h
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
  · intro j r e
    rw [Nat.add_assoc]
    apply h
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem earlier {w i j} (order : Ordered w) (under : Below w i j) : i < j := by
  induction under with
  | direct h => exact order _ _ h
  | trans h _ ih => exact Nat.lt_trans ih (order _ _ h)

theorem orderedIds (w o s) :
    (candidates w o s).Pairwise (· < ·) := by
  have h : w.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f:=Prod.snd) (R:=(· < ·)),List.zipIdx_map_snd,
      ← List.range_eq_range']
    exact List.pairwise_lt_range
  apply List.Pairwise.filterMap _ _ h
  rintro ⟨a,i⟩ ⟨b,j⟩ lt u hu v hv
  simp only at hu hv
  split at hu <;> try contradiction
  split at hv <;> try contradiction
  cases hu; cases hv; exact lt

theorem child {w o i r} (order : Ordered w) (row : w[i]? = some r)
    (par : r.parent = some o)
    (gap : ∀ j, o < j → j < i → ∀ x, w[j]? = some x → x.span ≠ r.span) :
    resolveSpan w o r.span = some i := by
  have p : Parent w i o := by simp [Parent,row,par]
  have m : i ∈ candidates w o r.span := by
    apply List.mem_filterMap.mpr
    refine ⟨(r,i), List.mem_of_getElem? (i:=i) ?_,?_⟩
    · simp [row]
    · simp [Nat.ne_of_gt (order _ _ p)]
  obtain ⟨l,t,e⟩ := List.mem_iff_append.mp m
  refine first order e ?_ (.direct p)
  intro j hj desc
  have pair := orderedIds w o r.span
  rw [e,List.pairwise_append] at pair
  have lt := pair.2.2 j hj i (by simp)
  obtain ⟨_,_,x,here,same⟩ := eligible (s:=r.span) (o:=o) (w:=w) (i:=j)
    (by rw [e]; exact List.mem_append_left _ hj)
  exact gap j (earlier order desc) lt x here same

theorem adjacent {w o r} (order : Ordered w) (row : w[o+1]? = some r)
    (par : r.parent = some o) :
    resolveSpan w o r.span = some (o+1) :=
  child order row par (by intro j a b; omega)

theorem second {w o r t} (order : Ordered w) (one : w[o+1]? = some t)
    (row : w[o+2]? = some r) (par : r.parent = some o) (diff : t.span ≠ r.span) :
    resolveSpan w o r.span = some (o+2) := by
  apply child order row par
  intro j a b x hx
  rw [show j = o+1 by omega,one] at hx
  cases hx
  exact diff

theorem link {p : ThorFrontResolve.Input} {w i r} (resolved : ThorFrontResolve.rows p = w)
    (row : w[i]? = some r) (plain : r.kind ≠ "Comprehension") :
    (links p)[i]? = some (let e := resolveEdges (resolveSpan w i) r.wire
      {e with roles := e.roles.foldr ThorFrontResolve.insertRole []}) := by
  simp only [links,resolved,ThorFrontResolve.enumerate_eq,normalize,List.getElem?_map,
    List.getElem?_zipIdx,row,Option.map_some,Nat.zero_add]
  simp [ThorFrontResolve.derive,tag,row,plain]

end ThorFamilyRoles
