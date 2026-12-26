import P3DecisionTrace
import P3PlaceProofs

namespace Production.Standard.Calls.Promotion
open PartC Flow Production.Standard.Calls.Decision
set_option autoImplicit false
set_option maxHeartbeats 2000000

def start (v : Binding) := (v.member.map Field.offset).getD 0

-- A chain of promotions never changes the storage identity, even
-- when the original spelling has subsequently been shadowed.
theorem path (fields : List Field) (v : Binding) :
    let r := fields.foldl member v
    r.atName = v.atName ∧ r.fixed = v.fixed ∧
    start r = start v + (fields.map Field.offset).sum := by
  induction fields generalizing v with
  | nil => simp
  | cons a xs ih =>
    have off : start (member v a) = start v + a.offset := by
      cases hva : v.member <;> simp [start,member,within,hva]
    obtain ⟨atSlot,fixed,offset⟩ := ih (member v a)
    exact ⟨atSlot,fixed,by simpa only [List.foldl_cons,List.map_cons,List.sum_cons,off,Nat.add_assoc] using offset⟩

theorem readCurrent (fs : Package) (f : Frame) (saved : List Frame) (outer : List Calls.Scope)
    (p : Site) (v : Binding) (a : Field) (raw : Value) (val : Datum)
    (more : List Step) (vs : List Datum)
    (load : f.cells.lookup v.atName = some (.record raw))
    (get : project raw (within v a) = some val) :
    Quiet fs (atCode f saved outer ((member v a).read p ++ more) vs)
      (atCode f saved outer more (val::vs)) := by
  refine .hop (p := none) (t := atCode f saved outer (.project (within v a)::more)
    (.record raw::vs)) ?_ (.hop (p := none) ?_ (.same _))
  · simp [Binding.read,member,next?,advance,atCode,load]
  · simp [next?,advance,atCode,get]

-- Combined with Parallel.overlap this patches the current receiver
-- and preserves every byte outside the promoted field.
theorem writeCurrent (c : Check) (whole : Site) (n : Node) (v : Binding) (a : Field)
    (key : n.text ≠ "_") (bare : n.text ≠ "[")
    (lookup : c.locals.lookup n.text = some (member v a)) :
    Parallel.resolve c whole [n] = some
      ⟨some a.ty,[],.patch n.site v.atName (within v a),writes c.here (member v a) n.site⟩ := by
  simp [Parallel.resolve,Zip.address,region,span,key,bare,lookup,member,guard]

end Production.Standard.Calls.Promotion

namespace Production.Standard.Attributes
set_option autoImplicit false

-- A token selected inside any earliest candidate survives filtering,
-- even if uses are reported in non-source order.
theorem retain (first : Occurrence) (rest survivors : List Occurrence)
    (earliest : Occurrence) (pos : Nat)
    (candidate : earliest ∈ first::rest)
    (start : earliest.atUse.2.1 ≤ pos)
    (least : ∀ o ∈ first::rest, pos ≤ o.atUse.2.2)
    (valid : contenders (first::rest) = some survivors) :
    earliest ∈ survivors := by
  have bound (os : List Occurrence) (n : Nat)
      (ls : ∀ o ∈ os, pos ≤ o.atUse.2.2) (init : pos ≤ n) :
      pos ≤ os.foldl (fun k o => min k o.atUse.2.2) n := by
    induction os generalizing n with
    | nil => exact init
    | cons x xs ih =>
      exact ih _ (fun y hy => ls y (List.mem_cons_of_mem _ hy))
        (Nat.le_min.mpr ⟨init,ls x (by simp)⟩)
  have enough := bound rest _ (fun x hx => least x (List.mem_cons_of_mem _ hx))
    (least first (by simp))
  simp [contenders,guard] at valid
  split at valid
  · simp at valid
    subst survivors
    exact List.mem_filter.mpr ⟨candidate,decide_eq_true (Nat.le_trans start enough)⟩
  · cases valid

end Production.Standard.Attributes
