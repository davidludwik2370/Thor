import ThorPlaceBounds

/- A store changes the current backing object in the saved generation.
   Source storage uses a contiguous replacement, target storage walks
   individual cells. No disjointness assumption on different stores. -/
namespace ThorPlaceMemory
open ThorPlaceBounds
open ThorCompositionPilot (World)
open ThorExpressions (Value Out)
open ThorTyped (Site Fault)
abbrev Cells := List Int

def cells (w : World) (r : Nat) := ThorSemantics.contents w.state.memory ⟨r,false⟩

def current (w : World) (a : Area) :=
  w.state.memory.heap.alive a.root && decide (a.endPos ≤ (cells w a.root).length)

def load (w : World) (a : Area) := ((cells w a.root).drop a.first).take a.count

def splice (xs : Cells) (i : Nat) (ys : Cells) :=
  xs.take i ++ (ys ++ xs.drop (i+ys.length))

def fill : Cells → Cells → Cells
  | xs,[] => xs
  | [],_ => []
  | _::xs,y::ys => y :: fill xs ys

def copy : Cells → Nat → Cells → Cells
  | xs,0,ys => fill xs ys
  | [],_+1,_ => []
  | x::xs,i+1,ys => x :: copy xs i ys

theorem filled (xs ys : Cells) (h : ys.length ≤ xs.length) :
    fill xs ys = ys ++ xs.drop ys.length := by
  induction ys generalizing xs with
  | nil => simp [fill]
  | cons y ys ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => simp [fill,ih xs (Nat.le_of_succ_le_succ h)]

theorem copied (xs i ys) (h : i + List.length ys ≤ List.length xs) :
    copy xs i ys = splice xs i ys := by
  induction i generalizing xs with
  | zero => simp [copy,splice,filled xs ys (by simpa using h)]
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons] at h
      simp [copy,ih xs (by omega),splice,Nat.succ_add]

theorem savedSize (xs i ys) (h : i + List.length ys ≤ List.length xs) :
    (splice xs i ys).length = xs.length := by
  simp only [splice,List.length_append,List.length_drop,List.length_take]
  omega

theorem atCell (xs i ys j) (h : i + List.length ys ≤ List.length xs) :
    (splice xs i ys)[j]? =
      if i ≤ j ∧ j < i+ys.length then ys[j-i]? else xs[j]? := by
  have size : (List.take i xs).length = i := by simp [Nat.min_eq_left (show i ≤ xs.length by omega)]
  unfold splice
  by_cases before : j < i
  · rw [List.getElem?_append_left (by omega),List.getElem?_take]
    simp [before,Nat.not_le_of_gt before]
  rw [List.getElem?_append_right (by omega),size]
  by_cases inside : j < i+ys.length
  · rw [List.getElem?_append_left (by omega)]
    simp [inside,Nat.le_of_not_lt before]
  rw [List.getElem?_append_right (by omega),List.getElem?_drop]
  simp [inside,show i+ys.length+(j-i-ys.length) = j by omega]

def writes (a : Area) (xs : Cells) :=
  xs.zipIdx.map fun (x,i) => ThorTyped.Event.write a.root (a.first+i) x

def put (native : Bool) (w : World) (a : Area) (ys : Cells) : World :=
  let prev := cells w a.root
  let fresh := if native then copy prev a.first ys else splice prev a.first ys
  let s := w.state
  let mem := {s.memory with cells := (a.root,fresh)::s.memory.cells}
  {w with state := ⟨mem,s.events ++ writes a ys⟩}

def permitted (w : World) (a : Area) (ys : Cells) :=
  a.writable && current w a && ys.length == a.count

theorem extent {w a ys} (ok : permitted w a ys = true) :
    a.first + ys.length ≤ (cells w a.root).length := by
  simp [permitted,current,Area.endPos] at ok
  exact ok.2.symm ▸ of_decide_eq_true ok.1.2.2

theorem putSame {w a ys} (ok : permitted w a ys = true) :
    put true w a ys = put false w a ys := by
  simp only [put,copied _ _ _ (extent ok),Bool.false_eq_true,ite_false,ite_true]

-- This identity is also the overlap rule. It specifies exactly which
-- prior contents survive even under a whole-record/field alias.
theorem visible {w a ys} (ok : permitted w a ys = true) (root j : Nat) :
    (cells (put true w a ys) root)[j]? =
      if root = a.root ∧ a.first ≤ j ∧ j < a.endPos then ys[j-a.first]?
      else (cells w root)[j]? := by
  rw [putSame ok]
  by_cases eq : root = a.root
  · subst root
    have len : ys.length = a.count := by simp [permitted] at ok; exact ok.2
    have reads : cells (put false w a ys) a.root = splice (cells w a.root) a.first ys := by
      simp [put,cells,ThorSemantics.contents]
    rw [reads,atCell _ _ _ _ (extent ok)]
    simp [len,Area.endPos]
  · simp [eq,put,cells,ThorSemantics.contents,List.lookup,beq_eq_false_iff_ne.mpr eq]

theorem stable {w a ys} (ok : permitted w a ys = true) (b : Area) :
    current (put true w a ys) b = current w b := by
  rw [putSame ok]
  by_cases eq : b.root = a.root
  · have reads : cells (put false w a ys) b.root = splice (cells w a.root) a.first ys := by
      simp [put,cells,ThorSemantics.contents,eq]
    unfold current
    rw [reads,savedSize _ _ _ (extent ok),eq]; rfl
  · simp [current,put,cells,ThorSemantics.contents,List.lookup,beq_eq_false_iff_ne.mpr eq]
    rfl

def fault (p : Site) (f : Fault) (w : World) : Out World :=
  .leave 1 {w with exit := some (.stopped p f)}

def write (b : Bool) (p : Site) (a : Area) (ys : Cells) (w : World) : Out World :=
  if !a.writable || ys.length != a.count then fault p .malformed w
  else if current w a then .ok (put b w a ys) []
  else fault p .undefinedAccess w

theorem writeSame (p a ys w) : write true p a ys w = write false p a ys w := by
  unfold write
  split
  · rfl
  · rename_i allowed
    split
    · rename_i live
      rw [putSame (by simp [permitted,live]; simp at allowed; exact allowed)]
    · rfl

theorem stale (p a ys w) (dead : w.state.memory.heap.alive a.root = false)
    (writable : a.writable = true) (len : List.length ys = a.count) :
    write true p a ys w = fault p .undefinedAccess w := by
  simp [write,current,writable,dead,len]

end ThorPlaceMemory
