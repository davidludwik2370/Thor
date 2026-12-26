import ThorSyntaxInput

/- Rust groups direct children into one shared allocation. Interpret
   offsets, cursors and cells as functions on their valid indices. Prove
   separation of all writers, then recover each child by its rank, even
   if siblings have the same span or their table rows are interleaved. -/
namespace ThorSyntaxPacking
open ThorIndexFrontend
abbrev Entries := List (Row × Nat)
abbrev Table := Nat → Nat

def owners (xs : Entries) (p : Nat) :=
  xs.filterMap fun (r,i) => if r.parent == some p then some i else none

theorem skip {r : Row} {p} (i : Nat) (xs : Entries) (other : r.parent ≠ some p) :
    owners ((r,i)::xs) p = owners xs p := by
  simp [owners,other]

theorem found {r : Row} {p} (i : Nat) (xs : Entries) (h : r.parent = some p) :
    owners ((r,i)::xs) p = i::owners xs p := by
  simp [owners,h]

def offset (xs : Entries) : Table
  | 0 => 0
  | p+1 => offset xs p + (owners xs p).length

def Room (xs : Entries) (cursor : Table) :=
  ∀ p q, p < q → cursor p + (owners xs p).length ≤ cursor q

theorem disjoint (xs : Entries) : Room xs (offset xs) := by
  intro p q h
  induction q with
  | zero => omega
  | succ q ih =>
    rw [offset]
    by_cases same : p = q
    · subst p; exact Nat.le_refl _
    · have := ih (by omega); omega

def set (a : Table) (i n : Nat) : Table := fun j => if j = i then n else a j
def bump (a : Table) (p : Nat) := set a p (a p+1)

def fill : Entries → Table → Table → Table
  | [],_,slots => slots
  | (r,i)::xs,c,slots => match r.parent with
    | none => fill xs c slots
    | some p => fill xs (bump c p) (set slots (c p) i)

theorem endAt {r : Row} {p} (h : r.parent = some p) (i : Nat) (xs : Entries) (c : Table)
    (q : Nat) :
    bump c p q + (owners xs q).length = c q + (owners ((r,i)::xs) q).length := by
  by_cases same : q = p
  · subst q; rw [found _ _ h]; simp [bump,set]; omega
  · rw [skip _ _ (by simp [h,Ne.symm same])]
    simp [bump,set,same]

theorem advance {r : Row} {p i xs c} (h : r.parent = some p)
    (space : Room ((r,i)::xs) c) : Room xs (bump c p) := by
  intro a b lt
  rw [endAt h i]
  apply Nat.le_trans (space a b lt)
  simp [bump,set]
  split <;> simp_all

theorem outside (xs : Entries) (c slots : Table) (j : Nat)
    (free : ∀ p, j < c p ∨ c p + (owners xs p).length ≤ j) :
    fill xs c slots j = slots j := by
  induction xs generalizing c slots with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨r,i⟩ := row
    rw [fill]
    cases h : r.parent with
    | none =>
      apply ih; intro p
      have := free p
      rwa [skip i xs (by simp [h])] at this
    | some p =>
      have ne := free p
      rw [found _ _ h,List.length_cons] at ne
      dsimp only
      rw [ih]
      · simp [set, show j ≠ c p by omega]
      intro q
      rw [endAt h i]
      have := free q
      have le : c q ≤ bump c p q := by unfold bump set; split <;> simp_all
      omega


theorem stored (xs : Entries) (c slots : Table) (space : Room xs c) (p rank id : Nat)
    (atRank : (owners xs p)[rank]? = some id) : fill xs c slots (c p+rank) = id := by
  induction xs generalizing c slots rank with
  | nil => simp [owners] at atRank
  | cons row xs ih =>
    obtain ⟨r,i⟩ := row
    rw [fill]
    cases h : r.parent with
    | none =>
      rw [skip i xs (by simp [h])] at atRank
      apply ih _ _ _ _ atRank
      intro a b lt
      have := space a b lt
      rwa [skip i xs (by simp [h])] at this
    | some b =>
      dsimp only
      have next := advance h space
      by_cases same : p = b
      · subst b
        rw [found _ _ h] at atRank
        cases rank with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at atRank
          rw [Nat.add_zero,outside]
          · simp [set,atRank]
          intro q
          by_cases prior : q < p
          · right
            rw [endAt h i]
            exact space q p prior
          left
          by_cases eq : q = p
          · subst q; simp [bump,set]
          have bound := space p q (by omega)
          rw [found _ _ h,List.length_cons] at bound
          simp only [bump,set,ite_eq_right eq]
          omega
        | succ k =>
          rw [List.getElem?_cons_succ] at atRank
          have eq := ih _ (set slots (c p) i) next k atRank
          rw [show bump c p p = c p+1 by simp [bump,set],Nat.add_right_comm] at eq
          exact eq
      · rw [skip i xs (by simp [h,Ne.symm same])] at atRank
        have eq := ih _ (set slots (c b) i) next rank atRank
        rw [show bump c b p = c p by simp [bump,set,same]] at eq
        exact eq

def packed (w : Wire) (p : Nat) : List Nat :=
  let start := offset w.zipIdx
  let cells := fill w.zipIdx start (fun _ => 0)
  List.ofFn (fun k : Fin (start (p+1) - start p) => cells (start p+k.val))

theorem preserved (w : Wire) (p : Nat) : packed w p = children w p := by
  change packed w p = owners w.zipIdx p
  apply List.ext_getElem
  · simp [packed,offset]
  intro i _ h
  simp only [packed,List.getElem_ofFn]
  exact stored _ _ _ (disjoint _) _ _ _ (List.getElem?_eq_getElem h)

theorem within (w : Wire) {p i k : Nat} (parent : p < w.length)
    (member : (children w p)[k]? = some i) :
    offset w.zipIdx p + k < offset w.zipIdx w.length := by
  have bound := disjoint w.zipIdx p w.length parent
  have index := (List.getElem?_eq_some_iff.mp member).choose
  change k < (owners w.zipIdx p).length at index
  omega


-- The count loop computes owners.length per parent. The prefix loop
-- computes offset, the scatter loop implements fill, and shared exposes
-- the half-open interval used by packed. Keep all four operations visible.
def storage := include_str "../rust/src/aststorage.rs"
def packingRust := r###"pub(super) fn pack_children(nodes: &mut [Node]) {
    let mut offsets = vec![0; nodes.len()+1];
    for node in nodes.iter() {
        if let Some(parent) = node.parent {
            offsets[parent.0+1] += 1;
        }
    }
    for index in 1..offsets.len() {
        offsets[index] += offsets[index-1];
    }
    let mut children = vec![NodeId(0); offsets[nodes.len()]];
    let mut cursors = offsets.clone();
    for (index, node) in nodes.iter().enumerate() {
        if let Some(parent) = node.parent {
            children[cursors[parent.0]] = NodeId(index);
            cursors[parent.0] += 1;
        }
    }
    let children = Arc::new(children);
    for (index, node) in nodes.iter_mut().enumerate() {
        node.children = PackedSlice::shared(&children, offsets[index]..offsets[index+1]);
    }
}"###

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem installed :
    String.ofList ((storage.toList.drop 1244).take 809) = packingRust := by
  decide +kernel

-- Only lists require a target for every extent. A punctuation role
-- (such as the colon of a case) can legitimately have no node.
abbrev Spans := List ThorIndexRoute.Span

def operands (w : Wire) (i : Nat) (xs : Spans) := xs.mapM (resolveSpan w i)

theorem complete {w : Wire} {i : Nat} {xs : Spans} {ys : List Nat} :
    operands w i xs = some ys ↔
    xs.length = ys.length ∧ ∀ (j : Nat) x, xs[j]? = some x → resolveSpan w i x = ys[j]? := by
  unfold operands
  induction xs generalizing ys with
  | nil => simp [eq_comm]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons y ys =>
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
        List.cons.injEq,List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨a,h,b,hb,rfl,rfl⟩
        obtain ⟨len,atPos⟩ := ih.mp hb
        refine ⟨len,?_⟩
        rintro (_|j) s eq
        · cases Option.some.inj eq; exact h
        · exact atPos j s eq
      · rintro ⟨l,eq⟩
        exact ⟨_,eq 0 x rfl,_,ih.mpr ⟨l,fun j s t => eq (j+1) s t⟩,rfl,rfl⟩

theorem noCompaction {w : Wire} {i : Nat} {xs : Spans} {ys : List Nat}
    (success : operands w i xs = some ys) :
    xs.filterMap (resolveSpan w i) = ys := by
  unfold operands at success
  induction xs generalizing ys with
  | nil => simpa using success
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at success
    obtain ⟨y,h,rest,ok,rfl⟩ := success
    simp [h,ih ok]

theorem missing {w : Wire} {i j : Nat} {xs : Spans} {s}
    (atPos : xs[j]? = some s) (absent : resolveSpan w i s = none) :
    operands w i xs = none := by
  cases h : operands w i xs with
  | none => rfl
  | some ys =>
    obtain ⟨len,all⟩ := complete.mp h
    have valid := (List.getElem?_eq_some_iff.mp atPos).choose
    have eq := all j s atPos
    rw [absent,List.getElem?_eq_getElem (show j < ys.length by omega)] at eq
    contradiction

open ThorFrontGrammar ThorSyntaxInput
open ThorIndexCache (Fits Digest ValidAction Request)

-- Relate a real consumer of the restored arena to the pre-overlay row
-- order. No uniqueness of spans or successful reader/cache premise.
theorem delivered {cfg testing forced name key tags p observed} (fits : Fits key)
    (tree : FileEvidence SourceEntry cfg testing forced name key.source tags (some p))
    (positions : PositionEvidence key.source p observed)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) (i : Nat) :
    (routeCache (read cfg testing forced name) key fits d bucket enable arena actions).map
      (fun a => packed a.2.1 i) = some (children p.input.raw i) := by
  rw [(fromGrammar fits tree positions d bucket enable arena ok).1,Option.map_some]
  change some (packed (ThorFrontResolve.rows p.input) i) = _
  rw [preserved,← ids,← ids i p.input.raw,ThorFrontResolve.rows,skeleton _ _ (ThorFrontOverlay.stable _ _)]

end ThorSyntaxPacking
