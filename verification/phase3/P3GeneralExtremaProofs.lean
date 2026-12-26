import P3GeneralTyped

namespace Production.Standard.General.Resolved.Core.Extrema
open PartC Control Collection
set_option autoImplicit false

-- This property is about all primitive operands, including calls and
-- indirect reads. A later branch that exits cannot reach the fold.
theorem afterCapture {m : Project Item} {args : List Expr} {scope h n xs parts k j ys r t l}
    (site : Site) (high pair elem kinds)
    (captured : Arguments m (args.map (eval operations scope)) h n xs parts k j)
    (reduced : Runs m (fold site high pair elem kinds parts.flatten none) k j ys r t l) :
    Runs m (eval operations scope (.primitive site (.extreme high pair elem kinds) args))
      h n (xs ++ ys) r t l := by
  rw [eval,descend]
  exact Control.bind captured.done reduced

theorem noFixedPair (high : Bool) (elem : Abi) (parts : List Spread) (inputs : List Abi)
    (missing : !parts.contains .slice) :
    primShape (.extreme high true elem parts) (Formation.valueTypes inputs) = none := by
  have never : reductionShape parts ≠ some true := by
    unfold reductionShape
    split <;> simp_all [guard,failure,spreadShape] <;> split <;> simp_all
    split <;> simp
  unfold primShape
  simp only [resultTypes]
  generalize h : reductionShape parts = q at *
  cases q with
  | none => simp
  | some v => cases v <;> simp_all [guard,failure]

theorem emptyBorrow (site : Site) (high : Bool) (w : Window) (empty : w.size = 0) :
    fold site high true (.base .int) [.slice] [.data (.view w)] none =
      values [.data (.number 0),.data (.flag false)] := by
  simp [fold,Fixed.snapshot,empty,chunk,finish,Fixed.zero,emit]

theorem seeded (site : Site) (high : Bool) (w : Window) (empty : w.size = 0)
    (x : Item) (ty : Abi) :
    fold site high true ty [.scalar,.slice] [x,.data (.view w)] none =
      values [x,.data (.flag true)] := by
  simp [fold,Fixed.snapshot,empty,chunk,finish,emit]

theorem viewRead (site : Site) (high pair : Bool) (w : Window) (nonempty : w.size ≠ 0)
    (start : Option Item) :
    fold site high pair (.base .int) [.slice] [.data (.view w)] start =
      .action (.load site w 0 w.size "int-array" fun raw =>
        chunk site high (finish pair (.base .int)) start (Fixed.unpack raw.bits)) := by
  simp [fold,Fixed.snapshot,nonempty]

-- Comparing two runtime strings observes both borrowed headers. The
-- chosen value retains its identity even when their bytes are equal.
theorem borrowedText (site : Site) (high : Bool) (x y : Window) (k : Item → Code) :
    select site high (.data (.textOwner x)) (.data (.textOwner y)) k =
    .action (.load site x 0 x.size "string" fun u =>
      .action (.load site y 0 y.size "string" fun v =>
        match Search.compare (if high then .gt else .lt) (.record u) (.record v) with
        | some (.flag left) =>
          k (if left then .data (.textOwner x) else .data (.textOwner y))
        | _ => malformed "unordered reduction")) := by
  rfl

theorem oppositeZero (site : Site) (high : Bool) (a b : Floating.Value)
    (az : a.magnitude = 0) (bz : b.magnitude = 0) (opposite : a.negative ≠ b.negative)
    (k : Item → Code) :
    ∃ z, (z = a ∨ z = b) ∧ z.negative = !high ∧
      select site high (.floating a) (.floating b) k = k (.floating z) := by
  have same : a.signed = b.signed := by simp [Floating.Value.signed,az,bz]
  cases high <;> cases ha : a.negative <;> cases hb : b.negative <;>
    simp [ha,hb] at opposite
  all_goals first
    | exact ⟨a,Or.inl rfl,ha,by simp [select,leftFloat,same,ha]⟩
    | exact ⟨b,Or.inr rfl,hb,by simp [select,leftFloat,same,ha]⟩

abbrev Word := BitVec 64
def word (x : Word) : Item := .data (.number x)
def prefer (high : Bool) (x y : Word) : Word :=
  if (if high then y.toInt < x.toInt else x.toInt < y.toInt) then x else y

def score (high : Bool) (x : Word) : Int := if high then x.toInt else -x.toInt

theorem winner (high : Bool) (xs : List Word) (x : Word) :
    let v := xs.foldl (prefer high) x
    v ∈ x::xs ∧ ∀ y ∈ x::xs, score high y ≤ score high v := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    obtain ⟨member,top⟩ := ih (prefer high x y)
    have bound := top _ (List.mem_cons_self ..)
    have first : prefer high x y = x ∨ prefer high x y = y := by
      unfold prefer
      split <;> split <;> simp
    have dominates : score high x ≤ score high (prefer high x y) ∧
        score high y ≤ score high (prefer high x y) := by
      cases high <;> simp [score,prefer] <;> split <;> omega
    constructor
    · rcases List.mem_cons.mp member with eq|other
      · rw [eq]
        rcases first with h|h <;> simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other)
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|later
      · exact Int.le_trans dominates.1 bound
      · exact Int.le_trans dominates.2 bound
      · exact top _ (List.mem_cons_of_mem _ later)

theorem reduceWords (site : Site) (high : Bool) (k : Option Item → Code)
    (xs : List Word) (x : Word) :
    chunk site high k (some (word x)) (xs.map word) =
      k (some (word (xs.foldl (prefer high) x))) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,chunk,List.foldl_cons]
    refine Eq.trans ?_ (ih (prefer high x y))
    cases high
    · change chunk site false k (some (if x.slt y then word x else word y)) _ = _
      simp [BitVec.slt,prefer,apply_ite word]
    · change chunk site true k (some (if y.slt x then word x else word y)) _ = _
      simp [BitVec.slt,prefer,apply_ite word]

-- No restriction on the number or values of elements. The result is
-- an actual candidate and a bound on every candidate, even for ties.
theorem fixedBound (site : Site) (high : Bool) (x : Word) (xs : List Word) :
    ∃ v ∈ x::xs, (∀ y ∈ x::xs, score high y ≤ score high v) ∧
      fold site high false (.base .int) [.fixed (xs.length+1)] [.array ((x::xs).map word)] none =
        values [word v] := by
  obtain ⟨member,top⟩ := winner high xs x
  refine ⟨_,member,top,?_⟩
  rw [fold]
  simp only [List.length_map,List.length_cons,beq_self_eq_true,List.map_cons]
  rw [chunk,reduceWords]
  rfl

-- The continuation of the checked load has the same bound as a
-- fixed expansion. The flag tracks whether a candidate was supplied.
theorem sliceBound (site : Site) (high : Bool) (x : Word) (xs : List Word)
    (raw : Value) (contents : Fixed.unpack raw.bits = (x::xs).map word) :
    ∃ v ∈ x::xs, (∀ y ∈ x::xs, score high y ≤ score high v) ∧
      chunk site high (finish true (.base .int)) none (Fixed.unpack raw.bits) =
        values [word v,.data (.flag true)] := by
  obtain ⟨member,top⟩ := winner high xs x
  refine ⟨_,member,top,?_⟩
  rw [contents,List.map_cons,chunk,reduceWords]
  rfl

end Production.Standard.General.Resolved.Core.Extrema
