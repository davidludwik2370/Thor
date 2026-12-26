import ThorHelperEffects

/- The verb supplies a decomposed rendered field. Sign and base marker
   precede zeroes. Only the initial decimal run may be grouped. -/
namespace ThorHelperText
abbrev Text := List Char

def group : Text → Text
  | [] => []
  | c :: cs => c :: (if cs ≠ [] ∧ cs.length % 3 = 0 then [','] else []) ++ group cs

def scan (first : Bool) : Text → Text
  | [] => []
  | c :: cs =>
    let tail := c :: scan false cs
    if !first && (cs.length+1)%3 == 0 then ',' :: tail else tail

theorem grouping (xs : Text) (first : Bool) :
    scan first xs =
    (if first = false ∧ xs ≠ [] ∧ xs.length % 3 = 0 then [','] else []) ++ group xs := by
  induction xs generalizing first with
  | nil => simp [group,scan]
  | cons c cs ih =>
    simp only [group,scan,ih false,List.length_cons,List.cons_append]
    cases first <;> simp <;> split <;> simp_all

theorem commas (xs : Text) : (group xs).length = xs.length + (xs.length - 1)/3 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [group]
    | cons x xs =>
      simp only [List.length_cons] at ih
      rw [group]
      simp only [List.length_append,List.length_cons,ih]
      split <;> simp_all <;> omega

inductive Align where | right | center | left deriving DecidableEq
structure Flags where
  align : Align := .right
  fill : Char := ' '
  numericZero : Bool := false
  integerPrecision : Bool := false
  grouping : Bool := false
  deriving DecidableEq
structure Field where
  head : Text
  digits : Text
  tail : Text
  deriving DecidableEq

def zero (s : Flags) := s.numericZero && s.align == .right && !s.integerPrecision

def layout (s : Flags) (width : Nat) (v : Field) : Text :=
  let body := (if s.grouping then group v.digits else v.digits) ++ v.tail
  let n := width - (v.head ++ body).length
  if zero s then v.head ++ List.replicate n '0' ++ body else
  match s.align with
  | .left => v.head ++ body ++ List.replicate n s.fill
  | .right => List.replicate n s.fill ++ v.head ++ body
  | .center => List.replicate (n/2) s.fill ++ v.head ++ body ++ List.replicate ((n+1)/2) s.fill

def bodyLen (s : Flags) (v : Field) :=
  v.head.length + v.digits.length + v.tail.length +
    if s.grouping then (v.digits.length-1)/3 else 0

def write (s : Flags) (width : Nat) (v : Field) : Text :=
  let n := width - bodyLen s v
  let left := match s.align with | .right => n | .center => n/2 | .left => 0
  let fill := if zero s then '0' else s.fill
  (if zero s then v.head else []) ++ List.replicate left fill ++
    (if zero s then [] else v.head) ++
    (if s.grouping then scan true v.digits else v.digits) ++ v.tail ++
    List.replicate (n-left) fill

theorem aligned (s width v) : write s width v = layout s width v := by
  have odd (n : Nat) : n-n/2 = (n+1)/2 := by omega
  rcases s with ⟨a,f,z,p,g⟩
  cases a <;> cases g <;>
    simp [write,layout,bodyLen,grouping,zero,commas,List.append_assoc,odd,Nat.add_assoc,
          Nat.add_left_comm,Nat.add_comm] <;> split <;> simp_all

theorem width_law (s width v) : (write s width v).length = max width (bodyLen s v) := by
  rw [aligned]
  unfold layout bodyLen
  cases s.grouping <;> cases s.align <;> simp [commas] <;> split <;> simp [commas] <;> omega

-- Guard in bytes, independent of the rune count used to choose padding.
def fits (cap used base separators n stride : Nat) :=
  base ≤ cap ∧ separators ≤ cap-base ∧ n ≤ (cap-base-separators)/stride ∧
  used ≤ cap ∧ base+separators+n*stride ≤ cap-used

theorem exact_size (cap used base sep n stride) (h : stride > 0) :
    fits cap used base sep n stride ↔ used+base+sep+n*stride ≤ cap := by
  unfold fits
  rw [Nat.le_div_iff_mul_le h]
  omega

end ThorHelperText
