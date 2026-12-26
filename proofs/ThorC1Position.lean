import ThorC1Comments

/- Native byte columns, before any editor conversion.  Compare the current
   line cache (a rune walk) and the slow path (a byte walk) with the count
   of line feeds and the length of the last line at the requested offset. -/
namespace ThorC1Position
open ThorC15Cursor ThorC15Read
set_option maxHeartbeats 20000000
set_option maxRecDepth 70000

-- Read the condition separately so the old always-cached behavior can
-- be executed on the very same state as the new implementation.
def program (s : String) : Option Bool := do
  let body := (lines s).dropWhile (· != "offset_to_pos :: proc(t: ^Tokenizer, offset: int) -> Pos {")
  let _::"\tline := t.line_count"::"\tstart := t.line_offset"::
    "\t// A multiline diagnostic can refer back to its opening delimiter."::
    "\t// Token positions on the current line retain the constant-time path."::
    cond::"\t\tline, start = 1, 0"::"\t\tfor i in 0..<offset {"::
    "\t\t\tif t.src[i] == '\\n' {"::"\t\t\t\tline += 1"::"\t\t\t\tstart = i+1"::
    "\t\t\t}"::"\t\t}"::"\t}"::""::"\treturn Pos {"::"\t\tfile = t.path,"::
    "\t\toffset = offset,"::"\t\tline = line,"::"\t\tcolumn = offset-start+1,"::
    "\t}"::"}"::_ := body | none
  if cond == "\tif offset < start {" then return true
  guard (cond == "\tif false {")
  return false

theorem decoded : program source = some true := by decide +kernel

structure State where
  offset : Nat
  line : Nat
  start : Nat
  deriving DecidableEq, Repr

def step (s : State) (r : Rune) : State :=
  let next := s.offset + r.2
  if r.1 == 10 then ⟨next,s.line+1,next⟩ else {s with offset := next}

def byte (s : State) (b : Nat) := step s (b,1)
def origin (line : Nat) : State := ⟨0,line,0⟩
def walk (bs : Raw) (line := 1) := bs.foldl byte (origin line)
def tailWidth (bs : Raw) := (bs.reverse.takeWhile (· != 10)).length

theorem noBreaks (bs : Raw) (s : State) (ok : ∀ b ∈ bs, b ≠ 10) :
    bs.foldl byte s = {s with offset := s.offset + bs.length} := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.foldl_cons, ih _ ok.2]
    simp [byte,step,ok.1,Nat.add_comm 1,Nat.add_assoc]

-- Every prefix of the decoded stream is related to exactly the prefix
-- of the source it consumed. No assumption that a prefix ends on ASCII.
theorem prefixWalk (fuel count : Nat) (bs : Raw) (s : State) :
    let rs := (collect fuel bs).take count
    rs.foldl step s = (bs.take (rs.map Prod.snd).sum).foldl byte s ∧
    (rs.map Prod.snd).sum ≤ bs.length := by
  induction fuel generalizing count bs s with
  | zero => simp [collect]
  | succ fuel ih =>
    cases count with
    | zero => simp
    | succ n =>
      cases bs with
      | nil => simp [collect]
      | cons b bs =>
        let r := firstByte b bs
        let k := r.2-1
        let rest := bs.drop k
        let rs := (collect fuel rest).take n
        let m := (rs.map Prod.snd).sum
        have width := byteBounds b bs
        have rk : r.2 = k+1 := by unfold k r; omega
        have sz : (bs.take k).length = k := by rw [List.length_take]; unfold k r; omega
        have advance : (b::bs.take k).foldl byte s = step s r := by
          by_cases lt : b < 128
          · simp [byte,r,k,firstByte,lt]
          have hi := ThorC1Comments.wide b bs (by omega)
          rw [List.foldl_cons,noBreaks _ _ (fun x h => by have := hi.2 x h; omega),sz]
          have neq : r.1 ≠ 10 := by unfold r; omega
          simp [byte,step,neq,show b ≠ 10 by omega,rk,Nat.add_assoc,Nat.add_comm 1]
        obtain ⟨eq,small⟩ := ih n rest (step s r)
        change m ≤ rest.length at small
        simp only [collect,List.take_succ_cons,List.map_cons,List.sum_cons,List.length_cons]
        change (rs.foldl step (step s r) = ((b::bs).take (r.2+m)).foldl byte s) ∧ r.2+m ≤ bs.length+1
        constructor
        · rw [show r.2+m = k+m+1 by omega,List.take_succ_cons,List.take_add,← List.cons_append,List.foldl_append,advance]
          exact eq
        · unfold rest at small; rw [List.length_drop] at small; unfold k r at *; omega

theorem counted (bs : Raw) (line) :
    (walk bs line).offset = bs.length ∧ (walk bs line).line = line + bs.count 10 ∧
    (walk bs line).start + tailWidth bs = bs.length := by
  suffices h : ∀ xs : Raw, (walk xs.reverse line).offset = xs.reverse.length ∧
      (walk xs.reverse line).line = line + xs.reverse.count 10 ∧
      (walk xs.reverse line).start + tailWidth xs.reverse = xs.reverse.length by
    simpa using h bs.reverse
  intro xs
  induction xs with
  | nil => simp [walk,origin,tailWidth]
  | cons x xs ih =>
    simp only [walk,tailWidth,List.reverse_reverse] at ih
    simp only [walk,tailWidth,List.reverse_cons,List.foldl_append,
      List.foldl_cons,List.foldl_nil,List.count_append,List.length_append]
    by_cases h : x = 10 <;> simp [byte,step,h] at * <;> omega

-- If no line begins after the queried offset the cached state is exact.
theorem stable (xs ys : Raw) (line) (ok : (walk (xs++ys) line).start ≤ xs.length) :
    (walk (xs++ys) line).line = (walk xs line).line ∧
    (walk (xs++ys) line).start = (walk xs line).start := by
  suffices h : ∀ zs : Raw, (walk (xs++zs.reverse) line).start ≤ xs.length →
      (walk (xs++zs.reverse) line).line = (walk xs line).line ∧
      (walk (xs++zs.reverse) line).start = (walk xs line).start by
    simpa using h ys.reverse (by simpa using ok)
  intro zs
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have size := (counted (xs++zs.reverse) line).1
    simp only [walk,List.reverse_cons,← List.append_assoc,List.foldl_append,
      List.foldl_cons,List.foldl_nil,byte,step,List.length_append] at *
    split
    · intro bad; simp only at bad; omega
    · exact ih

-- Use signed columns for the executable projection, so a stale cached
-- line start cannot disappear into saturating natural subtraction.
def locate (repair : Bool) (s : State) (before : Raw) : Nat × Int :=
  let a := if repair && before.length < s.start then walk before else s
  (a.line,(before.length : Int) - (a.start : Int) + 1)

def expectedAt (raw : Raw) (offset : Nat) :=
  let bs := raw.take offset
  ((if raw.isEmpty then 0 else 1) + bs.count 10, (tailWidth bs : Int) + 1)

theorem position (raw : Raw) (count offset : Nat)
    (behind : offset ≤ (((collect raw.length raw).take count).map Prod.snd).sum) :
    let s := ((collect raw.length raw).take count).foldl step (origin (if raw.isEmpty then 0 else 1))
    (program source).map (fun fix => locate fix s (raw.take offset)) = some (expectedAt raw offset) := by
  let first := if raw.isEmpty then 0 else 1
  let n := (((collect raw.length raw).take count).map Prod.snd).sum
  let xs := raw.take offset
  let ys := (raw.take n).drop offset
  obtain ⟨same,bound⟩ := prefixWalk raw.length count raw (origin first)
  change n ≤ raw.length at bound
  change offset ≤ n at behind
  have split : raw.take n = xs ++ ys := by
    unfold xs ys
    conv => rhs; lhs; rw [← Nat.min_eq_left behind,← List.take_take]
    rw [List.take_append_drop]
  rw [split] at same
  have sz : xs.length = offset := by unfold xs; rw [List.length_take]; omega
  change (program source).map _ = _
  rw [decoded,Option.map_some,same]
  change some (locate true (walk (xs++ys) first) xs) =
    some (first + xs.count 10, (tailWidth xs : Int) + 1)
  simp only [locate,Bool.true_and,decide_eq_true_eq]
  split
  · have ne : raw.isEmpty = false := by
      cases raw with
      | nil => simp [xs,ys,walk,origin] at *
      | cons => rfl
    have one : first = 1 := by simp [first,ne]
    rw [one]
    have vals := counted xs 1
    simp only [Option.some.injEq,Prod.mk.injEq]; constructor <;> omega
  · next ge =>
    obtain ⟨line,start⟩ := stable xs ys first (by omega)
    rw [line,start]
    have vals := counted xs first
    simp only [Option.some.injEq,Prod.mk.injEq]; constructor <;> omega

end ThorC1Position
