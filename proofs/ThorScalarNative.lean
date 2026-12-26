import ThorScalar

/- Native slice operations fail on short inputs. Keep this separate from
   the total grammar reader. The compiler consumes a borrowed byte slice
   and pushes into a vector. No cached tree or resolver certificate enters. -/
namespace ThorScalarNative
open ThorScalar

def skip (n : Nat) (s : Bytes) : Option Bytes :=
  if n ≤ s.length then some (s.drop n) else none

theorem skip_prefix (a b : Bytes) : skip a.length (a ++ b) = some b := by
  simp [skip]

def more : Nat → Bytes → Option (List Step)
  | 0, _ => none
  | n+1, s => do
    let start ← skip 4 s
    let id := headWord start
    let tail := tailWord start
    if tail.head? == some 10 || id == ascii "return" then return []
    let value ← skip 4 tail
    let stop := tailWord value
    let op ← stop[1]?
    let prev ← skip 3 stop
    let next ← skip 1 (tailWord prev)
    return ⟨id,headWord value,op⟩ :: (← more n next)

-- The extra cursor visit consumes the exit. Each further iteration takes
-- at least one byte from the remaining input. No source-dependent recursion
-- is needed on the native stack.
def file (lib : Bool) (s : Bytes) : Option File := do
  let p ← skip 8 s
  let f ← skip (if lib then 11 else 1) (tailWord p)
  let x ← skip 7 (tailWord f)
  let body ← skip 16 (tailWord x)
  return ⟨headWord p, headWord f, headWord x, ← more (s.length + 1) body⟩

theorem remaining (s : Bytes) : (tailWord s).length ≤ s.length := by
  have := congrArg List.length (List.takeWhile_append_dropWhile (p := atom) (l := s))
  rw [List.length_append] at this
  unfold tailWord
  omega

theorem consumes {n s t} (h : skip (n+1) s = some t) : t.length < s.length := by
  unfold skip at h
  split at h
  · cases h
    rw [List.length_drop]
    omega
  · contradiction

-- split_at(count(take_while ...)) returns these two slices, even on
-- malformed input. A successful iteration always advances the cursor.
theorem word (s : Bytes) :
    (s.take (headWord s).length, s.drop (headWord s).length) =
      (headWord s, tailWord s) := by
  have sep : headWord s ++ tailWord s = s := List.takeWhile_append_dropWhile
  have split (x y : Bytes) : ((x ++ y).take x.length,(x ++ y).drop x.length) = (x,y) := by simp
  have h := split (headWord s) (tailWord s)
  rw [sep] at h
  exact h

theorem advances {s i v p next}
    (a : skip 4 s = some i) (b : skip 4 (tailWord i) = some v)
    (c : skip 3 (tailWord v) = some p) (d : skip 1 (tailWord p) = some next) :
    next.length < s.length := by
  exact Nat.lt_trans (Nat.lt_of_lt_of_le (consumes d) (remaining p))
    (Nat.lt_trans (Nat.lt_of_lt_of_le (consumes c) (remaining v))
      (Nat.lt_trans (Nat.lt_of_lt_of_le (consumes b) (remaining i)) (consumes a)))

-- Rust tests only the leading letter after the word scan. It also inserts
-- a name into the used set *after* checking the literal and the operator.
def first (x : Bytes) := x.head?.any letter && !(reserved.map ascii).contains x

def validate (used : List Bytes) : List Step → Bool
  | [] => true
  | a::rest =>
    if !first a.localName || !number a.literal || !supported a.op then false
    else if used.contains a.localName then false else validate (a.localName::used) rest

def guardFile (lib : Bool) (f : File) :=
  (if lib then first f.pkg else f.pkg == ascii "main") &&
  first f.symbol && first f.param && f.symbol != f.param && !f.steps.isEmpty &&
  validate [f.param,f.symbol] f.steps

theorem word_name s : first (headWord s) = name (headWord s) := by
  simp [first,name,headWord,List.all_takeWhile]

theorem more_guard {n s steps} (h : more n s = some steps) (used) :
    validate used steps = well used steps := by
  induction n generalizing s steps used with
  | zero => simp [more] at h
  | succ n ih =>
    simp only [more,bind,Option.bind_eq_some_iff] at h
    obtain ⟨i,_,h⟩ := h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨v,_,op,_,p,_,next,_,tail,rest,eq⟩ := h
      cases eq
      rw [validate,well,word_name,ih rest]
      grind

theorem checked {s lib f} (h : file lib s = some f) :
    guardFile lib f = admissible lib f := by
  simp only [file,bind,Option.bind_eq_some_iff] at h
  obtain ⟨p,_,x,_,y,_,body,_,ss,ok,eq⟩ := h
  cases eq
  simp only [guardFile,admissible,word_name,more_guard ok]

theorem more_total {used steps x} (ok : well used steps) (hx : x.all atom)
    (lib : Bool) (fuel : Nat) (len : steps.length ≤ fuel) :
    more (fuel + 1) (rows .thor lib x steps) = some steps := by
  induction steps generalizing used x fuel with
  | nil =>
    have stop : (tailWord (x ++ suffixText lib)).head? = some 10 := by
      cases lib <;> exact congrArg List.head? (split_tail hx 10 _ (by decide))
    have init : skip 4 (rows .thor lib x []) = some (x ++ suffixText lib) := by
      rw [rows, List.append_assoc]
      exact skip_prefix (exitText .thor) _
    simp [more, init, stop]
  | cons a rest ih =>
    cases fuel with
    | zero => simp at len
    | succ n =>
      simp only [well,Bool.and_eq_true_iff] at ok
      obtain ⟨⟨⟨⟨hn,_⟩,hc⟩,_⟩,ht⟩ := ok
      have nameOk := name_letters hn
      have numOk := digits hc
      have h := ih ht nameOk n (Nat.le_of_succ_le_succ len)
      have ns := not_return hn
      have eq : assignText .thor = [32,58,62,32] := rfl
      have pad : ascii "    " = [32,32,32,32] := rfl
      have s32 : atom 32 = false := by decide
      have s10 : atom 10 = false := by decide
      rw [rows,eq,pad,more]
      simp [skip,List.append_assoc, split_head nameOk 32 _ s32,split_tail nameOk 32 _ s32,
        ns,split_head numOk 32 _ s32,split_tail numOk 32 _ s32,split_tail hx 10 _ s10,h]

theorem complete {lib f} (ok : admissible lib f) : file lib (text .thor lib f) = some f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,hx⟩,_⟩,_⟩,wf⟩ := ok
  have pkg : f.pkg.all atom := by
    split at hp
    · exact name_letters hp
    · rw [beq_iff_eq.mp hp]; decide
  have len : f.steps.length ≤ (text .thor lib f).length := by
    simp only [text,List.length_append]
    have := bodySize .thor lib f.param f.steps
    omega
  have body := more_total wf (name_letters hx) lib _ len
  have p : ascii "package " = [112,97,99,107,97,103,101,32] := rfl
  have tail : ascii ": int) -> int {\n" =
      [58,32,105,110,116,41,32,45,62,32,105,110,116,32,123,10] := rfl
  have introD : introText .thor = [32,58,58,32,102,110,40] := rfl
  have h32 : atom 32 = false := by decide
  have h58 : atom 58 = false := by decide
  have h10 : atom 10 = false := by decide
  have delim (rest : Bytes) :
      headWord (f.pkg ++ (afterPackage lib ++ rest)) = f.pkg ∧
      skip (if lib then 11 else 1) (tailWord (f.pkg ++ (afterPackage lib ++ rest))) = some rest := by
    have eq : afterPackage lib = 10 :: (afterPackage lib).tail := by cases lib <;> rfl
    have size : (if lib then 11 else 1) = (afterPackage lib).length := by cases lib <;> rfl
    have pref : afterPackage lib ++ rest = 10 :: ((afterPackage lib).tail ++ rest) := by rw [eq]; rfl
    rw [pref,split_head pkg 10 _ h10,split_tail pkg 10 _ h10,← pref,size,skip_prefix]
    exact ⟨rfl,rfl⟩
  generalize hh : text .thor lib f = whole at body ⊢
  unfold file
  generalize he : whole.length = n at body ⊢
  rw [← hh,text,p,tail,introD]
  have jump : ∀ (a : Bytes), skip 8 ([112,97,99,107,97,103,101,32] ++ a) = some a :=
    fun a => skip_prefix [112,97,99,107,97,103,101,32] a
  simp only [List.append_assoc,jump,bind, Option.bind, (delim _).1,(delim _).2]
  simp [skip,split_head (name_letters hf) _ _ h32,split_tail (name_letters hf) _ _ h32,
    split_head (name_letters hx) _ _ h58,split_tail (name_letters hx) _ _ h58,body]

-- The forward append loop retains its prefix and changes the current
-- register only after spelling the previous operand.
def write (d : Syntax) (lib : Bool) (out prev : Bytes) : List Step → Bytes
  | [] => out ++ exitText d ++ prev ++ suffixText lib
  | a::rest =>
    write d lib (out ++ ascii "    " ++ a.localName ++ assignText d ++ a.literal ++
      [32, a.op, 32] ++ prev ++ [10]) a.localName rest

theorem appended d lib out prev steps :
    write d lib out prev steps = out ++ rows d lib prev steps := by
  induction steps generalizing out prev with
  | nil => simp [write,rows,List.append_assoc]
  | cons a rest ih => rw [write,ih,rows]; simp [List.append_assoc]

def emit (d : Syntax) (lib : Bool) (f : File) :=
  write d lib (ascii "package " ++ f.pkg ++ afterPackage lib ++ f.symbol ++ introText d ++
    f.param ++ ascii ": int) -> int {\n") f.param f.steps

theorem bytes d lib f : emit d lib f = text d lib f := appended ..

def translate (lib : Bool) (s : Bytes) : Option Bytes := do
  let f ← file lib s
  if !admissible lib f || emit .thor lib f != s then none else some (emit .odin lib f)

theorem recognized {lib s t} : translate lib s = some t ↔
    ∃ f, admissible lib f = true ∧ text .thor lib f = s ∧ text .odin lib f = t := by
  constructor
  · unfold translate
    cases h : file lib s with
    | none => simp
    | some f =>
      simp only [bind, Option.bind, bytes]
      split
      · simp
      · next no =>
        simp at no
        intro he
        exact ⟨f,no.1,no.2,Option.some.inj he⟩
  · rintro ⟨f, ok, rfl, rfl⟩
    simp [translate, complete ok, ok, bytes]

end ThorScalarNative
