import P3GeneralValues

/- Resolved integer enums. Static initializers refer to earlier members
   through the declarations in scope and are evaluated before assigning
   the numeric code. Text formatting searches the declaration order,
   since different names can denote the same code. -/
namespace Production.Standard.General.Resolved.Core.EnumLayout
set_option autoImplicit false

abbrev Fields := List (String × Int)
abbrev Specs := List (String × Option Int)

def assign (next : Int) : Specs → Fields
  | [] => []
  | (name,value)::rest =>
    let n := value.getD next
    (name,n)::assign (n+1) rest

def valid (w : WordType) (fields : Fields) :=
  (fields.map Prod.fst).Nodup ∧ ∀ entry ∈ fields, w.fits entry.2 = true

-- The caller supplies an integer base and legal, non-reserved names.
-- Empty enums remain outside this partial constructor.
def make (w : WordType) (xs : Specs) : Option Fields :=
  let fs := assign 0 xs
  if fs.isEmpty || !(fs.map Prod.fst).Nodup || !fs.all (fun e => w.fits e.2) then none
  else some fs

def first (v : Int) : Fields → Option String
  | [] => none
  | (k,n)::tail => if n = v then some k else first v tail

def display (fields : Fields) (value : Int) :=
  (first value fields).getD ("%!(BAD ENUM VALUE=" ++ toString value ++ ")")

theorem names (xs : Specs) (n : Int) :
    (assign n xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing n with
  | nil => rfl
  | cons pair rest ih => rcases pair with ⟨k,v⟩; simp [assign,ih]

theorem formation {w : WordType} {xs : Specs} {fs : Fields}
    (ok : make w xs = some fs) :
    fs = assign 0 xs ∧ fs ≠ [] ∧ valid w fs := by
  unfold make at ok
  dsimp only at ok
  split at ok
  · contradiction
  · next h =>
      cases ok
      simp [Bool.or_eq_true] at h
      exact ⟨rfl,h.1.1,h.1.2,fun (a,b) => h.2 a b⟩

theorem lookup {fs : Fields} {n : Int} {k : String} :
    first n fs = some k ↔
      ∃ before after, fs = before ++ (k,n)::after ∧ ∀ e ∈ before, e.2 ≠ n := by
  induction fs with
  | nil => simp [first]
  | cons pair rest ih =>
    rcases pair with ⟨name,v⟩
    constructor
    · intro ok
      by_cases h : v = n
      · simp [first,h] at ok
        exact ⟨[],rest,by simp [h,ok],by simp⟩
      · simp [first,h] at ok
        obtain ⟨pre,post,rfl,early⟩ := ih.mp ok
        exact ⟨(name,v)::pre,post,rfl,by simp [h]; exact fun a b => early (a,b)⟩
    · rintro ⟨pre,post,eq,early⟩
      cases pre with
      | nil =>
        simp at eq
        simp [first,eq]
      | cons x xs =>
        simp only [List.cons_append,List.cons.injEq] at eq
        have skip : v ≠ n := early (name,v) (by simp [eq.1])
        simp only [first,skip,↓reduceIte]
        exact ih.mpr ⟨xs,post,eq.2,fun e he => early e (List.mem_cons_of_mem _ he)⟩

theorem absent (fs : Fields) (n : Int) :
    first n fs = none ↔ ∀ e ∈ fs, e.2 ≠ n := by
  induction fs with
  | nil => simp [first]
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    by_cases h : v = n <;> simp [first,h,ih]

theorem boundaries :
    let byte : WordType := ⟨false,8⟩
    let signed : WordType := ⟨true,16⟩
    make byte [("a",none),("b",some 9),("c",none)] =
      some [("a",0),("b",9),("c",10)] ∧
    make signed [("low",some (-3)),("first",none),("high",some 12),("next",none)] =
      some [("low",-3),("first",-2),("high",12),("next",13)] ∧
    make byte [("a",some 255),("b",none)] = none ∧
    make byte [("a",some 255),("b",some 0)] = some [("a",255),("b",0)] ∧
    make byte [("a",none),("a",some 2)] = none ∧
    make byte [("a",some (-1))] = none ∧
    make byte [("one",some 1),("two",some 1)] = some [("one",1),("two",1)] ∧
    display [("one",1),("two",1)] 1 = "one" ∧
    display [("two",1),("one",1)] 1 = "two" ∧
    display [("one",1),("two",1)] 0 = "%!(BAD ENUM VALUE=0)" := by decide +kernel

end Production.Standard.General.Resolved.Core.EnumLayout
