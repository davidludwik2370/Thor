import ThorCallInput

/- Service contracts on normal return. A formatter supplies the bytes for a
   single decimal field. Literal conversion and collection visits are explicit.
   The allocation, panic and native ABI boundary is documented separately. -/
namespace ThorServices
open ThorInput (Bytes word decimal)

-- Independent source recursion versus appending into a target builder.
-- A visit can emit zero, one or many values and update arbitrary state.
def visit (f : σ → α → σ × List β) (state : σ) : List α → σ × List β
  | [] => (state,[])
  | x::xs =>
    let (s,front) := f state x
    let (t,back) := visit f s xs
    (t,front ++ back)

def append (f : σ → α → σ × List β) (acc : σ × List β) (x : α) :=
  let (s,ys) := f acc.1 x
  (s,acc.2 ++ ys)

theorem iteration (f : σ → α → σ × List β) (s : σ) (init : List β) (xs : List α) :
    xs.foldl (append f) (s,init) = ((visit f s xs).1,init ++ (visit f s xs).2) := by
  induction xs generalizing s init with
  | nil => simp [visit]
  | cons x xs ih =>
    simp only [List.foldl_cons,append,visit]
    rw [ih]
    simp

-- A callback failure observes the prefix through the first failing job.
def untilError (f : σ → α → Except ε σ) (s : σ) : List α → Except ε σ
  | [] => .ok s
  | x::xs => match f s x with
    | .ok t => untilError f t xs
    | .error e => .error e

theorem halt (f : σ → α → Except ε σ) (s t : σ) (xs ys : List α)
    (x : α) (err : ε) (ok : untilError f s xs = .ok t) (bad : f t x = .error err) :
    untilError f s (xs ++ x::ys) = .error err := by
  induction xs generalizing s with
  | nil => simp [untilError] at ok; subst t; simp [untilError,bad]
  | cons z zs ih =>
    simp only [List.cons_append,untilError] at *
    split at ok <;> simp_all

-- The source gives digits positional weights. The native parser contract
-- accumulates by multiplying the prefix by ten before adding the next digit.
def magnitude : Bytes → Nat
  | [] => 0
  | c::cs => (c-48)*10^cs.length + magnitude cs

def readDigit (n c : Nat) := 10*n + (c-48)

theorem numeric (xs : Bytes) (n : Nat) :
    xs.foldl readDigit n = n*10^xs.length + magnitude xs := by
  induction xs generalizing n with
  | nil => simp [magnitude]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,magnitude,readDigit,Nat.pow_succ,Nat.add_mul,
      Nat.mul_comm 10 n,Nat.mul_assoc,Nat.mul_comm 10 (10^xs.length),Nat.add_assoc]

inductive Request where
  | format (x a b : Bytes)
  | collect (xs : List Bytes) (k : Bytes)
  | integer (ds : Bytes)

inductive Output where
  | text (data : Bytes)
  | slice (rows : List Nat)
  | big (n : Nat)

def source (showInt : Nat → Bytes) : Request → Output
  | .format x a b => .text (a ++ showInt (magnitude x) ++ b)
  | .collect xs k => .slice (xs.map (fun x => magnitude x * magnitude k))
  | .integer ds => .big (magnitude ds)

def formatWrites (showInt : Nat → Bytes) (n : Nat) (a b : Bytes) :=
  [a,showInt n,b].foldl (· ++ ·) []

theorem formatted (showInt n a b) : formatWrites showInt n a b = a ++ showInt n ++ b := by
  simp [formatWrites]

def native (showInt : Nat → Bytes) : Request → Output
  | .format x a b =>
    .text (formatWrites showInt (x.foldl readDigit 0) a b)
  | .collect xs k =>
    let factor := k.foldl readDigit 0
    let run := fun (_ : Unit) x => ((),[x.foldl readDigit 0 * factor])
    .slice (xs.foldl (append run) ((),[])).2
  | .integer ds => .big (ds.foldl readDigit 0)

theorem agrees (showInt : Nat → Bytes) (q : Request) : native showInt q = source showInt q := by
  cases q with
  | integer ds => simp [native,source,numeric]
  | format x a b => simp [native,source,numeric,formatted]
  | collect xs k =>
    simp only [native,source,iteration,List.nil_append]
    congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [visit,List.map_cons,List.singleton_append,ih]; simp [numeric]

end ThorServices
