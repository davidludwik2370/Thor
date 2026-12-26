/- A deliberately small reader for whole native decision functions. Its
   input is source text, never a table supplied by the generator. Reject
   unconsumed lines and unknown statements. Whitespace and punctuation
   here are those of the installed files, not a general Odin/Rust lexer. -/
namespace ThorC15Read

def linesAux : List Char → List Char → List String
  | [], [] => []
  | [], cs => [String.ofList cs.reverse]
  | '\n'::xs, cs => String.ofList cs.reverse :: linesAux xs []
  | c::xs, cs => linesAux xs (c::cs)

def lines (src : String) := linesAux src.toList []

def eat : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _::_, [] => none
  | x::xs, y::ys => if x == y then eat xs ys else none

def strip (before after s : String) : Option String := do
  let tail ← eat before.toList s.toList
  let core ← eat after.toList.reverse tail.reverse
  return String.ofList core.reverse

def separate (delim : Char) : List Char → List Char → List String
  | [], cs => [String.ofList cs.reverse]
  | c::xs, cs => if c == delim then String.ofList cs.reverse :: separate delim xs []
    else separate delim xs (c::cs)

def labelList (s : String) : Option (List String) := do
  let labels ← strip "\tcase ." ":" s
  let head::tail := separate ',' labels.toList [] | none
  let result := head :: (← tail.mapM (strip " ." ""))
  guard (result.all fun x => x != "")
  return result

abbrev Arms (α : Type) := List (List String × α)

def switchBody {α : Type} (step : List String → Option (α × List String)) :
    Nat → List String → Option (Arms α × List String)
  | _, "\t}"::rest => some ([],rest)
  | n+1, line::tail => do
    let names ← labelList line
    let (branch,more) ← step tail
    let (arms,last) ← switchBody step n more
    return ((names,branch)::arms,last)
  | _,_ => none

def branch {α : Type} (arms : Arms α) (k : String) :=
  (arms.find? fun a => a.1.contains k).map Prod.snd

-- The discriminator is evaluated before the arms. End-of-input is
-- distinct from reaching an explicit default branch.
inductive Pick {α : Type} (k : String) : Arms α → Option α → Prop where
  | miss : Pick k [] none
  | found {ks a rest} (hit : k ∈ ks) : Pick k ((ks,a)::rest) (some a)
  | later {ks a rest r} (skip : k ∉ ks) (tail : Pick k rest r) : Pick k ((ks,a)::rest) r

theorem first {α : Type} (k : String) (arms : Arms α) (o : Option α) :
    branch arms k = o ↔ Pick k arms o := by
  constructor
  · intro h
    subst o
    induction arms with
    | nil => exact .miss
    | cons a rest ih =>
      rcases a with ⟨ks,a⟩
      by_cases hit : k ∈ ks
      · simp [branch,hit]; exact .found hit
      · simpa [branch,hit] using Pick.later (a := a) hit ih
  · intro h
    induction h with
    | miss => rfl
    | found hit => simp [branch,hit]
    | later skip _ ih => simpa [branch,skip] using ih

end ThorC15Read
