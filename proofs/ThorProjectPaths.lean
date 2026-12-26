import Std

/- Logical component paths. A volume root is the empty stack. Physical
   aliases and platform spelling are normalized at the snapshot boundary. -/
namespace ThorProjectPaths
abbrev Dir := List String
abbrev Roots := List (String × Dir)

inductive Step where
  | here | up | down (part : String)
  deriving DecidableEq

structure Address where
  collection : Option String := none
  parts : List Step
  deriving DecidableEq

def walk : Dir → List Step → Option Dir
  | xs,[] => some xs
  | xs,.here::ys => walk xs ys
  | xs,.down n::ys => walk (xs ++ [n]) ys
  | [],.up::_ => none
  | x::xs,.up::ys => walk (x::xs).dropLast ys

def stack : Dir → List Step → Option Dir
  | xs,[] => some xs
  | xs,.here::ys => stack xs ys
  | xs,.down n::ys => stack (n::xs) ys
  | [],.up::_ => none
  | _::xs,.up::ys => stack xs ys

theorem normalization (xs ys) :
    (stack xs ys).map List.reverse = walk xs.reverse ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | here => exact ih xs
    | down n => simpa [stack,walk] using ih (n::xs)
    | up =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        have step (p : Dir) : walk (p ++ [x]) (.up::ys) = walk p ys := by
          cases p with
          | nil => rfl
          | cons y p =>
            rw [List.cons_append,walk,← List.cons_append,List.dropLast_concat]
        simpa only [stack,List.reverse_cons,step] using ih xs

def base (roots : Roots) (here : Dir) (a : Address) :=
  match a.collection with
  | some c => roots.lookup c
  | none => some here

def locate (roots here a) := (base roots here a).bind (walk · a.parts)
def resolve (roots here a) := (base roots here a).bind fun d =>
  (stack d.reverse a.parts).map List.reverse

theorem relative (r d a) : resolve r d a = locate r d a := by
  simp [resolve,locate,normalization]

theorem unknown {r : Roots} {n} (absent : r.lookup n = none) (d p) :
    resolve r d ⟨some n,p⟩ = none := by simp [resolve,base,absent]

inductive Opened where
  | qualified | names (xs : List String) | wildcard
  deriving DecidableEq

structure Import where
  address : Address
  alias : Option String := none
  opened : Opened := .qualified
  deriving DecidableEq

structure Edge where
  dest : Dir
  qualifier : Option String
  opened : Opened
  deriving DecidableEq

def edge (i : Import) (p : Dir) : Option Edge := do
  guard (!p.isEmpty)
  guard (i.opened != .wildcard || i.alias.isNone)
  let n ← i.alias <|> p.getLast?
  return ⟨p,if n == "_" then none else some n,i.opened⟩

def direct (r d) (i : Import) := (locate r d i.address).bind (edge i)
def qualify (r d) (i : Import) := (resolve r d i.address).bind (edge i)

theorem destination (r d) : qualify r d = direct r d := by
  funext i
  simp [qualify,direct,relative]

theorem same_target {r d i e} (ok : qualify r d i = some e) :
    locate r d i.address = some e.dest ∧ e.opened = i.opened := by
  rw [destination] at ok
  simp [direct,edge,Option.bind_eq_some_iff] at ok
  obtain ⟨p,h,_,_,_,_,rfl⟩ := ok
  exact ⟨h,rfl⟩

end ThorProjectPaths
