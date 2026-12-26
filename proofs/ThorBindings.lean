import VetCompose

/- Independently resolve every body identifier of the small checked-fn
   fragment. Both ends of each edge are offsets into the *same* file.
   Parameters inside callback types are not declarations in the caller.
   The substitution, callback and effect checks still belong to VetCompose. -/
namespace ThorBindings
open VetFn

abbrev Word := List Nat
abbrev Token := Word × Nat
abbrev Tokens := List Token
abbrev Uses := List (Nat × Nat)

def word (s : String) := s.toList.map Char.toNat
def letter (n : Nat) := (65 <= n && n <= 90) || (97 <= n && n <= 122)
def part (n : Nat) := letter n || (48 <= n && n <= 57) || n == 95

def flush (w : Word) (pos : Nat) (ts : Tokens) : Tokens :=
  if w.isEmpty then ts else (w.reverse,pos - w.length)::ts

def lex : List Nat → Nat → Word → Tokens → Tokens
  | [], pos, w, ts => (flush w pos ts).reverse
  | n::ns, pos, w, ts =>
    if part n then lex ns (pos+1) (n::w) ts else
    let out := flush w pos ts
    let skip := n == 32 || n == 9 || n == 10 || n == 13
    lex ns (pos+1) [] (if skip then out else ([n],pos)::out)

-- Locate NAME :: fn at the graph key's exact source position.
def locate (pos : Nat) : Tokens → Option (Token × Tokens)
  | name::ts => do
    if let ([58],_)::([58],_)::(f,i)::([40],_)::tail := ts then
      if i == pos && f == word "fn" then return (name,tail)
    locate pos ts
  | [] => none

-- Scan the outer parameter list, skipping nested callback signatures.
-- A type parameter's declaration starts at the dollar sign.
def params : Tokens → Nat → Bool → Tokens → Option (Tokens × Tokens)
  | [], _, _, _ => none
  | (t,i)::ts, d, expectName, env => do
    if t == [41] then
      if d == 0 then return (env,ts)
      return ← params ts (d-1) false env
    if t == [40] then return ← params ts (d+1) false env
    if d != 0 then return ← params ts d false env
    if t == [44] then return ← params ts 0 true env
    if t == [36] then
      let (name,_)::_ := ts | none
      guard (env.lookup name).isNone
      return ← params ts 0 false ((name,i)::env)
    if expectName then
      guard (env.lookup t).isNone
      return ← params ts 0 false ((t,i)::env)
    params ts 0 false env

def declares : Tokens → Bool
  | ([58],_)::(op,_)::_ | ([126],_)::([58],_)::(op,_)::_ => op == [61] || op == [62]
  | _ => false

def reserved (t : Word) : Bool :=
  ["if","else","return","defer","len","delete","make","int","u8","append","dynamic","string"].any (word · == t)

def body : Tokens → Tokens → List Tokens → Uses → Option (Nat × Uses)
  | [], _, _, _ => none
  | (t,i)::ts, env, stack, acc => do
    if t == word "for" then
      let (idx,j)::(op,_)::([48],_)::([46],_)::([46],_)::([60],_)::
        (name,_)::([40],_)::(xs,pos)::([41],_)::([123],_)::rest := ts | none
      guard (op == word "in" && (env.lookup idx).isNone)
      guard (name == word "len")
      let decl ← env.lookup xs
      return ← body rest ((idx,j)::env) (env::stack) ((pos,decl)::acc)
    if t == [123] then return ← body ts env (env::stack) acc
    if t == [125] then
      match stack with
      | [] => return (i+1,acc.reverse)
      | parent::rest => return ← body ts parent rest acc
    let c::_ := t | none
    if !letter c || reserved t then return ← body ts env stack acc
    if declares ts then
      guard (env.lookup t).isNone
      return ← body ts ((t,i)::env) stack acc
    let target ← env.lookup t
    body ts env stack ((i,target)::acc)

structure Record where
  start : Nat
  stop : Nat
  uses : Uses

def resolve (ts globals : Tokens) (pos : Nat) : Option (Nat × Uses) := do
  let (_,args) ← locate pos ts
  let (env,rest) ← params args 0 true globals
  let _::stmts := rest.dropWhile (·.1 != [123]) | none
  if let ([45],_)::([62],_)::([40],_)::(x,i)::([58],_)::_ := rest then
    guard (env.lookup x).isNone
    return ← body stmts ((x,i)::env) [] []
  body stmts env [] []

def declarations (ts : Tokens) (records : List Record) : Option Tokens :=
  records.mapM fun r => do pure (← locate r.start ts).1

def checks (raw : List Nat) (graph : List Entry) (records : List Record) : Bool :=
  let ts := lex raw 0 [] []
  match declarations ts records with
  | none => false
  | some globals =>
    graph.all (fun e => records.any (·.start == e.key.declaration)) &&
    records.all (fun r => graph.any (·.key.declaration == r.start) &&
      resolve ts globals r.start == some (r.stop,r.uses))

def Resolved (raw : List Nat) (graph : List Entry) (records : List Record) : Prop :=
  let ts := lex raw 0 [] []
  ∃ globals, declarations ts records = some globals ∧
    ∀ e ∈ graph, ∃ r ∈ records, r.start = e.key.declaration ∧
      resolve ts globals e.key.declaration = some (r.stop,r.uses)

theorem complete {raw graph records} (ok : checks raw graph records = true) :
    Resolved raw graph records := by
  unfold checks at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i globals h
    refine ⟨globals,h,?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
    intro e he
    obtain ⟨r,hr,equal⟩ := ok.1 e he
    exact ⟨r,hr,equal,equal ▸ (ok.2 r hr).2⟩

end ThorBindings
