/-
Lexical lookup for checked translation. Frames run from inside to outside.
An inner declaration is visible only once its initializer is complete.
The AST reader supplies lexical parents, import exports, selection and
declaration identities. Offsets on the two sides need not coincide.
-/
namespace ThorNames

structure Binding where
  spelling : String
  identity : String
  visible : Nat
  deriving DecidableEq

structure Use where
  name : String
  offset : Nat
  scopes : List (List Binding)

def candidates (name : String) (pos : Nat) (scope : List Binding) :=
  scope.filter fun b => b.spelling == name && b.visible ≤ pos

inductive Answer where
  | missing
  | ambiguous
  | found (key : String)
  deriving DecidableEq

def search (name : String) (pos : Nat) : List (List Binding) → Answer
  | [] => .missing
  | scope :: rest =>
    match candidates name pos scope with
    | [] => search name pos rest
    | [b] => .found b.identity
    | _ => .ambiguous

def resolve (use : Use) := search use.name use.offset use.scopes

theorem initializer (b : Binding) (outer : List (List Binding)) (i : Nat)
    (h : i < b.visible) :
    search b.spelling i ([b]::outer) = search b.spelling i outer := by
  simp [search,candidates,Nat.not_le.mpr h]

theorem shadow (b : Binding) (outer : List (List Binding)) (i : Nat)
    (h : b.visible ≤ i) :
    search b.spelling i ([b]::outer) = .found b.identity := by
  simp [search,candidates,h]

theorem ambiguity (name : String) (i : Nat) (scope : List Binding)
    (outer : List (List Binding)) (b c : Binding) (rest : List Binding)
    (h : candidates name i scope = b :: c :: rest) :
    search name i (scope::outer) = .ambiguous := by simp [search,h]

theorem fresh (b : Binding) (name : String) (pos : Nat) (scope : List Binding)
    (outer : List (List Binding)) (h : b.spelling ≠ name) :
    search name pos ((b::scope)::outer) = search name pos (scope::outer) := by
  simp [search,candidates,h]

def agrees (src dst : Use) : Bool :=
  match resolve src, resolve dst with
  | .found a, .found b => a == b
  | _, _ => false

def checks : List Use → List Use → Bool
  | [], [] => true
  | x::xs, y::ys => agrees x y && checks xs ys
  | _, _ => false

theorem resolved (x y : Use) (h : agrees x y = true) :
    ∃ key, resolve x = .found key ∧ resolve y = .found key := by
  unfold agrees at h
  split at h
  · simp_all
  · contradiction

theorem references (xs ys : List Use) (h : checks xs ys = true) :
    xs.map resolve = ys.map resolve ∧ ∀ a ∈ xs.map resolve, ∃ key, a = .found key := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [checks]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [checks, Bool.and_eq_true] at h
      obtain ⟨key, hx, hy⟩ := resolved x y h.1
      obtain ⟨eq, valid⟩ := ih ys h.2
      constructor
      · simp [hx,hy,eq]
      · intro a ha
        simp only [List.map_cons,List.mem_cons] at ha
        rcases ha with rfl | hm
        · exact ⟨key,hx⟩
        · exact valid _ hm

end ThorNames

namespace ThorNames

-- Equal source text may refer to a different provider after linking.
-- Look up the provider only for resolved occurrences. Unused declarations
-- elsewhere in either package may change, appear or disappear.
abbrev Providers := List (String × String)

def context (env : Providers) (u : Use) : Option (String × String) := do
  let .found id := resolve u | none
  let owner ← env.lookup id
  return (id,owner)

def nativeContext (a b : Providers) (xs ys : List Use) : Bool :=
  checks xs ys && (xs.map (context a)).all Option.isSome &&
    xs.map (context a) == ys.map (context b)

theorem unchanged {a b xs ys} (h : nativeContext a b xs ys) :
    xs.map (context a) = ys.map (context b) ∧
    ∀ u ∈ xs, ∃ id owner, resolve u = .found id ∧ a.lookup id = some owner ∧
      b.lookup id = some owner := by
  simp only [nativeContext,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  refine ⟨h.2,?_⟩
  intro u mem
  obtain ⟨id,res⟩ := (references xs ys h.1.1).2 _ (List.mem_map_of_mem mem)
  have valid := h.1.2 _ (List.mem_map_of_mem mem)
  have same : context a u ∈ ys.map (context b) := h.2 ▸ List.mem_map_of_mem mem
  cases ha : a.lookup id with
  | none => simp [context,res,ha] at valid
  | some owner =>
    refine ⟨id,owner,res,ha,?_⟩
    obtain ⟨v,_,eq⟩ := List.mem_map.mp same
    cases hv : resolve v <;> simp [context,hv,res,ha] at eq
    rename_i k
    cases hb : b.lookup k <;> simp [hb] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact hb

end ThorNames
