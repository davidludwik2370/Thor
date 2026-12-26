import P3GeneralIteration

/- Extensional algebra for a live table. K is a resolved key identity.
   Keep it separate from the value placed in a bucket. Equal string
   keys can refer to different backing stores. The native comparison
   and bucket rules decide which representative is retained. A type
   with nonreflexive equality requires the native lookup judgment. -/
namespace Production.Standard.General.Table
open PartC Control
set_option autoImplicit false
variable {K V : Type}

abbrev Content (K V : Type) := K → Option V
def empty : Content K V := fun _ => none

section updates
variable [DecidableEq K]
def write (a : Content K V) (key : K) (v : Option V) : Content K V :=
  fun k => if k = key then v else a k

def includeKey (a : Content K V) (key : K) (v : V) : Content K V :=
  write a key ((a key).or (some v))

def fill (a : Content K V) (rows : List (K × V)) : Content K V :=
  rows.foldl (fun c row => write c row.1 (some row.2)) a

theorem last (a : Content K V) (xs : List (K × V)) (k : K) (v : V) :
    fill a (xs ++ [(k,v)]) k = some v := by
  simp [fill,List.foldl_append,write]

theorem repeated (a : Content K V) (key : K) (v : V) (old) (existsKey : a key = some old) :
    includeKey a key v = a := by
  funext k
  by_cases eq : k = key <;> simp [includeKey,write,eq,existsKey]

theorem elsewhere (a : Content K V) (k other : K) (v : Option V) (distinct : k ≠ other) :
    write a k v other = a other := by simp [write,Ne.symm distinct]
end updates

def Enumerates (a : Content K V) (order : List K) : Prop :=
  order.Nodup ∧ ∀ x, x ∈ order ↔ (a x).isSome

theorem arbitrary {a : Content K V} {xs ys} (h : Enumerates a xs) (permutation : xs.Perm ys) :
    Enumerates a ys := ⟨permutation.nodup_iff.mp h.1,fun x => permutation.mem_iff.symm.trans (h.2 x)⟩

inductive Op where
  | union | intersection | difference | symmetric
  deriving DecidableEq

def contains : Op → Bool → Bool → Bool
  | .union,x,y => x || y
  | .intersection,x,y => x && y
  | .difference,x,y => x && !y
  | .symmetric,x,y => x != y

def sameKeys (a b : Content K V) := ∀ k, (a k).isSome = (b k).isSome

-- Use input snapshots for both operands even when updating in place.
-- The result may not conjure a fresh representative of an existing key.
def Combine (op : Op) (x y z : Content K V) : Prop := ∀ k,
  (z k).isSome = contains op (x k).isSome (y k).isSome ∧
  ∀ v, z k = some v → x k = some v ∨ y k = some v

theorem self (op) {x z : Content K V} (h : Combine op x x z) :
    z = if op = .difference ∨ op = .symmetric then empty else x := by
  funext k
  obtain ⟨test,borrow⟩ := h k
  cases final : z k with
  | none =>
    cases op <;> cases old : x k <;> simp [final,old,empty,contains] at test ⊢
  | some v =>
    have old := or_self_iff.mp (borrow v final)
    cases op <;> simp [final,old,contains] at test ⊢

-- Interpret a table at the header's original allocation generation.
-- This is a logical projection of storage. Only heap actions below may
-- observe the bytes during execution.
abbrev Tables (K V : Type) := Ref → Option (Content K V)

def changed (s : Tables K V) (base : Ref) (value : Option (Content K V)) : Tables K V :=
  fun r => if r = base then value else s r

theorem aliases (s : Tables K V) (x y : Window) (same : x.base = y.base) (v) :
    changed s x.base v y.base = v := by simp [changed,same]

theorem independent (s : Tables K V) (x result : Window)
    (different : ¬sameAllocation result.base x.base) (v) :
    changed s result.base v x.base = s x.base := by
  have diff : x.base ≠ result.base := by
    intro eq
    apply different
    rw [eq]
    simp [sameAllocation]
  simp [changed,diff]

def lookup {α : Type} (site : Site) (name : String) (header : Option Window)
    (absent : Term α) (inspect : Value → Term α) : Term α :=
  match header with
  | none => absent
  | some table => .action (.load site table 0 table.size name inspect)

theorem accesses {α : Type} (site : Site) (name) (table : Window)
    (absent : Term α) (inspect) :
    lookup site name (some table) absent inspect = .action (.load site table 0 table.size name inspect) ∧
    lookup site name none absent inspect = absent := ⟨rfl,rfl⟩

def destroy {α : Type} (site : Site) : Option Window → Term α
  | none => skip
  | some table => .action (.release site table skip)

theorem shallow {α : Type} (site : Site) (table : Window) :
    destroy (α := α) site (some table) = .action (.release site table skip) := rfl

end Production.Standard.General.Table
