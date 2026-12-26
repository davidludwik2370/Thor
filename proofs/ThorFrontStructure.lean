import ThorFrontInfer

/- A field selected through "using" denotes a storage path. Returning the
   right type from the wrong path is not a valid resolution. -/
namespace ThorFrontStructure
open ThorFrontInfer

structure Member where
  name : String
  ty : Ty
  promoted : Bool
  deriving Repr, DecidableEq

structure Layout where
  params : List String
  fields : List Member
  deriving Repr, DecidableEq

abbrev Table := List (String × Layout)

def arguments : List String → List Ty → Option Ty
  | [],[] => some .endArgs
  | n::ns,v::vs => do return .arg n v (← arguments ns vs)
  | _,_ => none

def unpack : List String → Ty → Option Bindings
  | [],.endArgs => some []
  | n::ns,.arg label v tail => do
    guard (n == label)
    return (n,v) :: (← unpack ns tail)
  | _,_ => none

theorem roundTrip {names values args} (ok : arguments names values = some args) :
    names.length = values.length ∧ unpack names args = some (names.zip values) := by
  induction names generalizing values args with
  | nil => cases values <;> simp [arguments] at ok; subst args; exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      simp [arguments,Option.bind_eq_some_iff] at ok
      obtain ⟨tail,h,rfl⟩ := ok
      obtain ⟨len,u⟩ := ih h
      simp [len,unpack,u,guard]

def receiver : Ty → Option (String × Ty)
  | .wrap "^" t | .nominal _ t => receiver t
  | .atom site false => some (site,.endArgs)
  | .record site args => some (site,args)
  | _ => none

def specialize (bs : Bindings) (f : Member) : Option Member := do
  return {f with ty := ← substitute bs f.ty}

def fields (table : Table) (ty : Ty) : Option (List Member) := do
  let (site,args) ← receiver ty
  let layout ← table.lookup site
  let bs ← unpack layout.params args
  layout.fields.mapM (specialize bs)

theorem instantiated {table ty fs} (h : fields table ty = some fs) :
    ∃ site args layout bs, receiver ty = some (site,args) ∧
      table.lookup site = some layout ∧ unpack layout.params args = some bs ∧
      layout.fields.mapM (specialize bs) = some fs := by
  simpa [fields,Option.bind_eq_some_iff] using h

structure Hit where
  path : List String
  ty : Ty
  deriving Repr, DecidableEq

def prepend (field : Member) (r : Hit) : Hit := {r with path := field.name :: r.path}

-- Collect candidates on each sibling independently. An inconclusive
-- subtree invalidates the search. It cannot establish uniqueness elsewhere.
def paths (table : Table) (name : String) : Nat → Ty → Option (List Hit)
  | 0,_ => none
  | fuel+1,ty => do
    guard (name != "_")
    let fs ← fields table ty
    if let some f := fs.find? (·.name == name) then return [⟨[name],f.ty⟩]
    let groups ← (fs.filter Member.promoted).mapM fun f => do
      let hits ← paths table name fuel f.ty
      return hits.map (prepend f)
    return groups.flatten

inductive Route (table : Table) (name : String) : Ty → Hit → Prop where
  | direct : fields table ty = some fs → fs.find? (·.name == name) = some f →
      Route table name ty ⟨[name],f.ty⟩
  | via : fields table ty = some fs → fs.find? (·.name == name) = none →
      f ∈ fs → f.promoted → Route table name f.ty hit →
      Route table name ty (prepend f hit)

private theorem image {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; simp
  | cons a rest ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,vs,m,rfl⟩ := ok
    obtain ⟨one,two⟩ := ih m
    constructor
    · intro x hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨v,by simp,h⟩
      obtain ⟨y,inYs,g⟩ := one x later
      exact ⟨y,.tail _ inYs,g⟩
    · intro y hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨a,by simp,h⟩
      obtain ⟨x,inXs,g⟩ := two y later
      exact ⟨x,.tail _ inXs,g⟩

theorem routes {table name n ty hits} (ok : paths table name n ty = some hits) (hit) :
    hit ∈ hits ↔ Route table name ty hit := by
  induction n generalizing ty hits hit with
  | zero => contradiction
  | succ n ih =>
    simp only [paths,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,fs,read,h⟩ := ok
    split at h
    · rename_i f found
      cases h
      constructor
      · intro m; cases List.mem_singleton.mp m; exact .direct read found
      · intro r
        cases r with
        | direct a b =>
          rw [read] at a; cases a
          rw [found] at b; cases b; simp
        | via a b _ _ _ => rw [read] at a; cases a; rw [found] at b; contradiction
    · rename_i impossible
      have absent : fs.find? (·.name == name) = none := by
        cases e : fs.find? (·.name == name) with
        | none => rfl
        | some v => exact False.elim (impossible v e)
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨groups,all,eq⟩ := h
      cases eq
      constructor
      · intro m
        obtain ⟨g,mem,inG⟩ := List.mem_flatten.mp m
        obtain ⟨f,kept,p⟩ := (image all).2 g mem
        simp [Option.bind_eq_some_iff] at p
        obtain ⟨xs,got,rfl⟩ := p
        obtain ⟨inner,here,rfl⟩ := List.mem_map.mp inG
        exact .via read absent (List.mem_filter.mp kept).1 (List.mem_filter.mp kept).2
          ((ih got _).mp here)
      · intro r
        cases r with
        | direct a b => rw [read] at a; cases a; rw [absent] at b; contradiction
        | via a _ mem flag inner =>
          rw [read] at a; cases a
          obtain ⟨g,inGroups,p⟩ := (image all).1 _ (List.mem_filter.mpr ⟨mem,flag⟩)
          simp [Option.bind_eq_some_iff] at p
          obtain ⟨xs,got,rfl⟩ := p
          exact List.mem_flatten.mpr ⟨_,inGroups,List.mem_map.mpr ⟨_,(ih got _).mpr inner,rfl⟩⟩

def select (table : Table) (ty : Ty) (name : String) : Option Hit := do
  let [hit] ← paths table name (table.length+1) ty | none
  return hit

theorem unique {t ty name r} (ok : select t ty name = some r) :
    Route t name ty r ∧ ∀ other, Route t name ty other → other = r := by
  simp only [select,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rs,h,m⟩ := ok
  split at m
  · cases m
    exact ⟨(routes h _).mp (by simp),fun _ p => List.mem_singleton.mp ((routes h _).mpr p)⟩
  · contradiction

-- Explicit record conversions require the same ordered fields,
-- including promotion and the types after generic substitution.
def sameLayout (table : Table) (src dst : Ty) : Bool :=
  match fields table src,fields table dst with
  | some a,some b => decide (a = b)
  | _,_ => false

theorem compatible {table src dst} (ok : sameLayout table src dst = true) :
    ∃ fs, fields table src = some fs ∧ fields table dst = some fs := by
  unfold sameLayout at ok
  split at ok
  · rename_i a b left right
    have eq : a = b := of_decide_eq_true ok
    exact ⟨a,left,eq.symm ▸ right⟩
  · contradiction

def component : Char → Option Nat
  | 'x' | 'r' => some 0
  | 'y' | 'g' => some 1
  | 'z' | 'b' => some 2
  | 'w' | 'a' => some 3
  | _ => none

def swizzle (n : Nat) (is : List Nat) (t : Ty) : Option Ty := do
  guard (!is.isEmpty && is.all (· < n))
  return if is.length = 1 then t else .wrap ("[" ++ toString is.length ++ "]") t

theorem components {n is t result} (ok : swizzle n is t = some result) :
    is ≠ [] ∧ (∀ i ∈ is, i < n) ∧
    result = (if is.length = 1 then t else .wrap ("[" ++ toString is.length ++ "]") t) := by
  simp [swizzle,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2.symm⟩

end ThorFrontStructure
