import ThorParsedChecks

/- A mutable route to the original allocation and a protected view of the
   same allocation have different permissions. Use the binding on the
   access path, never the owner slot alone, to identify a frozen view. -/
namespace ThorParsedPermission
open ThorParsedChecks
open ThorSemanticSites
open ThorSemanticProgram (Diagnostic)
open ThorFrontProject (Project resolve)
open ThorFrontCatalog (Catalog)
open ThorFrontResolve (edge ids)
open ThorSemanticEffects (resolved)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Decision where
  | allow
  | unknown
  | reject (reason : Diagnostic)
  deriving DecidableEq, Repr

def direct (c : Catalog) (p : Project) (f : Nat) (u : File) (i : Nat) : Decision :=
  match resolve c p (f,i) with
  | none => if kind u i == "Ident" && name u i == "_" then .allow else .unknown
  | some (j,d,x) =>
    match sheet c p j with
    | none => .unknown
    | some v =>
      if locked v d then .reject (.permission,⟨location f u i,location j v x,.frozen⟩)
      else .allow

theorem frozen {c p f u i j d x v}
    (found : resolve c p (f,i) = some (j,d,x)) (fromFile : sheet c p j = some v)
    (lock : locked v d = true) :
    direct c p f u i = .reject (.permission,⟨location f u i,location j v x,.frozen⟩) := by
  simp [direct,found,fromFile,lock]

theorem free {c p f u i j d x} (ok : direct c p f u i = .allow)
    (found : resolve c p (f,i) = some (j,d,x)) :
    ∃ v, sheet c p j = some v ∧ locked v d = false := by
  simp only [direct,found] at ok
  cases h : sheet c p j <;> simp [h] at ok
  exact ⟨_,rfl,ok⟩

-- Traverse only slice operations. A fixed-array copy, a pointer
-- dereference and a dynamic-array index have different rules.
def base (u : File) : Nat → Nat → Option Nat
  | 0,_ => none
  | n+1,i => if kind u i == "Slice" then edge u.l i "expr" >>= base u n
    else if kind u i == "Ident" then some i else none

def isSlice (u : File) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,i => Id.run do
    if kind u i == "Slice" then return (edge u.l i "expr").any (isSlice u n)
    if kind u i == "Compound" then return (edge u.l i "type").any (ThorSemanticEffects.sliceType u)
    if kind u i == "Call" then
      let some callee := edge u.l i "callee" | return false
      let some (ty::_) := group u i "args" | return false
      return builtin u callee "make" && ThorSemanticEffects.sliceType u ty
    if kind u i != "Ident" then return false
    let some (d,x) := target u i | return false
    if let some ty := edge u.l d "type" then return ThorSemanticEffects.sliceType u ty
    let vs := (group u d "values").getD []
    let xs := ids u.l d
    if vs.length != xs.length then return false
    return vs[xs.idxOf x]?.any (isSlice u n)

def flat (u : File) (i : Nat) :=
  (kind u i == "Slice" || kind u i == "Ident") &&
    ((resolved u i).isSome || isSlice u (u.w.length+1) i)

def route (f : Nat) (u : File) (i : Nat) : Decision := Id.run do
  if !(flat u i) then return .unknown
  let some b := base u (u.w.length+1) i | return .unknown
  let some (d,x) := target u b | return .unknown
  if locked u d then return .reject (.permission,⟨location f u b, location f u x,.frozen⟩)
  return .allow

theorem restricted {u i b d x} (storage : flat u i)
    (root : base u (u.w.length+1) i = some b)
    (binder : target u b = some (d,x)) (lock : locked u d = true) (f) :
    route f u i = .reject (.permission,⟨location f u b,location f u x,.frozen⟩) := by
  simp [route,storage,root,binder,lock]

theorem original {u i b d x} (storage : flat u i)
    (root : base u (u.w.length+1) i = some b)
    (binder : target u b = some (d,x)) (writable : locked u d = false) (f) :
    route f u i = .allow := by simp [route,storage,root,binder,writable]

-- Fixed scalar arrays copy their elements. Follow a copy only to
-- establish its type. The write permission belongs to the destination
-- binder, never the initializer's binder. A slice has no length edge.
def fixedType (u : File) (i : Nat) : Bool :=
  kind u i == "ArrayType" &&
  (edge u.l i "len").any (fun n => kind u n == "Literal" && op u n == "integer") &&
  (edge u.l i "elem").any (fun e => builtin u e "int" || builtin u e "bool")

def fixedValue (u : File) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,i => Id.run do
    if kind u i == "Compound" then return (edge u.l i "type").any (fixedType u)
    if kind u i == "Paren" then return (edge u.l i "expr").any (fixedValue u n)
    if kind u i != "Ident" then return false
    let some (d,x) := target u i | return false
    if kind u d != "Declaration" then return false
    if let some ty := edge u.l d "type" then return fixedType u ty
    let xs := ids u.l d
    let vs := (group u d "values").getD []
    if xs.length != vs.length then return false
    return vs[xs.idxOf x]?.any (fixedValue u n)

def indexed (f : Nat) (u : File) (i : Nat) : Decision := Id.run do
  if kind u i != "Ident" || !fixedValue u (u.w.length+1) i then return route f u i
  let some (d,x) := target u i | return .unknown
  if locked u d then return .reject (.permission,⟨location f u i,location f u x,.frozen⟩)
  return .allow

theorem arrayWrite {u i d x} (ident : kind u i = "Ident")
    (fixed : fixedValue u (u.w.length+1) i) (binder : target u i = some (d,x)) (f) :
    indexed f u i = if locked u d then
      .reject (.permission,⟨location f u i,location f u x,.frozen⟩) else .allow := by
  cases h : locked u d <;> simp [indexed,ident,fixed,binder,h]

theorem otherIndex {u i} (other : fixedValue u (u.w.length+1) i = false) (f) :
    indexed f u i = route f u i := by simp [indexed,other]

def destination (c p f) (u : File) (i : Nat) :=
  if ["Ident","Selector"].contains (kind u i) then direct c p f u i
  else if kind u i == "Index" then
    ((edge u.l i "expr").map (indexed f u)).getD .unknown
  else .unknown

def destinations (c p f) (u : File) (i : Nat) :=
  match group u i "lhs" with
  | some (x::xs) => (x::xs).map (destination c p f u)
  | _ => [.unknown]

theorem everyWrite {c p f u i xs j} (lhs : group u i "lhs" = some xs)
    (inLhs : j ∈ xs) : destination c p f u j ∈ destinations c p f u i := by
  cases xs with
  | nil => contradiction
  | cons a as => rw [destinations,lhs]; exact List.mem_map_of_mem inLhs

def pair (f : Nat) (u : File) (xs vs : List Nat) : List Decision := Id.run do
  if vs.length != xs.length then return if vs.any (fun i => flat u i) then [.unknown] else []
  return (xs.zip vs).filterMap fun (x,i) =>
    if name u x != "_" && flat u i then some (route f u i) else none

def aliases (f : Nat) (u : File) (d : Nat) : List Decision :=
  if locked u d then [] else pair f u (ids u.l d) ((group u d "values").getD [])

def replaceAt (f : Nat) (u : File) (d : Nat) : List Decision :=
  if op u d == "=" then pair f u ((group u d "lhs").getD []) ((group u d "rhs").getD []) else []

theorem alias {f u d vs x i} (writable : locked u d = false)
    (rhs : group u d "values" = some vs) (len : vs.length = (ids u.l d).length)
    (slot : (x,i) ∈ (ids u.l d).zip vs) (named : name u x ≠ "_")
    (storage : flat u i) : route f u i ∈ aliases f u d := by
  simp only [aliases,pair,Option.getD_some,writable,rhs,len,bne_self_eq_false,Bool.false_eq_true,
    ↓reduceIte,Id.run,pure]
  exact List.mem_filterMap.mpr ⟨_,slot,by simp [named,storage]⟩
end ThorParsedPermission
