import ThorInput

/- Origin judgments shared by resource rebasing and sparse SDK copies.
   The host supplies path components, root identities, declaration extents
   and content observations. Only the root may change. -/
namespace ThorOrigins
open ThorInput

abbrev Path := List String

def component (name : String) : Bool :=
  name != "" && name != "." && name != ".." &&
    name.toList.all (fun c => c != '/' && c != '\\' && c.toNat != 0)

def strip : Path → Path → Option Path
  | [], path => some path
  | _::_, [] => none
  | x::xs, y::ys => if x == y then strip xs ys else none

theorem suffix {root path rel} (ok : strip root path = some rel) :
    path = root ++ rel := by
  induction root generalizing path with
  | nil => simp [strip] at ok; exact ok
  | cons a rest ih =>
    cases path with
    | nil => contradiction
    | cons b bs =>
      simp only [strip] at ok
      split at ok
      · simp_all; exact ih ok
      · contradiction

structure Reference where
  operation : String
  root : Path
  absolute : Path
  deriving Repr

def corresponds (a b : Reference) : Bool :=
  match strip a.root a.absolute, strip b.root b.absolute with
  | some p, some q => a.operation == b.operation && p == q && !p.isEmpty && p.all component
  | _, _ => false

def Related (a b : Reference) : Prop :=
  a.operation = b.operation ∧ ∃ rel, rel ≠ [] ∧ (∀ x ∈ rel, component x = true) ∧
    a.absolute = a.root ++ rel ∧ b.absolute = b.root ++ rel

theorem rebase {a b} (ok : corresponds a b = true) : Related a b := by
  unfold corresponds at ok
  split at ok
  · rename_i p q hp hq
    simp [List.all_eq_true] at ok
    obtain ⟨⟨⟨eq,rfl⟩,hne⟩,valid⟩ := ok
    exact ⟨eq,p,hne,valid,suffix hp,suffix hq⟩
  · contradiction

-- Two imports selecting the same package member through the same
-- mapping must select the same member on the other side, and conversely.
theorem sdk_identity {a b c d} (ab : corresponds a b = true) (cd : corresponds c d = true)
    (src : a.root = c.root) (dst : b.root = d.root) :
    a.absolute = c.absolute ↔ b.absolute = d.absolute := by
  obtain ⟨_,p,_,_,ha,hb⟩ := rebase ab
  obtain ⟨_,q,_,_,hc,hd⟩ := rebase cd
  simp [ha,hb,hc,hd,src,dst]

def ordered : List Reference → List Reference → Bool
  | [], [] => true
  | a::xs,b::ys => corresponds a b && ordered xs ys
  | _,_ => false

inductive Linked : List Reference → List Reference → Prop where
  | nil : Linked [] []
  | cons {x y xs ys} : Related x y → Linked xs ys → Linked (x::xs) (y::ys)

theorem every_reference {xs ys} (ok : ordered xs ys = true) :
    Linked xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .nil | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [ordered, Bool.and_eq_true] at ok
      exact .cons (rebase ok.1) (ih ok.2)

-- A closed integer literal cannot name existing storage. Restrict this
-- production to one declaration, no attributes, no expressions or copies.
def items : List Bytes → Option (List Bytes)
  | [[125],[59]] => some []
  | ds::[44]::ts => (items ts).map (ds :: ·)
  | [ds,[125],[59]] => some [ds]
  | _ => none

def literal (src : Bytes) : Option (Bytes × Nat × List Bytes) := do
  let name::colon::gt::tail ← scan src 0 [] [] | none
  guard (identifier name.text && name.pos == 0 && colon.text == [58] && gt.text == [62]
    && gt.pos == colon.pos + 1)
  let rest ← pop [123] (← pop (word "int") (← pop [93] (← pop [91] tail)))
  return (name.text,gt.pos,← items (rest.map Token.text))

def staticImage (top : Bool) (src : Bytes) (pos : Nat) : Bytes :=
  word (if top then "@(rodata)\n" else "@(static, rodata)\n") ++
  src.take pos ++ [61] ++ src.drop (pos+1)

def promoted (top : Bool) (src dst : Bytes) : Bool :=
  match literal src with
  | some (_,pos,ds) => ds.all (fun d => !d.isEmpty && d.all digit) &&
      decide (staticImage top src pos = dst)
  | none => false

theorem promotion {top src dst} (ok : promoted top src dst = true) :
    ∃ name pos values, literal src = some (name,pos,values) ∧
      staticImage top src pos = dst ∧
      ∀ d ∈ values, d ≠ [] ∧ ∀ c ∈ d, digit c = true := by
  unfold promoted at ok
  split at ok
  · rename_i name pos values h
    simp [List.all_eq_true] at ok
    exact ⟨name,pos,values,h,ok.2,ok.1⟩
  · contradiction
end ThorOrigins
