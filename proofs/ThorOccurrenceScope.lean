import ThorOccurrenceRoles

/- B1. Nesting is determined by parents, not by the numeric containment
   of source spans. Preserve lexical declarations that introduce no
   usable name, as well as all the name slots of a grouped declaration. -/
namespace ThorOccurrenceScope
open ThorIndexFrontend ThorFrontRoles ThorFrontResolve
open ThorOccurrenceRoles (Event events atSite)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ancestor {w : Wire} {o i k : Nat} :
    o ∈ ancestors w k i ↔ descends w o k i = true := by
  induction k generalizing i with
  | zero => simp [ancestors,descends]
  | succ n ih =>
    rw [ancestors,descends]
    split <;> simp [ih] <;> grind

theorem lineage {w : Wire} (order : Ordered w) {i : Nat} (hi : i < w.length) (j) :
    j ∈ ancestors w w.length i ↔ Below w j i := by
  rw [ancestor]
  exact ⟨sound,fun h => complete order h hi⟩

theorem earlier {w : Wire} (order : Ordered w) {i j} (h : Below w j i) : j < i := by
  induction h with
  | direct h => exact order _ _ h
  | trans h _ ih => exact Nat.lt_trans ih (order _ _ h)

theorem unique {w : Wire} (order : Ordered w) (k i : Nat) :
    (ancestors w k i).Nodup := by
  induction k generalizing i with
  | zero => simp [ancestors]
  | succ k ih =>
    rw [ancestors]
    split
    · simp
    · rename_i p _
      exact List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (earlier order
        (sound (ancestor.mp m))),ih p⟩

def childIds (w : Wire) (i : Nat) :=
  (List.range w.length).filter fun j => w[j]?.bind Row.parent == some i

theorem children {w i j} : j ∈ childIds w i ↔ Parent w j i := by
  simp [childIds,Parent]
  intro h
  apply Classical.byContradiction; intro h'
  simp [List.getElem?_eq_none (Nat.le_of_not_lt h')] at h

-- Containers include anonymous procedures. Import, field, pattern and
-- type parameter declarations are independent of the filtering of
-- named bindings by the resolver.
def introduces (k : String) :=
  ["Declaration","Field","PolyType","Range","TypeSwitch","Import","ForeignImport",
   "Using","Package","ForeignBlock","Procedure","ComprehensionBody"].contains k

-- An enum member has no Declaration node. A plain member and a
-- member with a value have distinct row kinds. Exclude a base type.
def declares (w : Wire) (r : Row) :=
  introduces r.kind || (r.parent.bind (fun i => w[i]?)).any fun owner =>
    owner.kind == "EnumType" && (owner.wire.groups.lookup "members").any (·.contains r.span)

def container (w : Wire) (i : Nat) :=
  w[i]?.any (declares w)

def ancestry (w : Wire) (i : Nat) := (ancestors w w.length i).filter (container w)
def enclosing (w : Wire) (i : Nat) := (ancestry w i).head?

theorem containers {w : Wire} (order : Ordered w) {i : Nat} (hi : i < w.length) (j) :
    j ∈ ancestry w i ↔ Below w j i ∧ ∃ r, w[j]? = some r ∧ declares w r := by
  cases h : w[j]? <;> simp [ancestry,lineage order hi,container,h]

def declarationsAt (f w) := (events f w).filter fun e => declares w e.2.1

theorem declared {f w i r xs} :
    ((f,i),r,xs) ∈ declarationsAt f w ↔
    w[i]? = some r ∧ xs = ThorOccurrenceRoles.uses r ∧ declares w r := by
  simp [declarationsAt,atSite,and_assoc]

def owned (w : Wire) (o : Option Nat) (e : Event) :=
  (if container w e.1.2 then some e.1.2 else enclosing w e.1.2) == o

def body (f w o) := (events f w).filter (owned w o)

theorem partition {f w i r xs} (hit : ((f,i),r,xs) ∈ events f w) :
    ∃ o, ((f,i),r,xs) ∈ body f w o ∧
      ∀ j, ((f,i),r,xs) ∈ body f w j → j = o := by
  simp [body,hit,owned]

theorem origin {f w i r xs o} (order : Ordered w)
    (h : ((f,i),r,xs) ∈ body f w (some o)) :
    (o = i ∨ Below w o i) ∧ ∃ row, w[o]? = some row ∧ declares w row := by
  obtain ⟨hit,eq⟩ := List.mem_filter.mp h
  have atR := (atSite.mp hit).1
  have hi := (List.getElem?_eq_some_iff.mp atR).choose
  simp only [owned,beq_iff_eq] at eq
  split at eq
  · next yes =>
      cases eq
      exact ⟨.inl rfl,r,atR,by simpa [container,atR] using yes⟩
  · have m : o ∈ ancestry w i := List.mem_of_mem_head? (by simp [←eq,enclosing])
    obtain ⟨a,b⟩ := (containers order hi o).mp m
    exact ⟨.inr a,b⟩

end ThorOccurrenceScope
