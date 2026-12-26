import PhaseTwo

/- Concrete visibility of edits, separate from the abstract memoizer.
   Epochs identify staging files, not cache keys. Committing to the
   wrong slot, writing to a retired epoch, and restarting without
   publication must never expose staged bytes. -/
namespace Production.Journal
open PartC
open ThorInput (Bytes)
open ThorShipStore (Packet Key Program Origin)
open ThorShipReads (World capture valid run)
set_option autoImplicit false

structure Disk where
  pending : Nat → Option (String × Bytes)
  published : String → Option Bytes

def empty : Disk := ⟨fun _ => none, fun _ => none⟩

def stage (d : Disk) (epoch : Nat) (item : Option (String × Bytes)) : Disk :=
  {d with pending := fun n => if n = epoch then item else d.pending n}

def install (d : Disk) (slot : String) (content : Option Bytes) : Disk :=
  {d with published := fun key => if key = slot then content else d.published key}

def change (d : Disk) : Edit → Disk
  | .beginWrite k n => stage d n (some (k,[]))
  | .chunk n bs => stage d n ((d.pending n).map fun (k,previous) => (k,previous ++ bs))
  | .commit k n =>
    match d.pending n with
    | some (other,bs) =>
      if k = other then install (stage d n none) k (some bs) else d
    | none => d
  | .cancel n => stage d n none
  | .evict k => install d k none
  | .restart => { d with pending := fun _ => none }

def atRead (a : Attempt) (n : Nat) : Disk :=
  (a.past ++ (List.range n).flatMap a.concurrent).foldl change empty

theorem invisible (d : Disk) (n k bs) :
    (change d (.beginWrite k n)).published = d.published ∧
    (change d (.chunk n bs)).published = d.published ∧
    (change d (.cancel n)).published = d.published ∧
    (change d .restart).published = d.published := ⟨rfl,rfl,rfl,rfl⟩

theorem interrupted (d : Disk) (k n) :
    change (change d .restart) (.commit k n) = change d .restart ∧
    change (change d (.cancel n)) (.commit k n) = change d (.cancel n) := by
  simp [change,stage]

theorem publish (d : Disk) (k n bs) (ok : d.pending n = some (k,bs)) :
    let after := change d (.commit k n)
    after.published k = some bs ∧ after.pending n = none ∧
    (∀ j, j ≠ k → after.published j = d.published j) ∧
    (∀ i, i ≠ n → after.pending i = d.pending i) := by
  simp [change,ok,install,stage]; grind

theorem differentSlots (d : Disk) (k n j bs) (h : k ≠ j) (ok : d.pending n = some (j,bs)) :
    change d (.commit k n) = d := by simp [change,ok,h]

theorem twoChunks (d : Disk) (k n xs ys) :
    let events : List Edit := [.beginWrite k n,.chunk n xs,.chunk n ys,.commit k n]
    (events.foldl change d).published k = some (xs ++ ys) := by
  simp [change,stage,install]

-- This obligation concerns publication and decoding only. It must
-- follow from the bytes written by genuine producers, even across
-- versions. It is never a precondition on the source program.
variable {α : Type}
abbrev Decode (α : Type) := Bytes → Option (Packet α)
def sound (f : Program α) (decode : Decode α) (d : Disk) :=
  ∀ k bs p, d.published k = some bs → decode bs = some p → Origin f p

def complete (f : Program α) (decode : Decode α) (d : Disk) : Edit → Prop
  | .commit k n => ∀ bs p, d.pending n = some (k,bs) → decode bs = some p → Origin f p
  | _ => True

theorem preservation {f : Program α} {decode d e} (ok : sound f decode d)
    (written : complete f decode d e) : sound f decode (change d e) := by
  intro k bs p visible read
  cases e with
  | evict slot =>
    by_cases eq : k = slot
    · simp [change,install,eq] at visible
    · exact ok k bs p (by simpa [change,install,eq] using visible) read
  | commit slot n =>
    cases h : d.pending n with
    | none => exact ok k bs p (by simpa [change,h] using visible) read
    | some pair =>
      obtain ⟨j,raw⟩ := pair
      by_cases same : slot = j
      · subst j
        by_cases eq : k = slot
        · subst k
          have r : raw = bs := by simpa [change,h,install] using visible
          subst raw
          exact written _ _ h read
        · exact ok k bs p (by simpa [change,h,install,stage,eq] using visible) read
      · exact ok k bs p (by simpa [change,h,same] using visible) read
  | _ => exact ok k bs p visible read

def admissibleWrites (f : Program α) (decode : Decode α) : Disk → List Edit → Prop
  | _,[] => True
  | d,e::es => complete f decode d e ∧ admissibleWrites f decode (change d e) es

theorem history {f : Program α} {dec d es} (initial : sound f dec d)
    (ok : admissibleWrites f dec d es) : sound f dec (es.foldl change d) := by
  induction es generalizing d with
  | nil => exact initial
  | cons e es ih => exact ih (preservation initial ok.1) ok.2

def read (decode : Decode α) (d : Disk) (slot : String) (key : Key) (w : World) : Option α := do
  let packet ← (d.published slot).bind decode
  guard (packet.1 == key && valid w packet.2.2)
  return packet.2.1

theorem equivalent {f : Program α} {dec d} (ok : sound f dec d) {slot key w x}
    (hit : read dec d slot key w = some x) : run w (f key) = some x := by
  unfold read at hit
  simp only [bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨other,v,rs⟩,⟨bs,present,packet⟩,rest⟩ := hit
  obtain ⟨original,stored⟩ := ok _ _ _ present packet
  simp [guard] at rest
  obtain ⟨⟨rfl,unchanged⟩,rfl⟩ := rest
  exact ThorShipReads.usable stored unchanged

def isolated (a : Attempt) (_ : Input) : Attempt :=
  { a with past := [], concurrent := fun _ => [] }

theorem fresh (a x n) : atRead (isolated a x) n = empty := by
  have h : ∀ xs : List Nat, xs.flatMap (fun _ => ([] : List Edit)) = [] := by
    intro xs; induction xs <;> simp_all
  simp [atRead,isolated,h]

end Production.Journal
