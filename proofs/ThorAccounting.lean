import ThorPhase

/- The two grammars each produce an ordered partition of one *entire* token
stream. Positions here are in the normalized stream. Byte offsets, including
trivia and a pinned library, are recovered by the scanner. -/
namespace ThorAccounting

inductive Kind where
  | inherited | rewrite | generated | trusted | unsupported
  deriving DecidableEq, Repr

structure Part where
  kind : Kind
  role : String
  words : List String
  deriving DecidableEq

abbrev Ledger := List Part

def text (l : Ledger) := l.flatMap Part.words

def Ready (l : Ledger) : Prop :=
  ∀ p ∈ l, p.kind ≠ .unsupported ∧ p.words ≠ []

instance (l : Ledger) : Decidable (Ready l) := by unfold Ready; infer_instance

def Covers (tokens : List String) (l : Ledger) : Prop :=
  Ready l ∧ text l = tokens

instance (ts : List String) (l : Ledger) : Decidable (Covers ts l) := by
  unfold Covers; infer_instance

-- At any token position the lookup is either in this part or in the suffix
-- after subtracting precisely its length. No offsets come from the emitter.
def owner : Ledger → Nat → Option (Nat × Nat)
  | [], _ => none
  | p::ps, i =>
    if i < p.words.length then some (0,i)
    else (owner ps (i-p.words.length)).map fun (k,j) => (k+1,j)

theorem partition (l : Ledger) (i : Nat) :
    (text l)[i]? = (owner l i).bind (fun (k,j) => l[k]?.bind (fun p => p.words[j]?)) := by
  induction l generalizing i with
  | nil => simp [text]
  | cons p ps ih =>
    change (p.words ++ text ps)[i]? = _
    rw [owner]
    split
    · rename_i h
      simp [List.getElem?_append_left h]
    · rename_i h
      rw [List.getElem?_append_right (by omega), ih]
      cases owner ps (i-p.words.length) <;> simp

-- The converse rules out reusing a part's token at two positions, even
-- when adjacent roles or spellings are identical. Every in-bounds slot
-- occurs at precisely the length of the preceding parts plus its offset.
theorem slot (pre post : Ledger) (p : Part) (i j : Nat) :
    owner (pre ++ p::post) i = some (pre.length,j) ↔
      j < p.words.length ∧ i = (text pre).length + j := by
  induction pre generalizing i with
  | nil =>
    simp only [List.nil_append,List.length_nil,text,List.flatMap_nil,owner]
    split <;> rename_i h
    · simp; omega
    · cases owner post (i-p.words.length) <;> simp <;> omega
  | cons a pre ih =>
    simp only [List.cons_append,List.length_cons,text,List.flatMap_cons,List.length_append,owner]
    split <;> rename_i h
    · simp
      omega
    · have tail := ih (i-a.words.length)
      unfold text at tail
      cases e : owner (pre ++ p::post) (i-a.words.length) with
      | none => simp [e] at tail ⊢; omega
      | some pair =>
        obtain ⟨k,n⟩ := pair
        simp [e] at tail ⊢
        omega

theorem exactly_one {ts : List String} {l : Ledger} (ok : Covers ts l) (i : Nat)
    (inside : i < ts.length) :
    ∃ pos, owner l i = some pos ∧
      (∀ other, owner l i = some other → other = pos) ∧
      (l[pos.1]?.bind fun p => p.words[pos.2]?) = some ts[i] := by
  have atIndex := partition l i
  rw [ok.2, List.getElem?_eq_getElem inside] at atIndex
  cases e : owner l i with
  | none => simp [e] at atIndex
  | some pos =>
    rw [e] at atIndex
    exact ⟨pos, rfl, fun _ h => (Option.some.inj h).symm, atIndex.symm⟩

theorem no_gap {ts : List String} {l : Ledger} (ok : Covers ts l) (pre post : List Part)
    (p : Part) (where_ : l = pre ++ p::post) :
    p.kind ≠ .unsupported ∧ (text (pre ++ post)).length < ts.length := by
  have yes := ok.1 p (by simp [where_])
  have n := List.length_pos_iff.mpr yes.2
  refine ⟨yes.1, ?_⟩
  rw [← ok.2,where_]
  simp only [text,List.flatMap_append,List.flatMap_cons,List.length_append]
  omega

-- A diagnostic export only. Acceptance uses kernel equality with both
-- concrete normalized streams, never the result of this IO operation.
def describe (side : String) (l : Ledger) : IO Unit := do
  for p in l do
    let kind := match p.kind with
      | .inherited => "inherited" | .rewrite => "rewrite"
      | .generated => "generated" | .trusted => "trusted"
      | .unsupported => "unsupported"
    IO.println ("ACCOUNT " ++ side ++ " " ++ kind ++ " " ++ p.role ++ " " ++
      String.intercalate "\t" p.words)

end ThorAccounting
