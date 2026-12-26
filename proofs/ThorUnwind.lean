import ThorLifetime

/- A separate source account of registered cleanups. Derive it from the
   executed lexical prefix, without reading the target's pending stack. -/
namespace ThorUnwind
open ThorLive ThorHandoff ThorLifetime

def obligation : Cmd → Option (Nat × Nat)
  | .later slot alloc => some (slot,alloc)
  | _ => none

theorem pushed {s h op t ps} (ok : prepare false h s op = some (t,ps)) :
    t.pending = (obligation op).toList ++ s.pending := by
  cases op <;>
    simp [prepare,revise,obligation,guard,Option.bind_eq_some_iff] at ok ⊢ <;>
    grind [issue,bindSlot]

theorem stacked {ops s h t k} (ok : run false id id ops s h = some (t,k)) :
    t.pending = (ops.filterMap obligation).reverse ++ s.pending := by
  induction ops generalizing s h with
  | nil => cases ok; simp
  | cons op ops ih =>
    simp only [run,id_eq,List.map_id] at ok
    cases eq : prepare false h s op with
    | none => simp [eq] at ok
    | some p =>
      obtain ⟨q,ps⟩ := p
      simp [eq,guard] at ok
      split at ok
      · rw [ih ok,pushed eq]
        cases o : obligation op <;> simp [o]
      · contradiction

def lexical (ops : List Cmd) := (ops.filterMap obligation).reverse.map
  fun p => Cmd.release p.1 p.2

def leave (ops : List Cmd) : Option World := do
  let (q,h) ← run false id id ops {} blank
  run false id id (lexical ops) {q with pending := []} h

theorem deferred (ops) : leave ops = finish false id id ops := by
  unfold leave finish
  cases eq : run false id id ops {} blank with
  | none => rfl
  | some p =>
    obtain ⟨s,h⟩ := p
    have e := stacked eq
    simp [lexical,cleanup,e]

-- A rollback checks each live block and its allocator before releasing
-- it. Skipped, repeated and out-of-domain releases cannot be hidden by a
-- subsequent assignment to a dead ticket.
def undo (a : Nat) : List Nat → Heap → Option Heap
  | [],h => some h
  | i::is,h => do
    let b ← h i
    guard (b.allocator == a)
    undo a is (put h (i,none))

theorem unwind (a i : Nat) (vs : List (List Int)) (saved : List Nat) (h : Heap)
    (free : ∀ j, i ≤ j → h j = none) :
    undo a ((List.range' i vs.length).reverse ++ saved) (install h (reserve a i vs)) =
    undo a saved h := by
  induction vs generalizing i h saved with
  | nil => rfl
  | cons x xs ih =>
    let next := put h (i,some (backing a x))
    have fresh : ∀ j, i+1 ≤ j → next j = none := by
      intro j ge
      simp [next,put,show j ≠ i by omega,free j (by omega)]
    have restore : put next (i,none) = h := by
      funext j
      by_cases eq : j = i <;> simp [next,put,eq,free i (by omega)]
    simp only [List.length_cons,List.range'_succ,List.reverse_cons,List.append_assoc,
      List.singleton_append,reserve]
    change undo a _ (install next (reserve a (i+1) xs)) = _
    rw [ih _ _ _ fresh,undo,restore]
    simp [next,put,guard,backing]

theorem rollback {a i n vs keys} (h : Heap) (free : ∀ j, i ≤ j → h j = none)
    (failed : acquire true a i [] n vs = .rollback keys) :
    n < vs.length ∧ undo a keys (install h (reserve a i (vs.take n))) = some h := by
  rw [allocation] at failed
  unfold stage at failed
  split at failed
  · contradiction
  · rename_i lt
    cases failed
    have e := unwind a i (vs.take n) [] h free
    simp [Nat.min_eq_left (show n ≤ vs.length by omega)] at e
    exact ⟨by omega,e⟩

end ThorUnwind
