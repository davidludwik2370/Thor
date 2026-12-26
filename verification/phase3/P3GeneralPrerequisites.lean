import P3GeneralCatalog

namespace Production.Standard.General.Source.Sequence.Fold.Prerequisites
open PartC
set_option autoImplicit false

-- Work keys name guard occurrences, selectors and required constants,
-- including the current static substitution. A binding of function type
-- does not by itself demand the result of calling that function.
inductive Answer (β : Type) where
  | guard (truth : Bool)
  | value (v : β)
  deriving DecidableEq

structure Ledger (β : Type) where
  order : List Callee
  stored : Callee → Answer β

variable {β : Type}

def Ledger.rank (l : Ledger β) (k : Callee) := l.order.idxOf k

def before (l : Ledger β) (n : Nat) (k : Callee) : Option (Answer β) :=
  if l.rank k < n ∧ l.rank k < l.order.length then some (l.stored k) else none

def flags (l : Ledger β) (n : Nat) : Catalog.Answers := fun k => do
  let .guard t ← before l n k | none
  return t

def final (l : Ledger β) := flags l l.order.length

-- The name of a procedure requires its active header, not the result
-- of another invocation. Only value dependencies use earlier answers.
-- A selector shared with subsequent labels is addressed by source key.
inductive Input where
  | header (use : Catalog.UseSite)
  | named (use : Catalog.UseSite) (subst : List (String × Value))
  | prior (key : Callee)

inductive Actual (β : Type) where
  | header (d : Names.Entry)
  | answer (v : Answer β)
  deriving DecidableEq

-- Check the provisional lookup against the complete file scope.
-- A later local binding may hide a package name with the same spelling.
def find (p : Catalog.Project) (l : Ledger β) (n : Nat) (x : Catalog.UseSite) :
    Option Names.Entry := do
  let d ← Catalog.resolve p (flags l n) x
  guard (Catalog.resolve p (final l) x == some d)
  return d

def read (p : Catalog.Project) (l : Ledger β) (n : Nat) : Input → Option (Actual β)
  | .header x => Actual.header <$> find p l n x
  | .named x subst => do
    let d ← find p l n x
    let .value v ← before l n (d.site,subst) | none
    return .answer (.value v)
  | .prior k => Actual.answer <$> before l n k

-- The path is attached at each static choice or lazy operand. A known
-- miss discharges the entire suffix, even if it contains an unknown name.
-- An unresolved decision is never a reason to discard the operand.
def operands (p : Catalog.Project) (l : Ledger β) (n : Nat) :
    List (Catalog.Guarded Input) → Option (List (Actual β))
  | [] => some []
  | x :: xs => do
    let chosen ← Catalog.active (flags l n) x.path
    if chosen then return (← read p l n x.item) :: (← operands p l n xs)
    operands p l n xs

theorem earlier {l : Ledger β} {n k x} (ok : before l n k = some x) :
    l.rank k < n ∧ k ∈ l.order ∧ x = l.stored k := by
  simp [before,List.idxOf_lt_length_iff,Ledger.rank] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2.symm⟩

theorem sameBinding {p : Catalog.Project} {l : Ledger β} {n x d}
    (ok : find p l n x = some d) :
    Catalog.resolve p (flags l n) x = some d ∧ Catalog.resolve p (final l) x = some d := by
  unfold find at ok
  cases r : Catalog.resolve p (flags l n) x with
  | none => simp [r] at ok
  | some e =>
    simp [r,guard] at ok
    split at ok
    · cases ok
      exact ⟨rfl,by assumption⟩
    · contradiction

theorem needed {p : Catalog.Project} {l : Ledger β} {n x s v}
    (ok : read p l n (.named x s) = some v) :
    ∃ d, Catalog.resolve p (final l) x = some d ∧ l.rank (d.site,s) < n := by
  obtain ⟨d,hit,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,got,_⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨d,(sameBinding hit).2,(earlier got).1⟩

-- An established answer is stable when the available prefix grows.
theorem agree {l : Ledger β} {n k b} (ok : flags l n k = some b) :
    final l k = some b := by
  obtain ⟨v,got,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,member,eq⟩ := earlier got
  have lookup : before l l.order.length k = some v := by
    simp [before,Ledger.rank,List.idxOf_lt_length_iff,member,eq]
  unfold final flags
  rw [lookup]
  exact rest

theorem group {l : Ledger β} {n ks b} (ok : Catalog.any (flags l n) ks = some b) :
    Catalog.any (final l) ks = some b := by
  induction ks with
  | nil => exact ok
  | cons k ks ih =>
    cases e : flags l n k with
    | none => simp [Catalog.any,e] at ok
    | some t =>
      have both := agree e
      cases t
      · simp [Catalog.any,e] at ok
        simp [Catalog.any,both,ih ok]
      · simpa [Catalog.any,both] using (show true = b by simpa [Catalog.any,e] using ok)

theorem fixed {l : Ledger β} {n path b}
    (ok : Catalog.active (flags l n) path = some b) :
    Catalog.active (final l) path = some b := by
  induction path with
  | nil => exact ok
  | cons t path ih =>
    obtain ⟨ks,want⟩ := t
    cases e : Catalog.any (flags l n) ks with
    | none => simp [Catalog.active,e] at ok
    | some value =>
      have both := group e
      by_cases hit : value = want
      · simp [Catalog.active,e,hit] at ok
        simp [Catalog.active,both,hit,ih ok]
      · simp [Catalog.active,e,hit] at ok
        simp [Catalog.active,both,hit,ok]

-- These edges use the final bindings, independently of a proposed
-- evaluation order. Reading a header alone is never a value dependency.
inductive Edge (p : Catalog.Project) (a : Catalog.Answers) : Input → Callee → Prop where
  | prior (k) : Edge p a (.prior k) k
  | named {x d} (s) : Catalog.resolve p a x = some d → Edge p a (.named x s) (d.site,s)

def Requires (p : Catalog.Project) (a : Catalog.Answers)
    (xs : List (Catalog.Guarded Input)) (k : Callee) :=
  ∃ x ∈ xs, Catalog.active a x.path = some true ∧ Edge p a x.item k

theorem precedes {p : Catalog.Project} {l : Ledger β} {n xs vs k}
    (ok : operands p l n xs = some vs) (neededKey : Requires p (final l) xs k) :
    l.rank k < n := by
  obtain ⟨x,inside,chosen,edge⟩ := neededKey
  induction xs generalizing vs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨b,seen,more⟩ := Option.bind_eq_some_iff.mp ok
    rcases List.mem_cons.mp inside with rfl|tail
    · have yes := Option.some.inj ((fixed seen).symm.trans chosen)
      subst b
      obtain ⟨_,readOk,_⟩ := Option.bind_eq_some_iff.mp more
      generalize hx : x.item = operand at readOk edge
      cases edge with
      | prior key =>
        obtain ⟨_,got,_⟩ := Option.map_eq_some_iff.mp readOk
        exact (earlier got).1
      | named s atEnd =>
        obtain ⟨_,same,h⟩ := needed readOk
        cases Option.some.inj (same.symm.trans atEnd)
        exact h
    · cases b with
      | false => exact ih more tail
      | true =>
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp rest
        exact ih done tail

end Production.Standard.General.Source.Sequence.Fold.Prerequisites

