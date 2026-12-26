import P3GeneralHistory

namespace Production.Standard.General.Pure
open PartC Control Lifetime History
set_option autoImplicit false

-- One allocation, potentially many aliases. Moving to a new generation
-- carries the outstanding binding sites. A mere rebind does not retire
-- an obligation. Anonymous scratch storage has no named site.
structure Debt where
  generation : Ref
  atName : Site
  deriving DecidableEq

abbrev Ledger := List Debt
inductive Event where
  | bind (site : Site) (w : Window)
  | release (w : Window)
  | grow (old fresh : Window)

def step (state : Ledger) : Event → Ledger
  | .bind site w => ⟨Production.origin w.base,site⟩::state
  | .release w => state.filter fun x => x.generation != Production.origin w.base
  | .grow old fresh => state.map fun x =>
      if x.generation = Production.origin old.base then
        {x with generation := Production.origin fresh.base} else x

theorem rebound (before : Ledger) (old : Debt) (owes : old ∈ before) (name w) :
    old ∈ step before (.bind name w) := List.mem_cons_of_mem _ owes

theorem discharge {before : Ledger} {d : Debt} {w : Window} :
    d ∈ step before (.release w) ↔
      d ∈ before ∧ d.generation ≠ Production.origin w.base := by
  simp [step]

theorem carried {before : Ledger} {d : Debt} (inside : d ∈ before)
    {old : Window} (same : d.generation = Production.origin old.base) (fresh) :
    {d with generation := Production.origin fresh.base} ∈ step before (.grow old fresh) := by
  exact List.mem_map.mpr ⟨d,inside,by simp [same]⟩

-- Only a real authorized release, relocation or new name for a local
-- allocation changes the named ledger. No synthetic final scratch sweep
-- may discharge it. The body trace stops after all user cleanup.
def changes (entry : Heap) (r : Row) (names : List (Site × Window))
    (before after : Ledger) : Prop :=
  (∀ b ∈ names, b.2.base.generation ≥ entry.next ∧ b.2.present r.after.shared) ∧
  ∃ current, (match r.op with
    | some (.release w) => current = step before (.release w)
    | some (.relocate w) => ∃ fresh : Window, fresh.base.generation = r.before.next ∧
        fresh.owns r.after.shared ∧ current = step before (.grow w fresh)
    | _ => current = before) ∧
  after = names.foldl (fun xs (s,w) => step xs (.bind s w)) current

inductive Tracked (entry : Heap) : Ledger → List (Row × List (Site × Window)) → Ledger → Prop where
  | done (s) : Tracked entry s [] s
  | more {s step names next xs last} (changed : changes entry step names s next)
      (tail : Tracked entry next xs last) : Tracked entry s ((step,names)::xs) last

def settled (owed : Ledger) (owners : List Window) :=
  ∀ d ∈ owed, ∃ v ∈ owners, Production.origin v.base = d.generation

def sourceOwner (entry atExit : Heap) (w : Window) :=
  w.base.generation ≥ entry.next ∧ w.owns atExit.shared

-- One row per owning output occurrence, including nested components.
-- Two occurrences can name the same internal owner. Each must leave
-- promotion with an independent, whole, caller-releasable allocation.
structure Delivery where
  original : Window
  published : Window

structure Valid (entry atExit caller : Heap) (owed : Ledger) (out : List Delivery) : Prop where
  named : settled owed (out.map Delivery.original)
  inside : ∀ d ∈ out, sourceOwner entry atExit d.original
  outside : ∀ d ∈ out, sourceOwner entry caller d.published
  separate : (out.map fun d => Production.origin d.published.base).Nodup

-- Run this check on every ordinarily returning activation. Never
-- infer safety just because no bounded execution happened to return.
def Normal {m : Flow.Machine} (locate : Resolve m) (entry last : Flow.Config m)
    (history : List (Row × List (Site × Window))) (caller : Heap) (out : List Delivery) :=
  Segment locate entry (history.map Prod.fst) last ∧
  authorized (history.map Prod.fst) ∧
  ∃ debts, Tracked entry.1 [] history debts ∧ Valid entry.1 last.1 caller debts out

theorem noMissingAccess {m : Flow.Machine} {locate : Resolve m} {entry last history caller out}
    (ok : Normal locate entry last history caller out) {step xs} (inBody : (step,xs) ∈ history)
    {w} (access : accessed step.op = some w) : step.routes ≠ [] :=
  fun none => noOmission access none (ok.2.1 step (List.mem_map.mpr ⟨_,inBody,rfl⟩))

theorem borrowed {entry atExit caller owed out} (ok : Valid entry atExit caller owed out)
    {d : Delivery} (selected : d ∈ out) (old : d.original.base.generation < entry.next) :
    False := Nat.not_le_of_gt old (ok.inside d selected).1

theorem noSlice {entry atExit caller owed out} (ok : Valid entry atExit caller owed out)
    {d : Delivery} (selected : d ∈ out) {w : Window} {i n b}
    (part : w.project i n b = some d.original) :
    False := viewNotOwner part atExit.shared (ok.inside d selected).2

theorem missing {entry atExit caller owed out} (ok : Valid entry atExit caller owed out)
    {d} (named : d ∈ owed) (lost : ∀ o ∈ out, Production.origin o.original.base ≠ d.generation) :
    False := by
  obtain ⟨_,m,eq⟩ := ok.named d named
  obtain ⟨o,inside,rfl⟩ := List.mem_map.mp m
  exact lost o inside eq

-- A tail expression is a value source only in a result-bearing fn.
-- The result placement callback is shared with explicit return.
inductive Tail (α : Type) where
  | value (items : List (Term α))
  | statement (code : Term α)

variable {α : Type} {p : Project α}
def endBody (fnResult : Bool) (send : List (Term α) → Term α) : Tail α → Option (Term α)
  | .statement t => some t
  | .value ts => if fnResult then some (send ts) else none

-- The body has already saved the explicit return operands into result
-- slots. Read all final slots after its user defers, then publish and
-- leave the scratch scope. Native returns without promotion keep the
-- earlier snapshot. A trap has no handler transition.
def promote (body reload : Term α) (publish : List α → Term α) (close : Term α) : Term α :=
  .handle body fun
    | .ret site _ => .bind reload fun slots =>
        .bind (publish slots) fun vs => sequence close (.finish (.ret site vs))
    | other => .finish other

theorem delivered {body reload close h n xs site saved k j ys slots u i zs vs v a ws t l}
    {publish : List α → Term α}
    (returned : Runs p body h n xs (.ret site saved) k j)
    (read : Runs p reload k j ys (.normal slots) u i)
    (moved : Runs p (publish slots) u i zs (.normal vs) v a)
    (retired : Runs p close v a ws (.normal []) t l) :
    Runs p (promote body reload publish close) h n (xs ++ (ys ++ (zs ++ ws))) (.ret site vs) t l := by
  apply handle returned
  apply bind read
  apply bind moved
  rw [← List.append_nil ws]
  exact bind retired (finish _ _ _)

-- A registration remembers the selected allocator. The final owner
-- is loaded when the continuation exits. Nested elements are separate
-- obligations. This rule does not recursively invoke their destructors.
def scopedOwner (allocator : α) (rest load : Term α) (destroy : α → α → Term α) : Term α :=
  .ensure rest fun _ => .bind load fun
    | [owner] => destroy allocator owner
    | _ => Resolved.malformed "scoped owner arity"

theorem cleans {allocator : α} {rest load h n xs exit k j ys final u i zs t l}
    {destroy : α → α → Term α}
    (work : Runs p rest h n xs exit k j)
    (read : Runs p load k j ys (.normal [final]) u i)
    (closed : Runs p (destroy allocator final) u i zs (.normal []) t l) :
    Runs p (scopedOwner allocator rest load destroy) h n (xs ++ (ys ++ zs)) exit t l := by
  apply unwind work (vs := [])
  apply bind read
  exact closed

end Production.Standard.General.Pure
