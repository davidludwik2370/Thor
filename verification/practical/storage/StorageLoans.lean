import StorageSequence
import P3GeneralLoanInputs

namespace Practical.Storage.Call
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow History Agreement
open History.SourcePlace.Calls.Replay.Loans
set_option autoImplicit false

-- Resolve each component once. Include every row and retained payload,
-- even when a descriptor is the only thing visible at the call site.
def exposed (x : Argument) : List Window := (parts x).map AccessPath.allocation ++ x.contents

def isolated (xs : List Argument) (x : Argument) : Bool :=
  decide (xs.map Argument.component).Nodup &&
  decide ((exposed x).map fun w => origin w.base).Nodup &&
  xs.all fun y => y.component == x.component ||
    (exposed x).all fun a => (exposed y).all fun b => decide (¬sameAllocation a.base b.base)

theorem includes {x a} (p : a ∈ parts x) : a.allocation ∈ exposed x :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a,p,rfl⟩)

theorem exclusive {xs x} (ok : isolated xs x) :
    (xs.map Argument.component).Nodup ∧ Agreement.disjoint xs x ∧ independent (parts x) ∧
      ∀ y ∈ xs, y.component ≠ x.component → ∀ a ∈ exposed x, ∀ b ∈ exposed y,
        ¬sameAllocation a.base b.base := by
  simp only [isolated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq] at ok
  have all := fun y mem neq => (ok.2 y mem).resolve_left neq
  have unique := ok.1.2
  rw [exposed,List.map_append,List.nodup_append] at unique
  exact ⟨ok.1.1,fun y mem neq _ p _ q => all y mem neq _ (includes p) _ (includes q),
    by simpa [independent,Function.comp_def] using unique.1,all⟩

-- The source resolver supplies the route list for each attempted operation.
-- A missing name for an access or an old ticket must invalidate the trace.
def named (x : Row) : Bool :=
  (accessed x.op).all (fun w => x.routes.any (fun p => p.allocation == w)) &&
    x.routes.all fun p => x.before.shared.owners.lookup (origin p.allocation.base) == p.epoch

theorem names {xs : List Row} : xs.all named ↔ authorized xs := by
  simp only [List.all_eq_true,named,Bool.and_eq_true,beq_iff_eq,
    authorized,History.current,AccessPath.current]
  apply forall_congr'; intro x
  apply forall_congr'; intro _
  cases accessed x.op <;> simp

def durationOK (src view : AccessPath) (ex : Bool) (xs : List Row) :=
  xs.all named && duration src view ex xs

theorem duration_exact {src view ex xs} : durationOK src view ex xs ↔
    authorized xs ∧ loan view (conflict src view ex) xs := by
  rw [durationOK,Bool.and_eq_true,names,durationIff]

-- A reborrow used after a conflict counts even when it is only used
-- during deferred cleanup. An unrelated use after the last one is fine.
theorem last_use {src view ex before op after sub s route i n wr r}
    (via : AccessPath.borrow view s route i n wr = some sub)
    (cut : conflict src view ex op) (later : r ∈ after) (uses : sub ∈ r.routes) :
    ¬durationOK src view ex (before ++ op::after) := by
  intro passed
  exact (duration_exact.mp passed).2 before op after rfl cut r later sub uses
    (Lifetime.preserves via (Or.inl rfl))

variable {m : Machine} {locate : Resolve m} {q k : Config m}

def unchanged (body : List Row) (a : AccessPath) : Bool :=
  body.all fun x => !cut a.allocation.base x

theorem retain {body a} (run : Segment locate q body k) (fresh : Fresh q.1)
    (start : active q.1 a) (pass : unchanged body a) : active k.1 a ∧
    preserved a.allocation.base body := by
  simp [unchanged,← Bool.not_eq_true,cutIff] at pass
  rcases Trace.lifetime run fresh start with safe|⟨⟨op,mem,hit⟩,_⟩
  · exact safe.symm
  · exact (pass op mem hit).elim

def checkPart (f : Agreement.Frame) (a : AccessPath) (write : Bool) : Bool :=
  available f.before a && unchanged f.body a &&
    (if write then a.allocation.mutable else untouched f a)

def checkInputs (f : Agreement.Frame) (x : Argument) (write : Bool) : Bool :=
  f.body.all named && (parts x).all fun p => checkPart f p write

theorem provided {f x write} (run : Segment locate q f.body k)
    (first : f.before = q.1) (last : f.after = k.1) (fresh : Fresh q.1)
    (pass : checkInputs f x write) :
    authorized f.body ∧ ∀ a ∈ parts x, active f.before a ∧ retains f a ∧
      (if write then a.allocation.mutable = true else unchangedThrough f.body a) := by
  simp only [checkInputs,Bool.and_eq_true,List.all_eq_true,checkPart] at pass
  refine ⟨names.mp (List.all_eq_true.mpr pass.1),?_⟩
  intro a mem
  obtain ⟨⟨ok,kept⟩,right⟩ := pass.2 a mem
  have entry : active f.before a := live.mp ok
  obtain ⟨now,through⟩ := retain run fresh (first ▸ entry) kept
  refine ⟨entry,⟨through,last.symm ▸ now⟩,?_⟩
  cases write
  · exact untouchedIff.mp right
  · exact right

end Practical.Storage.Call
