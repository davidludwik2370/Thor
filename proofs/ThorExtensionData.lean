import ThorTypedOccurrence
import ThorCollections
import ThorSchedule
import ThorHelpers
import ThorFields

/- Resolved helpers on captured values. No sorting of effectful calls,
   implicit callbacks or allocation identities hidden in the payload. -/
namespace ThorExtension
open ThorTyped

inductive Result where
  | data (words : List Int)
  | trap
  | invalid
  deriving DecidableEq, Repr

-- Only the operations specified in terms of raw bits need signed
-- decoding. Field values have already been decoded at the field width.
def decode (c : Config) : ThorExpr.Op → Int → Int
  | .pow | .record _ => c.wrap
  | .array | .member _ | .extreme .. | .repeatBytes _ | .concat => id

def values (decodeWord : Int → Int) (r : Except ThorSemantics.Stop (List Int)) : Result :=
  match r with
  | .ok ns => .data (ns.map decodeWord)
  | .error .trap => .trap
  | .error _ => .invalid

inductive Function where
  | identity | negate | affine (scale bias : Int)
  deriving DecidableEq

def Function.apply (c : Config) (f : Function) (x : Int) : Int :=
  match f with
  | .identity => x
  | .negate => c.wrap (-x)
  | .affine m b => c.wrap (m*x + b)

-- Only the jobs and outputs of a pure map are observable by the caller.
-- The task bank still keeps all launch, fallback and retirement events.
structure Pool where
  requested : Int
  cores : Int
  threads : Bool := true
  nested : Bool := false
  work : Bool := true
  tasks : Bool := true
  unavailable : List Nat := []

def Pool.created (q : Pool) (i : Nat) := !q.unavailable.contains i
def Pool.size (q : Pool) (n : Nat) :=
  ThorParallel.workers n q.requested q.cores q.threads q.nested q.work

def jobs (q : Pool) (n w : Nat) :=
  (ThorSchedule.pool n w q.tasks q.created).flatten.filterMap ThorSchedule.index

theorem partitions (q : Pool) (n w : Nat) (ok : q.size n = some w) :
    jobs q n w = List.range n := by
  obtain ⟨_,_,zero⟩ := ThorParallel.count_bounds n w _ _ _ _ _ ok
  have endAt : ThorParallel.cut n w w = n := by
    by_cases h : w = 0
    · simp [h,zero.mp h,ThorParallel.cut]
    · exact ThorParallel.finish _ _ (by omega)
  unfold jobs ThorSchedule.pool
  rw [ThorSchedule.prefix_jobs,endAt,List.range_eq_range']

def finishPool (row : Nat → Int) (q : Pool) (n : Nat) : Result :=
  match q.size n with
  | none => .trap
  | some w => .data ((jobs q n w).map row)

-- Quantify over all complete interleavings. The deterministic evaluation
-- uses one projection, with the same values as any of these schedules.
theorem schedules (row : Nat → Int) (q : Pool) (n w : Nat) (ok : q.size n = some w) :
    let bank := ThorSchedule.pool n w q.tasks q.created
    (∃ log, ThorSchedule.Run bank log) ∧
    ∀ log, ThorSchedule.Run bank log →
      (log.filterMap ThorSchedule.index).Nodup ∧
      (List.range n).map (ThorWorkers.place row (log.filterMap ThorSchedule.index)) =
        ((jobs q n w).map row).map some ∧
      ∀ j < w, log.filter (ThorSchedule.onLane j) =
        ThorSchedule.lane n w j (ThorParallel.remote q.tasks q.created j) := by
  refine ⟨ThorSchedule.possible _,fun log run => ?_⟩
  obtain ⟨nodup,out⟩ := ThorSchedule.outputs row ok run
  rw [partitions q _ _ ok]
  exact ⟨nodup,out,ThorSchedule.local_history run⟩

def material (row : Nat → Int) (q : Pool) (n : Nat) : Result :=
  if q.requested < 0 then .trap else .data ((List.range n).map row)

theorem complete (row : Nat → Int) (q : Pool) (n : Nat) :
    finishPool row q n = material row q n := by
  unfold finishPool material
  by_cases h : q.requested < 0
  · simp [Pool.size,ThorParallel.workers,h]
  · rw [ite_eq_right h]
    cases ok : q.size n with
    | none =>
      simp only [Pool.size,ThorParallel.workers,ite_eq_right h] at ok
      split at ok
      · contradiction
      split at ok <;> contradiction
    | some w => simp [partitions q n w ok]

-- Already rendered chunks are ordered bytes. The formatting callback
-- itself and the choice of verb are separate library contracts.
inductive Helper where
  | operate (op : ThorExpr.Op) (operands : List (List Int))
  | fields (op : ThorCore.Bin) (layout : ThorFields.Layout) (a b : List Int)
  | format (chunks : List (List UInt8))
  | sorted (xs : List Int)
  | transform (f : Function) (xs : List Int)
  | select (lo hi : Int) (f : Function) (xs : List Int)
  | parallel (pool : Pool) (f : Function) (xs : List Int)
  | contains (op : ThorSets.Algebra) (xs ys : List Int) (key : Int)
  | reduce (initial : Int) (xs : List Int)
  | zipCount (a b : List Int)
  | exact (n : ThorNumeric.Closed)

def order (x y : Int) := decide (x ≤ y)

theorem ordered (xs : List Int) :
    (xs.mergeSort order).Perm xs ∧ (xs.mergeSort order).Pairwise (· ≤ ·) := by
  refine ⟨List.mergeSort_perm ..,?_⟩
  have trans : ∀ a b d, order a b → order b d → order a d := by
    simp [order]; omega
  have total : ∀ a b, (order a b || order b a) = true := by
    simp [order]; omega
  simpa only [order,decide_eq_true_eq] using List.pairwise_mergeSort trans total xs

-- FNV-1a after the canonical field/byte projection. No claim about the
-- choice of fields, XXH, cycles or the native streaming implementation.
def mix (h : UInt64) (x : UInt8) := (h ^^^ x.toUInt64) * 0x100000001b3

def digest (seed : UInt64) (chunks : List (List UInt8)) :=
  chunks.foldl (ThorCollections.reduce mix) (0xcbf29ce484222325 ^^^ seed)

theorem hashed (seed : UInt64) (chunks : List (List UInt8)) :
    digest seed chunks = ThorCollections.reduce mix (0xcbf29ce484222325 ^^^ seed) chunks.flatten :=
  ThorCollections.hash_chunks ..

def bytes (xs : List UInt8) : List Int := xs.map (fun x => Int.ofNat x.toNat)
def add (c : Config) (x y : Int) := c.wrap (x+y)
def row (c : Config) (f : Function) (xs : List Int) (j : Nat) :=
  f.apply c (xs[j]?.getD 0)

def filter (c : Config) (lo hi : Int) (f : Function) : List Int → List Int
  | [] => []
  | x::xs => if lo ≤ x ∧ x < hi then f.apply c x :: filter c lo hi f xs
              else filter c lo hi f xs

theorem filter_order (c : Config) (lo hi : Int) (f : Function) (xs : List Int) :
    filter c lo hi f xs =
    (xs.filter (fun x => decide (lo ≤ x ∧ x < hi))).map (f.apply c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : lo ≤ x ∧ x < hi <;> simp [filter,h,ih]

theorem reduced (c : Config) (xs : List Int) (a : Int) :
    ThorCollections.reduce (add c) a xs = xs.foldl (add c) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem eachRow (c : Config) (f : Function) (xs : List Int) :
    (List.range xs.length).map (row c f xs) = xs.map (f.apply c) := by
  apply List.ext_getElem
  · simp
  intro i h k
  simp only [List.length_map,List.length_range] at h
  simp [row,h]

def bit (b : Bool) : Result := .data [if b then 1 else 0]

def expect (c : Config) : Helper → Result
  | .operate op xs => values (decode c op) (ThorExpr.applyOp false (c.high+1) op xs {}).1
  | .fields op fs a b => values id (ThorFields.pointwise op fs a b {}).1
  | .format chunks => .data (bytes chunks.flatten)
  | .sorted xs => .data (xs.mergeSort order)
  | .transform f xs => .data (xs.map (f.apply c))
  | .select lo hi f xs => .data ((xs.filter (fun x => decide (lo ≤ x ∧ x < hi))).map (f.apply c))
  | .parallel q f xs => if q.requested < 0 then .trap else .data (xs.map (f.apply c))
  | .contains op xs ys k => bit (ThorSets.algebra op (ThorSets.members xs) (ThorSets.members ys) k)
  | .reduce a xs => .data [xs.foldl (add c) a]
  | .zipCount a b => .data [Int.ofNat (min a.length b.length)]
  | .exact n => .data [n.number]

def produce (c : Config) : Helper → Result
  | .operate op xs => values (decode c op) (ThorExpr.applyOp true (c.high+1) op xs {}).1
  | .fields op fs a b => values id (ThorFields.construct op fs a b {}).1
  | .format chunks => .data (bytes (ThorHelpers.appendChunks id [] chunks))
  | .sorted xs => .data (xs.mergeSort order)
  | .transform f xs => .data (ThorCollections.mapped (f.apply c) xs)
  | .select lo hi f xs => .data (filter c lo hi f xs)
  | .parallel q f xs => finishPool (row c f xs) q xs.length
  | .contains op xs ys k => bit (ThorSets.lookupBoth op (ThorSets.tableOf xs) (ThorSets.tableOf ys) k)
  | .reduce a xs => .data [ThorCollections.reduce (add c) a xs]
  | .zipCount a b => .data [(a.zip b).length]
  | .exact n => .data [n.code]

theorem fieldValues (c : Config) (op : ThorCore.Bin) (fs : ThorFields.Layout)
    (a b ns : List Int)
    (ok : (ThorFields.pointwise op fs a b {}).1 = .ok ns) :
    produce c (.fields op fs a b) = .data ns := by
  simp [produce,ThorFields.fields,ok,values]

theorem helper (c : Config) (h : Helper) : produce c h = expect c h := by
  cases h <;> simp [produce,expect,ThorExpr.sameOp,ThorFields.fields,ThorHelpers.format,
    ThorCollections.map_order,filter_order,complete,material,eachRow,ThorSets.set_operation,
    ThorSets.dedup,reduced,ThorNumeric.folded,List.flatMap_def]

end ThorExtension
