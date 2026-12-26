import P3GeneralSourceWorkRead

/- Split and range endpoints are checked even on an unchecked build.
   They are offsets into the presented slice, not Thor subscripts. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Site sameAllocation)
open Resolved.Core
open Workers (Span Mode)
set_option autoImplicit false

structure Batch where
  mode : Mode
  forks : List Item
  caller : Option Item
  internalWait : Bool

def Batch.single (mode : Mode) (x : Item) : Batch :=
  ⟨mode,[x],none,false⟩

def window (a : Sequence) (r : Span) : Option Window := do
  let part ← a.cut r.lo r.hi
  guard part.backing.mutable
  return part.backing

def segment (a : Sequence) (r : Span) : Option Item := do
  return .data (.view (← window a r))

-- The final nonempty part belongs to the caller. For a split both
-- halves are invoked, including at either endpoint. A partition of
-- length zero invokes nothing.
def partitions (a : Sequence) (parts : Int) : Option (Except String Batch) := do
  if parts ≤ 0 then return .error "workers.partition needs a positive count"
  let jobs := min a.count parts.toNat
  if jobs == 0 then return .ok ⟨.write,[],none,true⟩
  if jobs-1 > (2^63 - 1)/8 then return .error "too many worker jobs"
  let values ← (List.range (jobs-1)).mapM fun i => segment a (Workers.piece a.count jobs i)
  let last ← segment a (Workers.piece a.count jobs (jobs-1))
  return .ok ⟨.write,values,some last,true⟩

def number (v : Item) : Option Int := do
  let (.integer,n) ← Scalars.integralValue v | none
  return n

def divide (a : Sequence) (op : Operation) (args : List Int) : Option (Except String Batch) := do
  match op,args with
  | .range,[lo,hi] =>
    if lo < 0 || hi < lo || hi > (a.count : Int) then return .error "workers.write_range outside slice"
    let r : Span := ⟨lo.toNat,hi.toNat⟩
    return .ok (.single (.part r) (← segment a r))
  | .split,[k] =>
    if k < 0 || k > (a.count : Int) then return .error "workers.split_write cut outside slice"
    let left ← segment a ⟨0,k.toNat⟩
    let right ← segment a ⟨k.toNat,a.count⟩
    return .ok ⟨.write,[left],some right,false⟩
  | .partition,[n] => partitions a n
  | _,_ => none

def prepare (op : Operation) (ty : Ground) (data : Item) (limits : List Int) :
    Option (Except String Batch) := do
  if op.requiresSlice then
    let .slice el := ty | none
    return ← divide (← Slot.region el data) op limits
  guard limits.isEmpty
  let mode := match op with | .read => Mode.read | .spawn => .move | _ => .write
  -- The join obligation never grants a worker deletion authority.
  -- For aggregate values, the field rule projects each backing.
  if let .slice el := ty then
    let a ← Slot.region el data
    let w ← a.backing.project 0 a.backing.size (op != .read)
    return .ok (.single mode (.data (.view w)))
  return .ok (.single mode data)

structure Actual where
  value : Item
  bounds : List Int

def deliver {c : Body.Context} (r : Request c) (vs : List Item) : Option Actual := do
  let x::tail ← Service.arrange r.positions vs | none
  let .callback (some k) ← tail.getLast? | none
  guard (k == r.action.key)
  return ⟨x,← tail.dropLast.mapM number⟩

def distribute {c : Body.Context} (r : Request c) (vs : List Item) := do
  let x ← deliver r vs
  prepare r.op r.payload x.value x.bounds

theorem divided {a : Sequence} {r : Span} {w} (ok : window a r = some w) :
    r.lo ≤ r.hi ∧ r.hi ≤ a.count ∧ w.owner = none ∧ w.mutable = true ∧
    sameAllocation w.base a.backing.base ∧
    w.base.offset = a.backing.base.offset + r.lo*a.stride ∧
    w.size = (r.hi-r.lo)*a.stride := by
  simp only [window,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨v,cut,_,mutable,rfl⟩ := ok
  simp [guard] at mutable
  obtain ⟨_,le,hi,part,_,_⟩ := Sequence.cutExact.mp cut
  refine ⟨by omega,by omega,(cannotAmplify part).2.1,mutable,(cannotAmplify part).1,?_⟩
  unfold Window.project at part
  split at part <;> try contradiction
  rw [← Option.some.inj part]
  have eq : ((r.hi : Int) - r.lo).toNat = r.hi - r.lo := by omega
  simp [eq]

end Production.Standard.General.Source.Raw.Work
