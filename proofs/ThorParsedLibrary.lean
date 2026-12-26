import ThorParsedDispatch

/- A first-order runtime interface. All executable holes, workers and
   result stores below are made from data. External observations are
   allocation replies, platform parameters and thread creation results. -/
namespace ThorParsedLibrary
open ThorHelperEffects (Step Act Receipt)
open ThorHelperCode (Runtime Data Source)
open ThorHelperWorkers (Storage Request)
open ThorHelperText (Flags)
open ThorParsedConstant (int)
open ThorStageSnapshot (Frozen)
open ThorExpressions (Pack)
open ThorPlaceMemory (Cells)
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

structure Resources where
  limit : Nat
  cores : Int
  enabled : Bool
  nested : Bool
  result : Receipt
  work : Storage
  tasks : Storage
  word : Nat
  created : List Bool

inductive Piece where
  | text (cs : List Char)
  | decimal (n : Int) (width : Nat) (f : Flags)

inductive Job where
  | text (parts : List Piece)
  | integer (op : ThorHelperInteger.Op) (a b : Int)
  | rational (op : ThorHelperRatio.Op) (a b : Rat)
  | build (items : List (Option Int))
  | map (workers : Int) (items : List Int)

def request (r : Resources) (n : Nat) (workers : Int) : Request :=
  ⟨n,workers,r.cores,r.enabled,r.nested,r.limit,some ⟨r.word,r.result⟩,r.work,r.tasks,
    fun i => r.created[i]?.getD false⟩

-- A save/release pair records the lifetime of the rendering temporary,
-- including the width-error path. No allocation survives in this trace.
abbrev Trace := List (Bool × Int)
def part (limit : Nat) : Piece → ThorHelperCode.Field Trace
  | .text cs => .literal cs
  | .decimal n width f =>
    .field ⟨fun s => .ok s [⟨int,[n]⟩],fun x s => .ok (s ++ [(true,n)]) x,
      fun s => .ok s width,limit,1,
      fun x s => match x with
        | [⟨_,[v]⟩] => .ok s ⟨if v < 0 then ['-'] else [],(toString v.natAbs).toList,[]⟩
        | _ => .leave 1 s,
      f,fun _ s => s ++ [(false,n)]⟩

def item (x : Int) : Pack := [⟨int,[x]⟩]
def loop (limit : Nat) (xs : List (Option Int)) : ThorHelperCode.Each Trace :=
  ⟨fun s => .ok s (xs.map fun x u => .ok u ((x.map item).getD [])),
   fun x s => .ok s (!x.isEmpty),fun x s => .ok s [x],some limit,1⟩

def code (r : Resources) : Job → Source Trace
  | .text fs => .format (fs.map (part r.limit))
  | .integer k a b => .int k a b
  | .rational k a b => .rat k a b
  | .build xs => .build (loop r.limit xs)
  | .map n xs => .map (request r xs.length n) (fun i => item (xs[i]?.getD 0))

def runtime : Runtime :=
  ⟨1,fun | .zero => 2 | .exponent => 3 | .negativeShift => 4, ThorHelperCode.localSchedule⟩

def invoke (native : Bool) (rt : Runtime) (r : Resources) (j : Job) (xs : Trace) :=
  let op := code r j
  if native then ThorHelperCode.execute rt (ThorHelperCode.lower op) xs
  else ThorHelperCode.evaluate rt op xs

theorem same (rt r j xs) : invoke true rt r j xs = invoke false rt r j xs := by
  simp [invoke,ThorHelperCode.emitted]

def rows (xs : List Pack) : Option Cells := xs.mapM fun x => do
  let [⟨t,[n]⟩] := x | none
  guard (t == int)
  return n

def slice (xs : Cells) : Frozen :=
  ⟨.wrap "[]" int,.ref ⟨.slice,xs.length,1,xs.length,false⟩ (.raw xs.length),xs⟩

def encode : Data → Option Frozen
  | .text cs =>
    let bytes := (String.ofList cs).toUTF8.data.toList.map (Int.ofNat ∘ UInt8.toNat)
    some ⟨.atom "string" false,.ref ⟨.text,bytes.length,1,bytes.length,false⟩ (.raw bytes.length),bytes⟩
  | .integer z => some ⟨.atom "Integer" false,.ref ⟨.number,1,1,1,false⟩ (.raw 1),[z]⟩
  | .ratio q => some ⟨.atom "Rational" false,.ref ⟨.number,2,1,2,false⟩ (.raw 2),[q.num,q.den]⟩
  | .collected xs => slice <$> rows xs
  | .jobs xs => do return slice (← rows (← xs.mapM id))

def required (r : Resources) (v : Frozen) :=
  if v.ty == .atom "string" false then 1 else r.word

def store (r : Resources) (x : Data) : Option Frozen := do
  let v ← encode x
  guard (v.valid && ThorHelperEffects.supplied r.limit (required r v) v.data.length r.result)
  return v

theorem publication {r x v} (ok : store r x = some v) :
    encode x = some v ∧ v.valid ∧ v.data.length ≤ r.limit ∧
      v.data.length * required r v ≤ r.limit ∧ r.result.failed = false ∧
      r.result.count = v.data.length := by
  simp only [store,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,h,_,g,t⟩ := ok
  cases t
  simp [guard] at g
  exact ⟨h,g.1,(ThorHelperEffects.usable ..).mp g.2⟩

theorem ordered {r workers n log} {xs : List Int}
    (chosen : ThorHelperWorkers.dispatch (request r xs.length workers) = some n)
    (trace : ThorSchedule.Run (ThorHelperWorkers.bank (request r xs.length workers) n) log) :
    ThorHelperWorkers.collect xs.length (fun i => item (xs[i]?.getD 0)) log =
      xs.map (some ∘ item) := by
  have same := (ThorHelperWorkers.execution (fun i => item (xs[i]?.getD 0)) chosen trace).2.2.2.1
  change ThorHelperWorkers.collect xs.length _ log = ((List.range xs.length).map _).map some at same
  rw [same]
  apply List.ext_getElem <;> simp
  intro i h
  simp [h]
end ThorParsedLibrary
