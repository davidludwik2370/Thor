import ThorIndexDecode

namespace ThorIndexBridge
open ThorSemantics ThorIndexPlan ThorIndex ThorIndexBytes
open ThorInput (Bytes word)
open ThorEvaluation (Calls loadCell)

-- Alpha conversion acts on spellings. Declaration and site identities,
-- levels, rights and types must survive even for shadowed bindings.
def rename (f : Bytes → Bytes) (x : ThorInput.Local) := {x with name := f x.name}

theorem binding (f : Bytes → Bytes) (injective : Function.Injective f) (n : Bytes)
    (env : ThorInput.Env) :
    ThorInput.resolve (f n) (env.map (rename f)) =
    (ThorInput.resolve n env).map (rename f) := by
  induction env with
  | nil => rfl
  | cons h t ih =>
    by_cases eq : h.name = n
    · simp [ThorInput.resolve,rename,eq]
    · have ne : f h.name ≠ f n := fun p => eq (injective p)
      simp only [List.map_cons, ThorInput.resolve, show (rename f h).name = f h.name from rfl,
        beq_iff_eq, ne, eq, ↓reduceIte, ih]

theorem private_names (stem : String) : stem ++ "base" ≠ stem ++ "bound_0" := by
  intro h
  have bad := congrArg String.length h
  simp at bad
  exact (by decide : "base".length ≠ "bound_0".length) bad

-- The textual projection of an arbitrary Code tree. List concatenation
-- is the right fold of binary composition. All metadata constructors
-- visit the child once, including the coalesced witness case.
inductive Meta where
  | expansion | region | annotation | witness (coalesced : Bool)

inductive Fragment where
  | literal (s : String)
  | join (a b : Fragment)
  | tagged (tag : Meta) (child : Fragment)

def flatten : Fragment → String
  | .literal s => s
  | .join a b => flatten a ++ flatten b
  | .tagged _ v => flatten v

def push : Fragment → String → String
  | .literal s, out => if s = "" then out else out ++ s
  | .join a b, out => push b (push a out)
  | .tagged _ v, out => push v out

theorem finish (f : Fragment) (out : String) : push f out = out ++ flatten f := by
  induction f generalizing out with
  | literal s => by_cases h : s = "" <;> simp [h, push, flatten]
  | join a b ha hb => simp only [push, hb, ha, flatten, String.append_assoc]
  | tagged t f ih => exact ih out

def splice (a : Arguments) (b i : Fragment) : Piece → Fragment
  | .operand s => if s == .base then b else i
  | p => .literal (piece a p)

def build (a : Arguments) (b i : Fragment) : List Piece → Fragment
  | [] => .literal ""
  | p::ps => .join (splice a b i p) (build a b i ps)

theorem child (a : Arguments) (b i : Fragment) (p : Piece) :
    flatten (splice a b i p) = piece {a with header := flatten b, subscript := flatten i} p := by
  cases p with
  | operand s => cases s <;> rfl
  | _ => rfl

theorem tree (a : Arguments) (b i : Fragment) (ps : List Piece) (out : String) :
    push (build a b i ps) out =
    append {a with header := flatten b, subscript := flatten i} ps out := by
  induction ps generalizing out with
  | nil => simp [build, push, append]
  | cons p ps ih =>
    rw [build,push,ih,finish,child,append]

theorem final_text (a : Arguments) (b i : Fragment) (out : String) :
    push (build a b i (schedule.flatMap emit)) out =
    out ++ odin {a with header := flatten b, subscript := flatten i} := by
  rw [tree,buffer,← text,buffer,String.empty_append]

-- The runtime guards have different jobs. When bounds checking is
-- disabled the theorem only promises the result for an admissible read.
inductive Check where
  | wideTrap | nativeTrap | cell (offset : Nat) | unchecked
  deriving DecidableEq

def runtime (global localFlag : Bool) (n : Nat) (i : Int) :=
  let j := if i < 0 then (n:Int) + i else i
  if global && localFlag && (j < 0 || j > (n:Int)) then Check.wideTrap
  else if 0 ≤ j ∧ j.toNat < n then .cell j.toNat
  else if global && localFlag then .nativeTrap else .unchecked

theorem success (g l : Bool) (n : Nat) (i : Int)
    (h : -(n:Int) ≤ i ∧ i < (n:Int)) :
    runtime g l n i = .cell (ThorSemantics.offset n i).toNat := by
  simp only [runtime,offset, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  split <;> split <;> first | omega | (split <;> first | rfl | omega)

theorem failure (n : Nat) (i : Int) (h : i < -(n:Int) ∨ (n:Int) ≤ i) :
    runtime true true n i = if i = (n:Int) then .nativeTrap else .wideTrap := by
  by_cases eq : i = (n:Int)
  · subst i
    simp [runtime, show ¬ (n:Int) < 0 by omega]
  · have wide : offset n i < 0 ∨ (n:Int) < offset n i := by unfold offset; split <;> omega
    simp [runtime,eq,show (if i < 0 then (n:Int) + i else i) = offset n i from rfl,wide]

-- A source slice may have a nonzero start. Rebinding its original name
-- has no effect after capture. Data is still fetched from the current heap.
theorem all_values (v : View) (s : World) (ok : Valid v s) (i : Int)
    (admit : -(v.size:Int) ≤ i ∧ i < v.size) :
    targetRead v i s =
      (.ok ((contents s v.header)[v.base + (offset v.size i).toNat]?.getD 0),s) := by
  have range : 0 ≤ offset v.size i ∧ offset v.size i < v.size := by
    unfold offset; split <;> omega
  obtain ⟨live,_,fit⟩ := ok
  have inRange : v.base + (offset v.size i).toNat < (contents s v.header).length := by omega
  rw [element]
  simp [sourceRead, ThorSemantics.bind, locate, live, loadCell, range, inRange]

theorem all_traps (v : View) (s : World) (ok : Valid v s) (i : Int)
    (bad : i < -(v.size:Int) ∨ (v.size:Int) ≤ i) :
    targetRead v i s = (.error .trap,s) := by
  have range : ¬ (0 ≤ offset v.size i ∧ offset v.size i < v.size) := by
    unfold offset; split <;> omega
  rw [element]
  simp [sourceRead, ThorSemantics.bind, locate, ok.1, range]


-- Observable differences survive deletion of the helper's private locals.
-- Use a real two-element view and distinct effects including final cleanup.
def initial : World := {heap := {live := [true]}, cells := [(0,[7,11])]}
def header : View := ⟨⟨0,false⟩,0,2,false⟩
def note (x : α) (tag : Nat) : Work α := fun s =>
  .value x {s with trace := s.trace ++ [tag]}

def observe (p : List Step) (close : Bool) :=
  let act := machine (note header 1) (note (-1) 2) p none none
  let clean := if close then after act (fun x => note x 3) else act
  match clean initial with
  | .value x s => (some x, s.trace)
  | .abrupt _ s => (none, s.trace)
  | .diverges _ => (none, [])

theorem counterexamples :
    observe schedule true = (some 11,[1,2,3]) ∧
    observe [.saveIndex,.saveBase,.load] true = (some 11,[2,1,3]) ∧
    observe [.saveBase,.saveBase,.saveIndex,.load] true = (some 11,[1,1,2,3]) ∧
    observe [.saveBase,.saveIndex,.saveIndex,.load] true = (some 11,[1,2,2,3]) ∧
    observe [.saveBase,.load] true = (none,[1]) ∧
    observe schedule false = (some 11,[1,2]) := by decide +kernel

-- Calls are ordinary checked computations, not a test of an empty main.
def invokeLast (xs : List Int) : World :=
  {heap := {slots := [(0,⟨0,true⟩)],live := [true]}, cells := [(0,xs)]}

theorem call_last (xs : List Int) (fit : xs.length < 2^63) :
    executeHelper .last (invokeLast xs) =
      if xs.length = 0 then .abrupt .trap (invokeLast xs)
      else .value (xs[xs.length-1]?.getD 0) (invokeLast xs) := by
  let v : View := ⟨⟨0,true⟩,0,xs.length,true⟩
  have ok : Valid v (invokeLast xs) := ⟨rfl, fit, by change 0 + xs.length ≤ xs.length; simp⟩
  have run := ThorIndex.last v (invokeLast xs) ok
  change lift (targetRead v (-1)) (invokeLast xs) = _
  unfold lift
  rw [run]
  simp only [v, Nat.zero_add]
  by_cases h : xs.length = 0 <;> simp only [h, ite_true, ite_false] <;> rfl

-- The signed read by a variable uses two different capture slots. The
-- saved view is the first value, not a new lookup after executing the
-- argument. No hypothesis assumes the index stayed in range.
theorem evaluated (e : Example) (f : Calls) (s : World)
    (v : View) (t : World) (slot : Nat) (termIndex : ThorInput.Term)
    (resolved : term e = .subscript slot termIndex)
    (b : ThorHeap.view slot s = (.ok v,t))
    (index : Int) (u : World)
    (arg : ThorEvaluation.evaluate .checked f termIndex t = (.ok index,u)) :
    executeHelper e s = lift (targetRead v index) u := by
  rw [agreement e f,resolved,element]
  simp only [lift, ThorEvaluation.evaluate, ThorSemantics.bind, b, arg, ThorEvaluation.guardBounds, sourceRead]

-- Caching contract for immutable source snapshots. Equal keys include
-- every source byte, the project path, salt and build environment. The
-- cache is populated by successful derivations, never by trusting an
-- arbitrary caller's association between a key and a payload.
structure Key where
  raw : Bytes
  path : String
  salt : String
  environment : Bytes
  deriving DecidableEq

def fresh (k : Key) :=
  (ThorInput.derive false k.raw).bind
    (ThorInput.image k.raw (word k.path) (word k.salt))

abbrev Cache := List (Key × Bytes)
def invariant (c : Cache) := ∀ kv ∈ c, fresh kv.1 = some kv.2

def lookup (c : Cache) (k : Key) := c.lookup k <|> fresh k

theorem warm (k : Key) (c : Cache) (ok : invariant c) :
    lookup c k = fresh k := by
  induction c with
  | nil => rfl
  | cons kv t ih =>
    obtain ⟨a,b⟩ := kv
    by_cases eq : k = a
    · subst a
      have hit : fresh k = some b := ok (k,b) (by simp)
      simp [lookup,hit]
    · have tail : invariant t := fun pair mem => ok pair (by simp [mem])
      simpa [lookup, List.lookup, show (k == a) = false by simpa using eq] using ih tail

-- An interrupted publication has no record. Interleaving other requests
-- changes which completed entry is first, including repeated keys.
def publish (c : Cache) (k : Key) (finished : Bool) : Cache :=
  match fresh k with
  | some b => if finished then (k,b)::c else c
  | _ => c

theorem publication (requests : List (Key × Bool)) :
    invariant (requests.foldr (fun pair c => publish c pair.1 pair.2) []) := by
  induction requests with
  | nil => simp [invariant]
  | cons h t ih =>
    rw [List.foldr_cons]
    unfold publish
    split
    · split
      · intro p hp
        rcases List.mem_cons.mp hp with eq | mem
        · subst p; assumption
        · exact ih p mem
      · exact ih
    · exact ih

theorem delivered (e : Example) (environment : Bytes) (history : List (Key × Bool)) :
    let cache := history.foldr (fun pair c => publish c pair.1 pair.2) []
    lookup cache ⟨raw e,"app.thor","abcdef012345",environment⟩ =
      some (output e "abcdef012345" "app.thor") := by
  dsimp only
  rw [warm _ _ (publication history)]
  exact constructed e


-- One and the same decoded artifact must yield both the exact output
-- text for arbitrary child trees and the specified ordered effects.
def replay (steps : List Step) : Source → Target
  | .leaf a => .scalar a
  | .index a i => .helper ⟨a⟩ a (replay steps i) steps

theorem replay_plan (x : Source) : replay schedule x = translate x := by
  induction x with
  | leaf => rfl
  | index b i ih => rw [replay,ih,translate]

theorem decoded (steps : List Step)
    (read : ThorIndexDecode.decode production = some steps)
    (a : Arguments) (b i : Fragment) (out : String) (x : Source) :
    push (build a b i (steps.flatMap emit)) out =
      out ++ odin {a with header := flatten b, subscript := flatten i} ∧
    target (replay steps x) = source x := by
  rw [ThorIndexDecode.installed] at read
  cases read
  exact ⟨final_text .., by rw [replay_plan,compose]⟩

-- The typed captures arriving at the restricted kernel. Each render appends
-- its actual site to the compile-time trace. Selecting the node for the
-- guard and location is independent of the two render calls.
def supply (a : Arguments) : Interface (List Slot) Slot where
  render
    | .base, t => (.ok a.header,t ++ [.base])
    | .bound, t => (.ok a.subscript,t ++ [.bound])
    | .id, t => (.error .id,t)
  location s := if s == .bound then a.location else ""
  mode s := if s == .id && a.checked then 1 else -1
  stem := a.stem
  sequence := a.sequence
  len := a.len

theorem body (a : Arguments) :
    run (supply a) kernel (schedule.flatMap emit) [] =
    (.ok (odin a), [.base,.bound]) := by
  rw [refinement]
  cases a with
  | mk s m l p c b i => cases c <;> rfl

-- The target interpreter's read has the same outcome as the runtime
-- check followed by indexing a materialized slice. An unchecked result
-- would be invalid for this checked instance.
theorem runtime_read (v : View) (s : World) (ok : Valid v s) (i : Int) :
    targetRead v i s =
      match runtime true true v.size i with
      | .wideTrap | .nativeTrap => (.error .trap,s)
      | .cell j => (.ok ((contents s v.header)[v.base+j]?.getD 0),s)
      | .unchecked => (.error .invalid,s) := by
  by_cases h : -(v.size:Int) ≤ i ∧ i < v.size
  · rw [success _ _ _ _ h]
    exact all_values v s ok i h
  · have bad : i < -(v.size:Int) ∨ (v.size:Int) ≤ i := by omega
    rw [failure _ _ bad, all_traps v s ok i bad]
    by_cases eq : i = (v.size:Int) <;> simp [eq]

-- The signed runtime overload has a small enough grammar to include
-- directly. Extract its declaration, including its type predicate. The
-- overload resolver and the meanings of Odin primitives are external.
structure Guard where
  addLength : Bool
  respectLocal : Bool
  allowEndpoint : Bool
  deriving DecidableEq

def standard : Guard := ⟨true,true,true⟩

def guardText (g : Guard) :=
  "normalize_signed :: proc \"contextless\"(length: int, index: $I, location:=#caller_location, checked:=true) -> i128 where intrinsics.type_is_integer(I) && !intrinsics.type_is_unsigned(I) {\n" ++
  "    value := i128(index)\n    result := value < 0 ? " ++
  (if g.addLength then "i128(length)+" else "") ++ "value : value\n" ++
  "    // Odin's machine index conversion can truncate very wide integers. Check\n" ++
  "    // the wide result first; the final access distinguishes index < len from\n" ++
  "    // the inclusive upper bound allowed by slicing.\n" ++
  "    when !ODIN_NO_BOUNDS_CHECK {\n        if " ++
  (if g.respectLocal then "checked && " else "") ++ "(result<0 || result" ++
  (if g.allowEndpoint then ">" else ">=") ++ "i128(length)) {\n" ++
  "            runtime.panic_contextless(\"Bounds check failed: normalized sequence bound is out of range\",location)\n" ++
  "        }\n    }\n    return result\n}"

def signedDeclaration (file : String) :=
  let lines := file.toList.splitOn '\n'
  let start := lines.dropWhile fun l => !("normalize_signed :: ".toList.isPrefixOf l)
  let body := start.takeWhile fun l => !("normalize_unsigned :: ".toList.isPrefixOf l)
  String.ofList (List.intercalate ['\n'] body)

def shippedGuard := signedDeclaration (include_str "../runtime/sequence/sequence.odin")

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem runtime_source : shippedGuard = guardText standard := by decide +kernel

set_option maxRecDepth 32000 in
theorem guard_spelling (g : Guard) : shippedGuard = guardText g ↔ g = standard := by
  rw [runtime_source]
  rcases g with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

-- The integer result is still wide when it reaches the native subscript.
def normalized (g : Guard) (global checked : Bool) (n : Nat) (i : Int) : Option Int :=
  let j := if i < 0 then (if g.addLength then (n:Int) else 0) + i else i
  let high := if g.allowEndpoint then decide (j > (n:Int)) else decide (j ≥ (n:Int))
  if global && (!g.respectLocal || checked) && (j < 0 || high) then none else some j

def readChecked (g : Guard) (global checked : Bool) (n : Nat) (i : Int) : Check :=
  match normalized g global checked n i with
  | none => .wideTrap
  | some j =>
    if 0 ≤ j ∧ j.toNat < n then .cell j.toNat
    else if global && checked then .nativeTrap else .unchecked

theorem overload (global checked : Bool) (n : Nat) (i : Int) :
    readChecked standard global checked n i = runtime global checked n i := by
  simp only [readChecked,normalized,standard,Bool.not_true,Bool.false_or,ite_true,runtime]
  generalize (if i < 0 then (n:Int) + i else i) = j
  by_cases flag : (global && checked && (j < 0 || j > (n:Int))) = true
  · simp only [flag,ite_true]
  · simp [flag]

-- This covers even the minimum signed i128. No narrowing is permitted
-- before the first guard. For a checked call the surviving result fits
-- a nonnegative signed machine index, including the slice endpoint.
theorem representable (n : Nat) (i : Int) (size : n < 2^63)
    (lo : -(2^127) ≤ i) (hi : i < 2^127) :
    (-(2^127) ≤ ThorTranslation.widen n i ∧ ThorTranslation.widen n i < 2^127) ∧
    ∀ j, normalized standard true true n i = some j → 0 ≤ j ∧ j < 2^63 := by
  refine ⟨ThorTranslation.widened_fits n i (by omega) lo hi, ?_⟩
  intro j valid
  simp only [normalized,standard,ite_true, Bool.not_true, Bool.false_or, Bool.true_and] at valid
  generalize (if i < 0 then (n:Int) + i else i) = k at valid
  split at valid
  · contradiction
  · rename_i passed
    simp only [Bool.or_eq_true, decide_eq_true_eq] at passed
    cases valid
    omega

theorem guard_changes :
    readChecked {standard with addLength := false} true true 2 (-1) ≠ runtime true true 2 (-1) ∧
    readChecked {standard with allowEndpoint := false} true true 2 2 ≠ runtime true true 2 2 ∧
    normalized {standard with respectLocal := false} true false 2 3 ≠ normalized standard true false 2 3 :=
  by decide +kernel

-- The concrete text, the two guard sites and the earlier heap model
-- agree for the same restricted implementation and the same saved view.
theorem actual_guard (v : View) (s : World) (ok : Valid v s) (i : Int) :
    ∃ g, shippedGuard = guardText g ∧
      targetRead v i s =
      match readChecked g true true v.size i with
      | .wideTrap | .nativeTrap => (.error .trap,s)
      | .cell j => (.ok ((contents s v.header)[v.base+j]?.getD 0),s)
      | .unchecked => (.error .invalid,s) := by
  exact ⟨standard, runtime_source, by rw [overload]; exact runtime_read v s ok i⟩

-- On a miss, the body's output is inserted between the helper declaration
-- and the call. Neither storage from a previous workspace nor an expected
-- output file is supplied to the constructor.
def assemble (e : Example) (salt path : String) (steps : List Step) : Option Bytes :=
  let pre := "__thor_" ++ salt ++ "_"
  match run (supply (args e pre path)) kernel (steps.flatMap emit) [] with
  | (.ok b,_) => some (word (surround e pre b))
  | (.error _,_) => none

theorem file (e : Example) (salt path : String) :
    assemble e salt path schedule = some (output e salt path) := by
  simp only [assemble,body,printed]


-- A single closed judgment from the two restricted Rust source modules,
-- all modeled cache histories and the original Thor bytes. Calling the
-- helper is observable even though the example file has an empty main.
-- The step interpreter gives the template meaning directly. Arbitrary
-- Odin text parsing and the host files handed off to Odin are separate.
theorem package_model (e : Example) (f : Calls) (env : Bytes) (history : List (Key × Bool))
    (k : Int → Work α) :
    let cache := history.foldr (fun pair c => publish c pair.1 pair.2) []
    ∃ steps,
      ThorIndexDecode.decode production = some steps ∧
      handwritten = printKernel kernel ∧
      returned (raw e) = some (term e) ∧
      lookup cache ⟨raw e,"app.thor","abcdef012345",env⟩ =
        assemble e "abcdef012345" "app.thor" steps ∧
      executeHelper e = target (replay steps (embed f (term e))) ∧
      after (target (replay steps (embed f (term e)))) k =
        after (lift (ThorEvaluation.evaluate .checked f (term e))) k := by
  refine ⟨schedule, ThorIndexDecode.installed, shipped.2, resolved e, ?_, ?_, ?_⟩
  · rw [file]; exact delivered e env history
  · rw [replay_plan, compose, embedding, agreement e f]
  · rw [replay_plan, compose, embedding]

end ThorIndexBridge
