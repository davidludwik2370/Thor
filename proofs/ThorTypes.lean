import ThorBindings
import ThorSource

/- Independently parse formal types, including the positions that disappear
   when a signature is projected to its storage effects. A root specialization
   is universally conditional on its declared type/target environment. Calls
   within it must determine a unique matching instantiated declaration. -/
namespace ThorTypes
open ThorSource VetFn

-- Consume a parameter type without introducing names from a nested fn type.
def endType : Tokens → Nat → Option Tokens
  | [], _ => none
  | t::ts, d =>
    if d == 0 && (t == [44] || t == [41]) then some (t::ts)
    else endType ts (if t == [40] then d+1 else if t == [41] then d-1 else d)

def elementOf (k : Key) (t : Word) : Option Elem := do
  if t == kw "int" then return .word
  if t == kw "u8" then return .byte
  let (_,ty) ← k.types.find? fun a => kw a.1 == t
  guard (ty != .text)
  return ty

def typeOf (k : Key) : Tokens → Option (Bool × Elem × Tokens)
  | [91]::[93]::[36]::t::ts | [91]::[93]::t::ts => do return (true,← elementOf k t,ts)
  | t::ts => do
    if t == kw "string" then return (true,.text,ts)
    if t == [36] then
      let ty::rest := ts | none
      return (false,← elementOf k ty,rest)
    return (false,← elementOf k t,ts)
  | [] => none

inductive Formal where
  | plain (slice : Bool) (elem : Elem)
  | callback (sig : Signature)
  deriving DecidableEq

def order : Formal → Bool
  | .plain .. => false
  | .callback .. => true

-- A callback alias must have exactly one definition. The admission grammar
-- rejects local declarations with the same name, imports and overloads.
def definitions (name : Word) : Tokens → List Tokens
  | [] => []
  | x::ts =>
    match ts with
    | [58]::[58]::body => if x == name then body::definitions name ts else definitions name ts
    | _ => definitions name ts

def callbackParams (k : Key) : Nat → Tokens → Option Signature
  | 0, _ => none
  | n+1, ts => do
    if let [41]::[45]::[62]::rest := ts then
      let (slice,t,tail) ← typeOf k rest
      guard tail.isEmpty
      return ⟨[], t, slice⟩
    let t := match ts with | _::[58]::rest => rest | _ => ts
    let (slice,elem,rest) ← typeOf k t
    let c::_ := rest | none
    guard (c == [44] || c == [41])
    let sig ← callbackParams k n (if c == [44] then rest.drop 1 else rest)
    return {sig with params := (slice,elem)::sig.params}

def parse (all : Tokens) (k : Key) (ty : Tokens) : Option Formal := do
  if let some (slice,t,[]) := typeOf k ty then return .plain slice t
  let expanded ← match ty with
    | [name] => do
      let [body] := definitions name all | none
      pure (body.takeWhile (· != [59]))
    | _ => some ty
  let f::[40]::rest := expanded | none
  guard (f == kw "fn")
  return .callback (← callbackParams k 1024 rest)

def formals (all : Tokens) (k : Key) : Nat → Tokens → Nat → Option (List Formal × Tokens)
  | 0, _, _ => none
  | n+1, ts, pending => do
    if let [41]::rest := ts then
      guard (pending == 0)
      return ([],rest)
    let name::sep::ty := ts | none
    guard (ident name)
    if sep == [44] then return ← formals all k n ty (pending+1)
    guard (sep == [58])
    let tail ← endType ty 0
    let t ← parse all k (ty.take (ty.length - tail.length))
    let more := if tail.head? == some [44] then tail.drop 1 else tail
    let (params,rest) ← formals all k n more 0
    return (List.replicate (pending+1) t ++ params, rest)

def variables : Tokens → List Word
  | [36]::t::ts => t::variables ts
  | _::ts => variables ts
  | [] => []

def conforms (keys : List Key) (sig : Signature) (targets : List Target) : Bool :=
  !targets.isEmpty && decide targets.Nodup && targets.all fun t =>
    decide (t.2.2 = sig) && keys.any fun k => decide (k.target = t) && k.callbacks.isEmpty

theorem coverage {keys sig targets} (h : conforms keys sig targets = true) :
    targets ≠ [] ∧ ∀ t ∈ targets, t.2.2 = sig ∧
      ∃ k ∈ keys, k.target = t ∧ k.callbacks = [] := by
  simp [conforms, List.all_eq_true, List.any_eq_true] at h
  exact ⟨h.1.1,fun (a,b,c) => h.2 a b c⟩

def layout (all : Tokens) (keys : List Key) (k : Key) (args : Tokens) :
    Option (List Bool) := do
  let (ps,rest) ← formals all k 1024 args 0
  let vars := variables (args.take (args.length-rest.length))
  let names := k.types.map (fun t => kw t.1)
  guard (decide names.Nodup && vars.length == names.length && names.all (vars.contains ·))
  let sigs := ps.filterMap fun p => match p with | .callback sig => some sig | _ => none
  guard (sigs.length == k.callbacks.length)
  guard ((sigs.zip k.callbacks).all fun (sig,targets) => conforms keys sig targets)
  return ps.map order

end ThorTypes

namespace ThorTypes
open VetFn ThorSource

-- Closed-file inference is intentionally stricter than conditional replay.
-- Every occurrence of the selected function must be a direct positional
-- call or its declaration. Do not guess through aliases or computed values.
def actuals : List Bool → Tokens → Option (List Word)
  | [], [41]::_ => some []
  | slot::slots, x::sep::rest => do
    guard (ident x || (!slot && (number x).isSome))
    guard (sep == if slots.isEmpty then [41] else [44])
    let tail ← actuals slots (if slots.isEmpty then sep::rest else rest)
    return if slot then x::tail else tail
  | _, _ => none

def sites (root : Word) (mask : List Bool) : Tokens → Option (List (List Word))
  | [] => some []
  | x::ts => do
    let tail ← sites root mask ts
    if x != root then return tail
    match ts with
    | [58]::[58]::_ => return tail
    | [40]::args => return (← actuals mask args)::tail
    | _ => none

def occurrences (x : Word) : Tokens → Nat
  | [] => 0
  | y::ys => (if y == x then 1 else 0) + occurrences x ys

def infer (raw : Word) (graph : List Entry) : Option Bool := do
  let e::_ := graph | none
  let k := e.key
  guard (k.types.isEmpty && !k.callbacks.isEmpty && !raw.contains 34)
  let ts := ThorBindings.lex raw 0 [] []
  let all := ts.map Prod.fst
  let ((root,_),args) ← ThorBindings.locate k.declaration ts
  let mask ← layout (scan raw [] []) (graph.map Entry.key) k (args.map Prod.fst)
  let calls ← sites root mask all
  guard (!calls.isEmpty && occurrences root all == calls.length+1)
  let expected ← k.callbacks.mapM fun targets => targets.mapM fun t => do
    let ((name,_),_) ← ThorBindings.locate t.1 ts
    let count := calls.flatten.count name
    -- Rule out other (including shadowing) uses of this name in a caller.
    guard (count > 0 && occurrences name all == count+1)
    pure name
  return expected.zipIdx.all fun (names,i) =>
    let supplied := calls.filterMap (·[i]?)
    supplied.all (names.contains ·) && names.all (supplied.contains ·)

end ThorTypes
