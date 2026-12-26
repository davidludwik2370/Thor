import P3GeneralStage
import P3GeneralTyped
import P3GeneralDeterminism

namespace Production.Standard.General.Resolved.Core.Early
open PartC Control
set_option autoImplicit false

-- A conservative closed fragment for executing a mandatory initializer
-- on the host. Inspect both arms even if only one arm executes. Scan
-- target bodies by declaration, including address-taken callbacks.
-- Only pure indirect calls with a checked target enter this fragment.
-- A library procedure can run during execution of a checked body
-- or an explicit host call. Being effect-free does not by itself
-- make the call in an initializer a language constant.
mutual
def plain (executing : Bool) : Expr → Bool
  | .name _ | .literal .discard | .literal (.data (.number _)) | .literal (.data (.flag _)) => true
  | .literal (.floating _) | .literal (.callback (some _)) | .literal (.big _) | .literal (.nativeWord ..) => true
  | .callback _ true target xs => plain executing target && every executing xs
  | .literal (.data (.record v)) => v.ty == "string" && v.references.isEmpty
  | .list xs | .direct _ _ xs | .ret _ xs => every executing xs
  | .primitive _ op xs =>
    match op with
    | .renderField .. | .buildText | .cloneText
    | .floatRoot | .affix _ | .cloneView => executing && every executing xs
    | .scalarCell _ | .scalar _ | .initialize (.named ..) | .floatInteger | .floatCast _ | .floatNeg | .floatDivide | .initialize (.floating _)
    | .ascribe _ | .binary _ | .negate | .length | .remainder _
    | .spread _ | .literalSpan _ | .extreme .. | .construct .. | .initialize (.fixed ..) | .element _ | .concatenate
    | .address | .dereference | .initialize (.base .int) | .initialize (.base .bool)
    | .initialize (.base .slice) | .localArray | .view | .subscript .. | .observe _
    | .protect | .scopedOwner | .copyView | .makeView
    | .localCell .int | .localCell .bool | .release | .retire | .load | .exactOp _
    | .initialize (.big _) | .initialize (.nativeWord _) => every executing xs
    | _ => false
  | .local _ a b | .thenDo a b | .ensure a b => plain executing a && plain executing b
  | .conditional test yes no | .loop _ test yes no => plain executing test && plain executing yes && plain executing no
  | .assign _ places values | .namedReturn _ places values => every executing places && every executing values
  | .leave .. | .again .. => true
  | .select _ arms miss => plainArms executing arms && plain executing miss
  | .label _ body => plain executing body
  | _ => false
def every (executing : Bool) : List Expr → Bool
  | [] => true
  | x::xs => plain executing x && every executing xs
def plainArms (executing : Bool) : List (Option Expr × Expr) → Bool
  | [] => true
  | (none,body)::xs => plain executing body && plainArms executing xs
  | (some test,body)::xs => plain executing test && plain executing body && plainArms executing xs
end

-- A host address is not a target address. Only a canonical,
-- reference-free mathematical representation crosses the boundary.
def image (x : Numbers.Number) : Value :=
  ⟨x.kind.name, ThorFrontResolve.spelling x.display, []⟩

def recover (k : Numbers.Kind) (v : Value) : Option Item := do
  guard (v.ty == k.name && v.references.isEmpty)
  let n ← Exact.parse 0 k (v.bits.map Char.ofNat)
  guard (image n == v)
  return .big n

-- A host float transports its width and a shortest round-tripping
-- spelling, including the sign of zero. Reject noncanonical images,
-- forged widths and values containing references before restoring it.
def floatTag : Floating.Width → String
  | .half => "f16" | .single => "f32" | .double => "f64"

def floatImage (x : Floating.Value) : Value :=
  ⟨floatTag x.width, ThorFrontResolve.spelling x.text, []⟩

def floatRecover (w : Floating.Width) (v : Value) : Option Item := do
  guard (v.ty == floatTag w && v.references.isEmpty)
  let d ← Exact.decimal (v.bits.map Char.ofNat)
  guard (d.cycle.isEmpty && d.scale.natAbs ≤ 400)
  let x ← Floating.make d.exact (d.polarity == -1) w
  guard (floatImage x == v)
  return .floating x

def encode : List Item → List Value
  | [.nativeWord w v] => (Scalars.image (.word w) (.nativeWord w v)).toList
  | [.floating x] => [floatImage x]
  | [.big x] => [image x]
  | [.data d] => (Calls.encode d).toList
  | [.array xs] => (Fixed.pack xs).toList
  | _ => []

def host (ds : Files) : Project Item where
  pointerBytes := 8
  positive := by decide
  table := Linking.table (graph operations ds)
  entry _ := none
  encode := encode

-- Only an outer bare comprehension, optionally wrapped by the saved
-- source of a sequence visit, can change its final representation.
-- Neither the producer nor a called body may hide a nested gather.
def bare : Expr → Bool
  | .gather _ none _ lo hi _ row => plain false lo && plain false hi && plain false row
  | .local _ before rest => plain false before && bare rest
  | _ => false

def materialize : Operations Item Operation :=
  { operations with finishRows := fun p dest items =>
      if dest.isNone then
        match Spread.combine dest items with
        | some xs => values [.array xs]
        | none => malformed "constant contribution"
      else finishRows p dest items }

def resultType (ds : Files) (e : Expr) : Option Abi := do
  let .normal [.value t] ← Formation.infer (schema ds) {names := [], results := []} e | none
  match t with
  | .named .. | .nativeWord _ | .big _ | .floating _ | .base .int | .base .bool | .base (.info .text) => return t
  | _ => none

-- Materialize returned text while the staging store still exists.
-- A live host header is read through the same checked load as a field.
-- A stale header cannot cross by being mistaken for the empty string.
def snapshot (p : Site) : List Item → Code
  | [.data (.textOwner w)] =>
    .action (.load p w 0 w.size "string" fun raw =>
      if (Calls.chunk (.record raw)).isSome then
        .action (.release p w (values [.data (.record raw)]))
      else malformed "expected text bytes")
  | [.data d] => if (Calls.chunk d).isSome then values [.data d] else malformed "expected text bytes"
  | _ => malformed "expected one text result"

def start (ds : Files) (e : Expr) : Flow.Config (host ds).machine :=
  let ops := if bare e then materialize else operations
  let run := eval ops [] e
  let result := if resultType ds e == some (.base (.info .text)) then
      let atUse := match e with
        | .direct p .. | .callback p .. | .primitive p .. => p
        | _ => ("<#run result>",0,0)
      Term.bind run (snapshot atUse)
    else run
  config (host ds) (Authority.enter Literal.initial []) result [] 0

-- The counter bounds only the search for a closed derivation. An
-- unsuccessful search cannot turn an expression into an error or zero.
def compute (ds : Files) (e : Expr) (n : Nat) : Option Value := do
  let q := start ds e
  guard (linear (host ds) n q)
  let a ← Flow.finish n q
  guard (a.output.isEmpty && a.shared == Literal.initial)
  let [v] ← Staging.deliver .value (.stopped a.result) | none
  guard v.references.isEmpty
  return v

theorem witnessed {ds e n v} (hit : compute ds e n = some v) :
    Observed (Flow.motion (host ds).machine) (start ds e)
      (.finite [] (.returned [v]) Literal.initial) ∧ v.references = [] := by
  unfold compute at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨answer,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,noChange,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨vs,success,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨x,rfl,exited⟩ := Staging.single success
  obtain ⟨_,noRefs,returned⟩ := Option.bind_eq_some_iff.mp rest
  cases returned
  have steps := Flow.observed found
  injection exited with ended
  simp [guard,failure] at noChange noRefs
  exact ⟨by simpa [noChange.1,noChange.2,ended] using steps,noRefs⟩

def restore (ty : Abi) (v : Value) : Option Item := do
  match ty.storage with
  | .nativeWord w => Scalars.recover (.word w) v
  | .floating w => floatRecover w v
  | .big k => recover k v
  | .base t => return .data (← Calls.decode t v)
  | _ => none

def evaluate (ds : Files) (e : Expr) (pureFn forced : Bool) (n : Nat) : Option Item := do
  guard (plain forced e && ds.flatten.all fun d => plain true d.body && shapeCheck ds d)
  let ty ← resultType ds e
  let need := if forced then Staging.Need.explicitValue else .constant
  let facts : Staging.Call := ⟨pureFn,true,true,true,1,true,true,[]⟩
  guard (Staging.schedule .normal false true need facts == .execute .value)
  restore ty (← compute ds e n)

-- The row rule checks the element type even for a fully filtered
-- result. Only the completed, ordered value fixes the array extent.
-- Ordinary fixed arrays also check the statically declared extent.
def fixedResult (ds : Files) (e : Expr) (pureFn forced : Bool) (n : Nat) :
    Option (List Item) := do
  let collect := bare e
  guard ((collect || plain forced e) && ds.flatten.all fun d => plain true d.body && shapeCheck ds d)
  let .normal [.value ty] ← Formation.infer (schema ds) {names := [], results := []} e | none
  let count ← match ty with
    | .base .slice => do guard (collect && !forced); pure none
    | .fixed size (.base .int) => do guard (!collect); pure (some size)
    | _ => none
  let need := if forced || collect then Staging.Need.explicitValue else .constant
  let facts : Staging.Call := ⟨pureFn,true,true,true,1,true,true,[]⟩
  guard (Staging.schedule .normal false true need facts == .execute .value)
  let v ← compute ds e n
  guard (v.ty == "int-array" && v.bits.length % 8 == 0)
  let xs := Fixed.unpack v.bits
  guard (count.all (· == xs.length))
  return xs

end Production.Standard.General.Resolved.Core.Early
