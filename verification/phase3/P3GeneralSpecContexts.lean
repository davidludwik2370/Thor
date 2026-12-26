import P3GeneralSpecDefaults
import P3GeneralSpecNumbers

/- Type and arity equations on abstract operands. The principal rule
   of a node determines its supplies, child groups and scope. These
   equations check the consumer side of every boundary, recursively.
   The tree is finite even when a call refers to a recursive declaration. -/
namespace Production.Standard.General.Spec.Contexts
open PartC Source Sequence.Fold
set_option autoImplicit false

structure Port where
  raw : List Supply
  delivered : List Edge

def expected (needs : List Need) : Expected :=
  ⟨.ordinary,needs.map fun x => ⟨x,false⟩⟩

def singleton (need : Need) := expected [need]

def assignmentRhs (dest : List Demand) (widths : List Nat) : Option (List Expected) := do
  let groups ← parts dest widths
  guard (!groups.isEmpty && widths.all (· > 0))
  match groups with
  | [g] => return [{g with use := .wholeAssignment}]
  | _ => return groups

-- Result switches preserve the outer mask but not the ability to
-- suppress an enclosing write from inside a nested value expression.
def yielding (outer : Expected) (types : List Ground) : Option Expected := do
  guard (outer.positions.length = types.length)
  let ds := (outer.positions.zip types).map fun (d,t) =>
    {d with need := Need.value (some t)}
  return ⟨.ordinary,ds⟩

-- Use original formal positions, before static operands disappear.
-- The variadic projection has already grouped the trailing actuals.
def actual (d : Declaration) (i : Nat) : Option Need := do
  let f ← d.original.inputs[i]?
  if d.typeInputs.contains f.name then return .typeArg
  return .value (some f.param.type) (d.staged f)

def arguments (d : Declaration) (call : Invocation) : Option (List Expected) := do
  let groups ← associate d call
  groups.mapM fun g => return expected (← g.original.mapM (actual d))

-- Only "list" has a positional blank syntax. A procedure-call
-- fallback supplies a full pack even when its caller discards slots.
inductive Failure where
  | propagate | panic | values (kept : List Bool) | expression

def optional (parent : Expected) (payload : List Ground) (status : Ground)
    (how : Failure) : Option (List Expected) := do
  guard (parent.positions.length = payload.length)
  let producer := expected (outputs (payload ++ [status]))
  let tail ← match how with
    | .propagate | .panic => pure []
    | .expression => pure [expected (outputs payload)]
    | .values kept => do
      guard (payload.length ≥ 2 && kept.length == payload.length)
      let slots := (payload.zip kept).map fun (t,present) => if present then some t else none
      guard (Optional.matchesMask payload (parent.positions.map Demand.discard) slots)
      pure ((slots.filterMap id).map fun t => singleton (.value (some t)))
  return producer :: tail

def defaultOf (n : Native) : Supply → Option Ground
  | .untyped x => n.defaultType x
  | .typed t _ => some t

def elementHint (n : Native) (outer : Expected) : Option Ground := do
  let [⟨.value (some t) _,_⟩] := outer.positions | none
  match underlying n t with
  | .fixed _ e | .slice e | .dynamic e => some e
  | _ => none

def element (n : Native) (outer : Expected) (xs : List Port) : Option Ground :=
  (elementHint n outer).orElse fun _ => do
    let [first] := (← xs.head?).raw | none
    defaultOf n first

-- Bidirectional membership. A literal gets a hint only from a
-- genuinely typed needle, except that an empty list needs the needle's
-- default as well. A pre-existing container never inherits this hint.
def keyType (n : Native) (t : Ground) : Option Ground :=
  match underlying n t with
  | .fixed _ e | .slice e | .dynamic e | .set e | .map e _ => some e
  | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed _ e)] => some e
  | _ => n.bitSetKey t

def membership (n : Native) (literalLength : Option Nat)
    (xs : List Port) : Option (List Expected) := do
  let [needle,container] := xs | none
  let [x] := needle.raw | none
  let [s] := container.raw | none
  let t ← Operators.fixedType s
  let e ← keyType n t
  let hint ← match literalLength with
    | none => pure none
    | some count => do
      guard (t == .fixed count e)
      let context := if count == 0 then defaultOf n x else Operators.fixedType x
      guard (context.all (· == e))
      pure (context.map (Ground.fixed count))
  return [singleton (.value (some e)),singleton (.value hint)]

-- Comma-separated value producers must each contribute a position.
-- Statements and empty returns instead have their own zero-width nodes.
def valueParts (ds : List Demand) (xs : List Port) : Option (List Expected) := do
  guard (xs.all fun p => !p.raw.isEmpty)
  parts ds (xs.map (·.raw.length))

-- These are input patterns, not a second set of expression rules.
-- A group is a contiguous list of source children. Choices group the
-- patterns separately from each arm, in their original order.
inductive Pattern where
  | statements
  | each (needs : List Need)
  | expand (demands : List Demand)
  | parentheses
  | active
  | literalArray
  | member (literalLength : Option Nat)
  | initialize (names : List Binder)
  | assigning (count : Nat)
  | returning (head : Linking.Head Ground) (insideDefer : Bool) (ending : End)
  | written (d : Declaration) (call : Invocation)
  | yielded (types : List Ground)
  | unwrap (payload : List Ground) (status : Ground) (how : Failure)

def demands (n : Native) (outer : Expected) (xs : List Port) :
    Pattern → Option (List Expected)
  | .statements => some (List.replicate xs.length (expected []))
  | .each needs => some (needs.map singleton)
  | .expand ds => valueParts ds xs
  | .member len => membership n len xs
  | .parentheses => some [outer]
  | .active => some [{outer with use := .ordinary}]
  | .literalArray => do
      let t ← element n outer xs
      return xs.map fun _ => singleton (.value (some t))
  | .initialize names => valueParts (names.map Binder.demand) xs
  | .assigning count => do
      guard (count > 0 && count < xs.length)
      let ds ← (xs.take count).mapM fun lhs => do
        let [place] := lhs.delivered | none
        destination place
      let rhs ← assignmentRhs ds ((xs.drop count).map (·.raw.length))
      return List.replicate count (singleton .destination) ++ rhs
  | .returning head inside ending => do
      let how ← delivery head inside ending
      match how with
      | .send ctx => valueParts ctx.positions xs
      | _ => pure []
  | .written d call => arguments d call
  | .yielded ts => do
      let ctx ← yielding outer ts
      valueParts ctx.positions xs
  | .unwrap payload status how => optional outer payload status how

-- Each group counts actual child nodes. A supplied width is checked
-- against the children's raw result counts and against the demands.
-- There is no implicit dropping of extras on either side of a zip.
structure Grouping where
  pattern : Pattern
  count : Nat

def partition (n : Native) (ctx : Expected) :
    List Grouping → List Port → Option (List Expected)
  | [],[] => some []
  | [],_::_ => none
  | g::gs,xs => do
    guard (g.count ≤ xs.length)
    let current ← demands n ctx (xs.take g.count) g.pattern
    guard (g.count = current.length)
    return current ++ (← partition n ctx gs (xs.drop g.count))

-- Principal formation also fixes tag, port and grouping. Retain the
-- very same tree for both judgments. Neither a flattened list of types
-- nor an independently chosen edge tree may replace a child.
inductive Tree (K : Type) where
  | node (key : K) (port : Port) (groups : List Grouping) (children : List (Tree K))

variable {K : Type}
def port : Tree K → Port
  | .node _ p _ _ => p

inductive Fits (n : Native) : Expected → Tree K → Prop where
  | node {ctx : Expected} {tag : K} {p : Port} {groups : List Grouping}
      {args : List (Tree K)} {uses : List Expected} :
      Pack n (ctx.positions.map Demand.need) p.raw p.delivered →
      partition n ctx groups (args.map port) = some uses →
      uses.length = args.length →
      (∀ arg ∈ uses.zip args, Fits n arg.1 arg.2) →
      Fits n ctx (.node tag p groups args)

-- One group for each array's elements. Use its intrinsic length even
-- when a receiving slot has a different length. Conversion is checked
-- by Fits after constructing the complete fixed array type.
def array (n : Native) (ctx : Expected) (xs : List Port) (p : Port) :=
  ∃ t, element n ctx xs = some t ∧
    p.raw = [.typed (.fixed xs.length t)
      (if xs.all (fun x => x.raw.all Operators.constant) then .constant else .value)]

end Production.Standard.General.Spec.Contexts
