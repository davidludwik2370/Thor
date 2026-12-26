import P3GeneralSourceConstants
import P3GeneralHostScalar
import P3GeneralVariadic

/- A parameter written ..T has body type []T. Its calling convention
   is visible even through a callback. The grouping below is a property
   of a particular application, shared by queries and runtime terms. -/
namespace Production.Standard.General.Source.Raw.Rest
open PartC (Site)
open Sequence.Fold Resolved.Core
open ThorFrontParse (Tree)
set_option autoImplicit false

structure Bundle where
  slot : Nat
  count : Nat

structure Placement where
  args : List Written
  bundle : Option Bundle

-- Missing ordinary parameters use their declaration defaults. An
-- omitted variadic has no backing. It is distinct from one supplied
-- empty slice, which retains its identity and access permissions.
def defaults (h : Linking.Head Ground) (fills : List (Site × Item)) :=
  fills ++ (h.inputs.filter (·.param.variadic)).map fun p =>
    (p.binder,Item.data (.view Grow.nil))

-- Check the operator actually belongs to the last positional operand.
-- Merely finding an ellipsis anywhere in the call would allow it
-- before a fixed input or a label. Named options may follow a spread.
def spread (t : Tree) : Option Bool := do
  let some mark := (header t).wire.roles.lookup "ellipsis" | return false
  let xs ← group t "args"
  let plain := xs.takeWhile (fun x => (header x).kind != "FieldValue")
  let last ← plain.getLast?
  guard (mark.2 ≤ last.span.1 && plain.dropLast.all (fun x => x.span.2 ≤ mark.1))
  return true

-- Keep the first element at the rest position. Additional elements
-- temporarily occupy positions beyond the formal list, leaving every
-- later named option at its own formal position.
def Bundle.index (b : Bundle) (width i : Nat) :=
  if i ≤ b.slot then i
  else if i < b.slot + b.count then width + (i - b.slot - 1)
  else i - (b.count - 1)

def Bundle.member (b : Bundle) (width i : Nat) :=
  i == b.slot || (width ≤ i && i < width + (b.count - 1))

def Bundle.expand (b : Bundle) (names : List String) (src : Invocation) : Option (List Written) := do
  let padded := names.take b.slot ++ List.replicate b.count "_" ++ names.drop (b.slot + 1)
  let gs ← associateNames padded src
  return gs.map fun g => ⟨g.original.map (b.index names.length),g.source.values⟩

-- Widths suffice at this point. The static projection has no values,
-- hence no allocator, conversion, or dummy slice for a supplied rest.
-- The original, uncollapsed groups drive evaluation and type checking.
def groupPorts (t : Tree) (names : List String) (rest : Option Nat) (src : Invocation) :
    Option (Placement × Invocation) := do
  let unpack ← spread t
  let ordinary : Invocation → Option (Placement × Invocation) := fun call => do
    let gs ← associateNames names call
    return (Placement.mk (gs.map fun g => ⟨g.original,g.source.values⟩) none,call)
  let some i := rest | do
    guard (!unpack)
    return ← ordinary src
  guard (i < names.length)
  let hints := src.args.map fun arg => List.replicate arg.values.length Inference.Operand.contextual
  let v ← Variadic.project src hints (some i) unpack (fun _ => none)
  if unpack || v.count == 0 then return ← ordinary v.call
  let b : Bundle := ⟨i,v.count⟩
  return (⟨← b.expand names src,some b⟩,v.call)

-- An explicit ** can supply zero ports (an empty record or [0]T).
-- It still occupies a written expression position. Ordinary void calls
-- and absent arguments never acquire this privilege.
def unpacked : Tree → Bool
  | .node row cs .. =>
    (row.kind == "Unary" && row.op == "**") ||
      (row.kind == "Paren" && cs.length == 1 && cs.all unpacked)

def restorePositions : List Argument → List Written → Option (List Written)
  | [],[] => some []
  | [],_ => none
  | x :: more,slots => do
    if x.values.isEmpty then return ⟨[],[]⟩ :: (← restorePositions more slots)
    let y :: rest := slots | none
    return y :: (← restorePositions more rest)

theorem restored {xs slots ys} (ok : restorePositions xs slots = some ys) :
    ys.length = xs.length ∧ ys.flatMap Written.positions = slots.flatMap Written.positions := by
  induction xs generalizing slots ys with
  | nil => cases slots <;> simp [restorePositions] at ok; simp [← ok]
  | cons x xs ih =>
    by_cases hz : x.values.isEmpty = true
    · simp [restorePositions,hz,Option.bind_eq_some_iff] at ok
      obtain ⟨_,ok,rfl⟩ := ok
      simp [(ih ok).1,(ih ok).2]
    · cases slots with
      | nil => simp [restorePositions,hz] at ok
      | cons a rest =>
        simp [restorePositions,hz,Option.bind_eq_some_iff] at ok
        obtain ⟨_,ok,rfl⟩ := ok
        simp [(ih ok).1,(ih ok).2]

def groupAt (t : Tree) (names : List String) (rest : Option Nat) (src : Invocation) :
    Option (Placement × Invocation) := do
  if !src.args.any (·.values.isEmpty) then return ← groupPorts t names rest src
  guard (!(← spread t))
  let nodes ← group t "args"
  guard (nodes.length == src.args.length)
  let mut named := false
  for (x,arg) in nodes.zip src.args do
    if arg.values.isEmpty then guard (!named && arg.label.isNone && unpacked x)
    named := named || arg.label.isSome
  let nonempty := {src with args := src.args.filter (!·.values.isEmpty)}
  let (placed,call) ← groupPorts t names rest nonempty
  return ({placed with args := ← restorePositions src.args placed.args},call)

def position (flags : List Bool) : Option (Option Nat) := do
  match (flags.zipIdx.filter Prod.fst).map Prod.snd with
  | [] => return none
  | [i] => return some i
  | _ => none

def arrange (t : Tree) (d : Declaration) (src : Invocation) : Option Placement := do
  let ps := d.original.inputs
  let rest ← position (ps.map (·.param.variadic))
  if rest.isNone && !src.args.any (·.values.isEmpty) then
    guard (!(← spread t))
    return ⟨(← Sequence.Fold.prepare d src).args,none⟩
  let (placed,call) ← groupAt t (ps.map Linking.Formal.name) rest src
  let _ ← Sequence.Fold.prepare d call
  return placed

theorem extra {b : Bundle} {width i : Nat}
    (after : b.slot < i) (inside : i < b.slot + b.count) :
    width ≤ b.index width i ∧ b.index width i < width + (b.count - 1) ∧
      b.member width (b.index width i) := by
  have lo : ¬ i ≤ b.slot := by omega
  simp only [Bundle.index,lo,inside,↓reduceIte,Bundle.member,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

theorem following {b : Bundle} {width i} (many : 0 < b.count)
    (later : b.slot + b.count ≤ i) :
    b.index width i = i - (b.count - 1) := by
  simp [Bundle.index,show ¬ i ≤ b.slot by omega,Nat.not_lt_of_ge later]

end Production.Standard.General.Source.Raw.Rest
