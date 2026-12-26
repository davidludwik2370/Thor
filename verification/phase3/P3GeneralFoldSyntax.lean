import P3GeneralApplication
import P3Capture

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application
set_option autoImplicit false

-- Resolved syntax. Spelling is the native canonical form of the
-- original operand, before evaluating, expanding or substituting it.
-- One expression may deliver several values in just one evaluation.
structure Argument where
  label : Option String
  spelling : String
  values : List (Option Value)

def Argument.printed (a : Argument) : String :=
  match a.label with
  | some name => name ++ " = " ++ a.spelling
  | none => a.spelling

-- The declared inputs are still in source order. A compile-time input
-- has a physical position in the syntax and no activation slot.
structure Declaration where
  original : Linking.Head Ground
  erased : List String := []
  defaults : List (Site × Value) := []
  -- Explicit typeid and constant parameters have different key tags.
  typeInputs : List String := []
  -- From the declaration site (foreign block, export or automatic
  -- entry point), independent of the calling convention.
  externalOrEntry : Bool := false

def Declaration.substitution (d : Declaration) (name : String) :=
  d.original.key.2.lookup (if d.typeInputs.contains name then "$" ++ name else name)

def Declaration.staged (d : Declaration) (f : Linking.Formal Ground) :=
  d.erased.contains f.name

def Declaration.runtime (d : Declaration) :=
  {d.original with inputs := d.original.inputs.filter (!d.staged ·)}

-- Position is computed by counting retained predecessors. Looking up
-- the name again here would conflate two positional _ parameters.
def Declaration.position (d : Declaration) (i : Nat) :=
  ((d.original.inputs.take i).filter (!d.staged ·)).length

structure Invocation where
  callee : String
  args : List Argument

def Invocation.printed (call : Invocation) :=
  call.callee ++ "(" ++ String.intercalate ", " (call.args.map Argument.printed) ++ ")"

structure Written where
  positions : List Nat
  values : List (Option Value)

-- The original spelling for #caller_expression uses one entry per
-- written argument. Slot placement advances by the number of *values*.
-- Named arguments refer to the declared interface of the expression.
structure Group where
  original : List Nat
  reflected : Nat
  source : Argument

-- Argument placement precedes type inference. Only the ordered names
-- and written arities are needed, including any compile-time slots.
def associateNames (names : List String) (call : Invocation) : Option (List Group) := do
  guard (names.filter (· != "_")).Nodup
  let mut cursor := 0
  let mut named := false
  let mut groups := []
  for (a,i) in call.args.zipIdx do
    guard (!a.values.isEmpty)
    let (beginAt,reflectAt) ← match a.label with
      | some name => do
        guard (name != "_" && a.values.length == 1)
        let slot := names.idxOf name
        pure (slot,slot)
      | none => do
        guard (!named)
        pure (cursor,i)
    let ns := List.range' beginAt a.values.length
    guard (ns.all fun j => names[j]?.isSome)
    groups := (⟨ns,reflectAt,a⟩ : Group) :: groups
    named := a.label.isSome
    cursor := cursor + a.values.length
  guard (groups.flatMap Group.original).Nodup
  return groups.reverse

def associate (d : Declaration) (call : Invocation) : Option (List Group) := do
  let names := d.original.inputs.map Linking.Formal.name
  guard d.erased.Nodup
  guard (d.erased.all fun key => key != "_" && names.contains key)
  associateNames names call

structure Frame where
  source : String
  written : List (Nat × String)
  width : Nat
  args : List Written
  defaults : List (Site × Value)

def Frame.origin (f : Frame) (p : Site) : Application.Origin :=
  ⟨p,f.source,f.written⟩

def retain (d : Declaration) (g : Group) : Option (List Written) := do
  let mut pairs := []
  for (i,v) in g.original.zip g.source.values do
    let f ← d.original.inputs[i]?
    if d.staged f then
      let expected ← d.substitution f.name
      guard (v == some expected)
    else
      pairs := (d.position i,v) :: pairs
  let kept := pairs.reverse
  return if kept.isEmpty then [] else [⟨kept.map Prod.fst,kept.map Prod.snd⟩]

def prepare (d : Declaration) (call : Invocation) : Option Frame := do
  let gs ← associate d call
  guard ((d.defaults.map Prod.fst).Nodup ∧ (d.original.key.2.map Prod.fst).Nodup)
  guard (d.typeInputs.Nodup ∧ d.typeInputs.all d.erased.contains)
  let occupied := gs.flatMap Group.original
  let locked := d.original.inputs.filterMap fun f => do
    let (true,what) ← f.param.supplied | none
    return (f.name,what)
  let ordinary := d.original.inputs.length - locked.length
  guard ((d.original.inputs.drop ordinary).all fun f => f.param.supplied.any Prod.fst)
  guard (Application.allowed ordinary (["odin","contextless"].contains d.original.convention)
    d.externalOrEntry locked occupied)
  -- Check omissions before ranking, including candidates that never
  -- enter a body. Metadata is supplied by the caller. For an ordinary
  -- omission use the exact binder, including a declared nil rest.
  -- A staged default must also agree with the substitution.
  for (f,i) in d.original.inputs.zipIdx do
    guard (f.param.supplied.isNone || !d.staged f)
    if f.param.supplied.isNone && !occupied.contains i then
      let fill ← d.defaults.lookup f.binder
      if d.staged f then guard (d.substitution f.name == some fill)
    if let some (_, .argument j) := f.param.supplied then
      guard (j < i && d.original.inputs[j]?.any fun prev =>
        prev.name != "_" && !d.typeInputs.contains prev.name && prev.param.supplied.all (!·.1))
  let kept ← gs.mapM (retain d)
  return ⟨call.printed,gs.map (fun g => (g.reflected,g.source.spelling)),
    d.original.inputs.length,kept.flatten,d.defaults⟩

end Production.Standard.General.Source.Sequence.Fold
