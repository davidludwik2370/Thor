import P3GeneralSpecPorts
import P3GeneralPure

/- Declarations, expression arms and exits share the same position
   judgment. Scope entry is after the entire initializer. -/
namespace Production.Standard.General.Spec
open PartC Source Control
set_option autoImplicit false

inductive Storage where
  | block | initializer | persistent | package
  deriving DecidableEq

structure Binder where
  site : Site
  name : String
  annotation : Option Ground
  fixed : Bool
  cleanup : Bool

def Binder.demand (b : Binder) : Demand := ⟨.value b.annotation,b.name == "_"⟩

-- This is the initialized, runtime form. A constant is a compile-time
-- declaration, not a fixed runtime cell. An uninitialized variable uses
-- the native zero value, never an implicit scoped allocation.
structure Local where
  slot : Slot
  ty : Ground
  access : Authority
  cleanup : Bool

abbrev Locals := Lexical Local
def Local.offers (x : Local) : Supply :=
  .typed x.ty (.place true (x.access [] |>.isNone))

-- A protected projection restricts inline writes. Rebase a loaded
-- value at that projection before applying the copy rule. The backing
-- edge here is specifically a slice. Following a raw pointer does not
-- extend the inline projection path.
def copiedAccess (b : Binder) (origin : Authority) : Authority :=
  if b.fixed then fun p => (origin.copy p).orElse fun _ => some b.site
  else origin.copy

def sliceValue (n : Native) (t : Ground) :=
  match underlying n t with
  | .slice _ | .aggregate "soa[]" _ => true
  | _ => false

-- Registering a destructor also needs a whole independent owner under
-- the ownership rule. Merely having the right type cannot grant one.
inductive Cleanup where
  | allocator | stored
  deriving DecidableEq

def cleanupAt (n : Native) (ty : Ground) : Option Cleanup :=
  match underlying n ty with
  | .pointer false _ | .slice _ | .native "string" | .native "cstring" | .native "string16" | .native "cstring16" =>
    some .allocator
  | .dynamic _ | .map .. | .set _ | .native "Integer" | .native "Rational" => some .stored
  | _ => none

-- Attach result permissions by position, never by producer. An
-- unprotected inline copy still carries restrictions on nested slices.
def introduce (n : Native) (storage : Storage) (procKey : Callee) (serial : Nat)
    (b : Binder) (e : Edge) (rights : Authority) : Option (Option (String × Local)) := do
  guard (e.role = .value ∨ e.role = .constant)
  guard (b.annotation.all (· == e.ty))
  if b.cleanup then
    guard (b.name != "_" && storage == .block && b.annotation.isNone && (cleanupAt n e.ty).isSome)
  if b.name == "_" then return none
  guard (!b.name.isEmpty)
  if !b.fixed && sliceValue n e.ty then guard (rights [.backing]).isNone
  let key := (b.site,procKey.2)
  let saved := storage == .persistent || storage == .package
  return some (b.name,⟨slot key saved serial,e.ty,copiedAccess b rights,b.cleanup⟩)

-- "before" includes the current (possibly empty) block and the outer
-- frames. Reject collisions only in that block. A use inside any RHS
-- sees "before", even if an earlier position binds the same spelling.
def bindAll (n : Native) (storage : Storage) (procKey : Callee) (serial : Nat)
    (before : Locals) (names : List Binder) (es : List Edge) (rs : List Authority) :
    Option Locals := do
  let current::outer := before | none
  guard (!names.isEmpty && names.length == es.length && es.length == rs.length)
  let entries ← (names.zip (es.zip rs)).mapM fun (b,e,r) => introduce n storage procKey serial b e r
  let visible := entries.filterMap id ++ current
  guard (visible.map Prod.fst).Nodup
  return visible::outer

def declaration (n : Native) (storage : Storage) (procKey : Callee) (serial : Nat)
    (before : Locals) (names : List Binder) (rhs : List (List (Supply × Authority)))
    (es : List (List Edge)) (after : Locals) :=
  splice n (names.map (fun b => b.demand.need)) (rhs.map (List.map Prod.fst)) es ∧
  bindAll n storage procKey serial before names es.flatten (rhs.flatten.map Prod.snd) = some after

-- Assigning a subobject replaces its own permission subtree only.
-- Reject writing a restricted slice into a writable slice slot.
def update (n : Native) (dest : Local) (path : Route) (edge : Edge) (src : Authority) :
    Option Local := do
  if sliceValue n edge.ty then guard (src [.backing]).isNone
  return {dest with access := ← dest.access.replace path src}

-- The saved allocator belongs to this initializer's result, including
-- an explicit allocator selected inside a conditional or multi-result call.
-- A stored allocator is read from the final object by the destructor.
variable {α : Type}
structure Registration (α : Type) where
  cell : Slot
  ty : Ground
  allocator : Option α

def register (n : Native) (x : Local) (captured : α) : Option (Registration α) := do
  guard x.cleanup
  let kind ← cleanupAt n x.ty
  return ⟨x.slot,x.ty,if kind == .allocator then some captured else none⟩

def scope (read : Slot → Term α) (drop : Ground → Option α → α → Term α)
    (rs : List (Registration α)) (rest : Term α) :=
  rs.foldr (fun r next => .ensure next fun _ => .bind (read r.cell) fun
    | [owner] => drop r.ty r.allocator owner
    | _ => Choice.bad) rest

-- A selector that is the sole RHS of simple assignment can skip
-- every store. Consuming an operand, entering an arm, or distributing
-- a tuple removes that privilege. Parentheses have no such effect.
inductive Use where
  | ordinary | wholeAssignment | tail | explicitReturn
  deriving DecidableEq

structure Expected where
  use : Use
  positions : List Demand

-- Partition by actual arities. Taking a child cannot lose the discard
-- flags of a multi-result call nested between other operands.
def parts (ds : List Demand) : List Nat → Option (List Expected)
  | [] => if ds.isEmpty then some [] else none
  | w::ws => do
    guard (w ≤ ds.length)
    return ⟨.ordinary,ds.take w⟩ :: (← parts (ds.drop w) ws)

inductive Arm where
  | yields (values : List (List Supply))
  | stops
  | skipWrite

-- With no annotation in a position, the first yielding arm gives that
-- type. Check every other arm under the resulting context. If no arm
-- can produce a value, Choice.resultTypes still requires a type witness.
def firstYield (arms : List Arm) := arms.findSome? fun
  | .yields xs => some xs
  | _ => none

def armContext (n : Native) (ctx : Expected) (arms : List Arm) (ts : List Ground) :=
  ts ≠ [] ∧
  match firstYield arms with
  | some xs => ∃ es, splice n (ctx.positions.map Demand.need) xs es ∧ ts = es.flatten.map Edge.ty
  | none => ctx.positions.map Demand.need = outputs ts

def armsFit (n : Native) (ctx : Expected) (arms : List Arm) (ts : List Ground) :=
  arms ≠ [] ∧ armContext n ctx arms ts ∧
    ∀ a ∈ arms, match a with
      | .yields xs => ∃ es, splice n (outputs ts) xs es
      | .stops => True
      | .skipWrite => ctx.use = .wholeAssignment

-- A plain statement is never a result, even at the end of a fn.
-- 'stops' is the control judgment for a non-continuing path, not an
-- absent value or an unproved parse. Reached fallthrough still needs
-- zero output slots. The enclosing procedure resets the defer flag.
inductive End where
  | falls | stops | bare | explicit | expression
  deriving DecidableEq

inductive Delivery where
  | finish | stopped | reload | send (ctx : Expected)

def resultContext (head : Linking.Head Ground) (use : Use) : Expected :=
  ⟨use,(outputs head.signature.results).map (fun need => ⟨need,false⟩)⟩

def delivery (head : Linking.Head Ground) (inDefer : Bool) : End → Option Delivery
  | .falls => if head.outputs.isEmpty then some .finish else none
  | .stops => some .stopped
  | .bare => if !inDefer && head.outputs.all (·.binder.isSome) then some .reload else none
  | .explicit => if inDefer then none else some (.send (resultContext head .explicitReturn))
  | .expression =>
    if !inDefer && head.pureFn && !head.outputs.isEmpty then some (.send (resultContext head .tail))
    else none

def returned (n : Native) (head : Linking.Head Ground) (inDefer : Bool) (ending : End)
    (xs : List (List Supply)) (es : List (List Edge)) :=
  ∃ ctx, delivery head inDefer ending = some (.send ctx) ∧
    splice n (ctx.positions.map Demand.need) xs es

-- Execute after formation. Native and promoting calls differ *after*
-- this step. Pure.promote reloads the promoted slots after user defers.
def capture (atUse : Site) (save : Option (List α → Term α)) (args : List (Term α)) :=
  match save with
  | none => returning atUse args
  | some store => saveResults atUse store args

end Production.Standard.General.Spec
