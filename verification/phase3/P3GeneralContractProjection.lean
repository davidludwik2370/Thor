import P3GeneralHeaders
import P3ContractCheck

/- Project the already resolved tree onto the existing static ownership
   machine. Execution always uses the original tree. The projection can
   fail. A missing rule must never pass as an empty effect. -/
namespace Production.Standard.General.Reference.Surface.Ownership
open PartC Resolved.Core
set_option autoImplicit false

abbrev Steps := List Calls.Step
abbrev Targets := List (Callee × String)

-- The receiver of a guarded result needs both its binding and the
-- particular call. Names used for lookup here are full declaration keys.
structure Context where
  targets : Targets
  outcome : Option Site
  current : Callee
  captures : List (Callee × Site) := []

def slot (c : Context) (key : Callee) : Option Site := do
  if let some captured := c.captures.lookup key then return captured
  guard (key.2.isEmpty || key.2 == c.current.2)
  return key.1

-- Multiple saved operands can have identical source spans. Allocate
-- distinct analysis slots in a namespace disjoint from .thor files.
-- Only a binding changes the map. Reading an unknown key cannot add one.
def saves (c : Context) (keys : List Callee) : Option (List (Callee × Site)) := do
  guard (keys.Nodup && keys.all fun k => !k.2.isEmpty && k.2 != c.current.2)
  return keys.zipIdx.map fun (k,i) =>
    (k,("#saved",c.captures.length + i,c.captures.length + i + 1))

def pushed : Item → Option Calls.Step
  | .data (.number n) => some (.push (.number n))
  | .data (.flag b) => some (.push (.flag b))
  | _ => none

def call (c : Context) (site : Site) (target : Callee) (arity : Nat) : Option Calls.Step := do
  return .call site (← c.targets.lookup target) arity

-- A #ro argument is an expression, so it need not have a source
-- variable to carry its permission. This scratch slot is outside both
-- .thor names and the #saved argument slots. Each bind and read are
-- adjacent. Earlier argument values are already on the operand stack.
def readOnlyOperand : Site := ("#protected",0,0)

def afterArgs (p : Site) (op : Operation) (n : Nat) (args : Steps) : Option Steps := do
  match op,n with
  | .binary b,2 => return args ++ [.binary b]
  | .negate,1 => return args ++ [.negate]
  | .initialize (.base .bool),0 => return [.push (.flag false)]
  | .initialize (.base .int),0 => return [.push (.number 0)]
  | .localCell .bool,1 | .localCell .int,1 | .scopedOwner,1 | .runtimeBarrier,1 => return args
  | .protect,1 =>
    return args ++ [.view p,.bind p readOnlyOperand,.read p readOnlyOperand]
  | .length,1 => return args ++ [.measure]
  | .observe native,2 => return args ++ [.pick p .item ⟨native,none⟩,.load p]
  | .subscript native form,_ =>
    guard (n == form.arity + 1)
    return args ++ [.pick p form ⟨native,none⟩]
  | .makeView,1 =>
    -- Only the allocation site matters to Contracts.allocate. The
    -- extent is evaluated, then forgotten by this static judgment.
    return args ++ [.discard,.create p p 0,.read p p]
  | .println,_ => return args ++ List.replicate n (.showInt p)
  | _,_ => none

-- A delayed release is active until THIS scope exits. The static
-- branch closes its pending suffix on normal fallthrough. A return
-- closes all enclosing suffixes in reverse registration order.
def onExit (p slot : Site) (body : Steps) : Steps :=
  [.push (.flag true),.branch p (.free p slot true :: body) []]

mutual
def effects (c : Context) (use : Site) : Expr → Option Steps
  | .literal v => do return [← pushed v]
  | .name key => do return [.read use (← slot c key)]
  | .list es => arguments c use es
  | .primitive p .release [.name key] => do return [.free p (← slot c key) false]
  | .primitive p .load [a] => do
    let es ← effects c p a
    match a with
    | .name _ => return es
    | .primitive _ (.subscript _ .item) _ => return es ++ [.load p]
    | _ => none
  | .primitive p op args => do afterArgs p op args.length (← arguments c p args)
  | .direct p key args => do
    let invoke ← call c p key args.length
    return (← arguments c p args) ++ [invoke]
  | .thenDo a b => do return (← effects c use a) ++ (← effects c use b)
  | .local keys (.list args) rest => do
    guard (keys.length == args.length)
    let slots ← saves c keys
    let init ← arguments c use args
    let next := {c with captures := slots ++ c.captures}
    return init ++ slots.reverse.map (fun (k,s) => .bind k.1 s) ++ (← effects next use rest)
  | .local [key] (.primitive _ .protect [x]) rest => do
    let slot ← slot c key
    return (← effects c slot x) ++ [.bind slot slot] ++ (← effects c use rest)
  | .local [key] init rest => do
    let slot ← slot c key
    let values ← effects c slot init
    return values ++ [.bind slot slot] ++ (← effects c use rest)
  | .ensure body (.primitive _ .retire [.name _]) => effects c use body
  | .ensure body (.primitive p .release [.name key]) => do
    return onExit p (← slot c key) (← effects c use body)
  | .assign p [dst] [v] => do
    let left := effects c p dst
    let right ← effects c p v
    match dst with
    | .primitive q (.subscript _ .item) _ =>
      return (← left) ++ right ++ [.store q]
    | .name k =>
      let slot ← slot c k
      guard (c.outcome != some slot)
      return right ++ [.bind p slot]
    | _ => none
  | .conditional test yes no => do
    return (← effects c use test) ++ [.branch use (← effects c use yes) (← effects c use no)]
  | .ret p args => do return (← arguments c p args) ++ [.leave p]
  | .namedReturn p [.name k] [v] => do
    guard (c.outcome == some (← slot c k))
    return (← effects c p v) ++ [.leave p]
  | _ => none
def arguments (c : Context) (use : Site) : List Expr → Option Steps
  | [] => some []
  | a::rest => do return (← effects c use a) ++ (← arguments c use rest)
end

-- Protected bindings stay read-only in every copy. This information
-- cannot be inferred from the allocation origin alone.
mutual
def protectedSlots : Expr → List Site
  | .local keys init rest =>
    let slots := match init with
      | .primitive _ .protect _ => keys.map Prod.fst
      | _ => []
    slots ++ protectedSlots init ++ protectedSlots rest
  | .list es | .ret _ es | .direct _ _ es | .primitive _ _ es => allProtected es
  | .assign _ dst args | .namedReturn _ dst args => allProtected dst ++ allProtected args
  | .ensure a b | .thenDo a b => protectedSlots a ++ protectedSlots b
  | .conditional a b d => protectedSlots a ++ protectedSlots b ++ protectedSlots d
  | _ => []
def allProtected : List Expr → List Site
  | [] => []
  | a::xs => protectedSlots a ++ allProtected xs
end

end Production.Standard.General.Reference.Surface.Ownership
