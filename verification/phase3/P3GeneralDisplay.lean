import P3GeneralCycle
import P3GeneralDelivery

/- The field's value and width are still ordinary expressions. The
   primitive sees only their values, after the two effects in order.
   Keep the final owner until its surrounding use or explicit cleanup. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

def textLifetime (p : Site) (k : Callee) (value use : Expr) (automatic : Bool) : Expr :=
  let action : Expr := .primitive p .release [.name k]
  .local [k] value (if automatic then .ensure use action else use)

def transient (s : Scope) (token : Calls.Node) (p : Site) : Option Expr := do
  let (manual,init) ← buildText s token
  guard (!manual)
  let key : Callee := (token.site,[])
  return textLifetime token.site key init (.primitive p .println [.name key]) true

structure OwnedBinding where
  inside : Scope
  close : Expr → Expr

-- This early permission is provisional. Every selected pure callee
-- must still qualify in the closed delivery graph. An unproved call,
-- an ordinary borrow or a single borrowed arm cannot confer permission.
def textPermission (s : Scope) (value : Expr) : Bool :=
  let pureText := s.headers.filterMap fun (_,h) =>
    if h.head.pureFn && h.head.signature.results == [.base (.info .text)]
    then some h.head.key else none
  (Delivery.inspect ⟨pureText,[]⟩ [] value).value.constructed

-- Keep explicit and scoped owners distinct, also for a shallow copy
-- of the resulting string header. Only this binding owns the cleanup.
def textBinding (s : Scope) (xs : Terms) : Option OwnedBinding := do
  let name::rest := xs | none
  guard (available s name)
  let automatic := rest.head?.any (·.text == "~")
  let colon::terms := (if automatic then rest.drop 1 else rest) | none
  guard (colon.text == ":")
  let written := terms.takeWhile fun x => !["=",">"].contains x.text
  let sep::rhs := terms.drop written.length | none
  let ty := Abi.base (.info .text)
  if !written.isEmpty then guard ((← scopedType s written) == ty)
  let body := grouped s.here.weight rhs
  -- Let the ordinary initializer handle borrowed names and constants.
  -- They don't obtain release rights by copying the header.
  let copied := match body with
    | [x] => (s.names.lookup x.text).bind fun d => s.explicitOwners.lookup d.key
    | _ => none
  guard (copied.isSome || body.any (fun x => x.text == "(" || Interpolation.tagged x) ||
    branches body || body.any (·.text == "?"))
  let value ← expect (retainedText s s.here.weight) ty body
  guard ((← s.typeOf value) == ty)
  let init := if automatic then Resolved.Tree.primitive name.site .scopedOwner [value] else value
  let k : Callee := (name.site,[])
  -- Ordinary mutable strings store a header, including when the first
  -- value comes from a call or an interpolation. A direct source delete
  -- uses the header present at cleanup, not its initializer.
  if !s.here.head.pureFn && sep.text == "=" then
    let slot : Local := ⟨k,.cell ty,false⟩
    let storage : Expr := .primitive name.site (.localCell (.info .text)) [init]
    let next := {s with names := (name.text,slot)::s.names}
    return ⟨next,fun body =>
      let action := if automatic then Resolved.Tree.ensure body (.primitive name.site .release [.name k])
                    else body
      .local [k] storage (.ensure action (.primitive name.site .retire [.name k]))⟩
  let localVar : Local := ⟨k,.value (.base (.info .text)),true⟩
  let mayRelease := copied.isSome || !s.here.head.pureFn || textPermission s value
  let owners := if automatic || !mayRelease then s.explicitOwners
                else (k,copied.getD k)::s.explicitOwners
  let next := {s with names := (name.text,localVar)::s.names, explicitOwners := owners}
  return ⟨next,fun use => textLifetime name.site k init use automatic⟩

def freeLocal (s : Scope) (xs : Terms) : Option Expr := do
  let [del,args] := xs | none
  guard (del.text == "delete" && args.text == "(" && builtinName s del.text)
  -- Direct make has an unambiguous single owned value here. Keep
  -- the producer inside the deferred action so size expressions
  -- observe the state at cleanup. Other builtin overloads need their
  -- own result arity and allocator check.
  if !s.here.head.pureFn then
    if let some value := newSlice s (expression s s.here.weight) (grouped s.here.weight args.body) then
      match value with
      | .primitive _ .makeView [_] | .primitive _ (.makeRows _) [_] =>
        return .primitive (Calls.span del.site args.site) .release [value]
      | _ => pure ()
    -- Read the selected slot at the point of cleanup, not when a
    -- defer is registered. The projection retains the row's ticket.
    if args.body.getLast?.any (·.text == "[") then
      let loc ← subscript s (expression s s.here.weight) args.body.dropLast (← args.body.getLast?) true
      let .cell ty ← s.shape loc | none
      guard ((match ty with | .base .slice | .rows _ false => true | _ => false) : Bool)
      let p := Calls.span del.site args.site
      return .primitive p .release [.primitive (← Calls.region args.body) .load [loc]]
  if let some loc := memberPlace s s.here.weight args.body then
    if let .cell (.big _) ← s.shape loc then
      return .primitive (Calls.span del.site args.site) (.exactOp .destroy) [loc]
  -- Evaluate the parent at the point of cleanup, including during
  -- unwind. Ordinary projection is still a read without a ticket.
  if !s.here.head.pureFn then
    let path := grouped s.here.weight args.body
    if let name::dot::rev := path.reverse then
      if dot.text == "." then
        let parent ← read s rev.reverse
        let (shape,locks) ← Records.split (← s.typeOf parent)
        let f ← getField s.here.catalogue shape name
        guard ((f.ty == .slice || f.ty == .info .text) && Records.readPart locks f != .protectedSlice)
        return .primitive (Calls.span del.site args.site) (.disposeField f) [parent]
  let (_,d) ← named s args.body
  -- A writable slice result denotes a header cell. Cleanup reads
  -- the current header and releases its backing, never the cell.
  if !s.here.head.pureFn && (s.explicitOwners.lookup d.key).isNone then
    match d.kind with
    | .cell (.base .slice) | .cell (.rows _ false) =>
      let p := Calls.span del.site args.site
      return .primitive p .release [.primitive (← Calls.region args.body) .load [.name d.key]]
    | _ => pure ()
  if let .cell (.dynamicInts _) := d.kind then
    let p := Calls.span del.site args.site
    return .primitive p .release [.primitive p .load [.name d.key]]
  if let .value (.dynamicInts _) := d.kind then
    return .primitive (Calls.span del.site args.site) .release [.name d.key]
  if let .cell (.big _) := d.kind then
    return .primitive (Calls.span del.site args.site) (.exactOp .destroy) [.name d.key]
  if !s.here.head.pureFn then
    match d.kind with
    | .cell (.base (.info .text)) | .value (.base (.info .text))
    | .value (.base (.table .keys)) =>
      return .primitive (Calls.span del.site args.site) .release [.name d.key]
    | _ => pure ()
  let owner ← match s.explicitOwners.lookup d.key with
    | some key => some key
    | none => do
      -- A writable header can carry an owner returned by a call or
      -- copied from another header. A borrow has no ticket. Preserve
      -- the attempted release rather than manufacturing authority.
      guard ((match d.kind with | .value (.base .slice) | .value (.rows _ false) => true | _ => false) : Bool)
      guard (!s.here.head.pureFn)
      pure d.key
  return .primitive (Calls.span del.site args.site) .release [.name owner]

end Production.Standard.General.Reference.Surface
