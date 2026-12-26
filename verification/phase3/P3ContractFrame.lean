import P3Instances
import P3Access

/- A source-side contract belongs to the definition, not the import
   spelling at the call. This checker works on active, linked procedures.
   Unsupported forms go back to the remaining source judgment. They are
   never evidence for a valid contract or a mandatory compiler error. -/
namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

structure Spec where
  func : Function
  contract : Option Summary
  block : Site
  attributeAt : Site

abbrev Table := List (String × Spec)

def mentions (name : String) : Nat → List Node → Bool
  | 0,_ => true
  | n+1,nodes => nodes.any fun x => x.text == name || (!x.body.isEmpty && mentions name n x.body)

def declared (pages : List Packages.Page) (fs : Package) : Option Table := do
  let all := pages.flatMap (fun p => p.declarations.map Prod.snd)
  fs.mapM fun (key,f) => do
    let d ← all.find? (·.symbol == f.head.symbol)
    guard (d.atName == f.head.decl)
    let body ← d.row.getLast?
    if let some terms := d.clauses then
      let c ← resolve (interface f.head d.outcome) terms.terms
      guard (d.outcome.all fun x => f.head.result == some .bool &&
        !mentions x f.head.weight f.head.body)
      return (key,⟨f,some c,body.site,terms.site⟩)
    return (key,⟨f,none,body.site,body.site⟩)

-- Inference here is deliberately limited to an exact forwarding call.
-- Build a permutation from the resolved read instructions, not argument
-- spelling. A duplicated argument, computed slice, cleanup or branch
-- requires a separate derivation. Keep the original clause for blame.
def forwarded (known : Table) (f : Spec) : Option Spec := do
  let h := f.func.head
  let rev := f.func.code.reverse
  let body ← if h.result.isSome then do
      let .leave _::rest := rev | none
      pure rest
    else some rev
  -- A scalar result carries a staging candidate around the call. At
  -- this point no staging decision has replaced the original steps.
  let body := match body with
    | [.candidate _ _ _ _ inner] => inner.reverse
    | _ => body
  let call::inputs := body | none
  let slots ← inputs.reverse.mapM fun
    | .read _ binder => some binder
    | _ => none
  guard (slots.length == h.params.length && slots.Nodup)
  let key ← match call with
    | .call _ symbol n => do guard (n == slots.length); pure symbol
    | .generic _ symbol args => do guard (args.length == slots.length); pure (instanceKey symbol args)
    | _ => none
  let inner ← known.lookup key
  let summary ← inner.contract
  let formal := inner.func.head.params
  guard (h.result == inner.func.head.result && slots.length == formal.length)
  let slotsFor := (formal.map (·.2.atName)).zip slots
  for (a,b) in formal.zip slots do
    let p ← h.params.find? (·.2.atName == b)
    guard (p.2.ty == a.2.ty)
  let own := interface h none
  let renameComponent := fun (input : Component) => do
    let slot ← slotsFor.lookup input.binder
    let dst ← own.inputs.find? (·.binder == slot)
    guard (dst.shape == input.shape)
    return dst
  let ds ← summary.demands.mapM fun d => do
    guard d.destination.isNone
    return {d with input := ← renameComponent d.input}
  guard (covers own.inputs (ds.map Demand.input))
  let ps ← summary.returns.mapM fun p => do
    let [result] := own.outputs | none
    let src ← match p.origin with
      | .owned => some Origin.owned
      | .view choices => do pure (Origin.view (← choices.mapM renameComponent))
    return {p with result,origin := src}
  guard (covers own.outputs (ps.map Promise.result))
  -- The contract supplies the union. Only a direct selector can
  -- refine that union. A plain relay has no selector of its own.
  return {f with contract := some ⟨ds,ps⟩}

-- Each nonempty round must bind a previously unknown signature. The
-- original declaration order is restored before checking bodies. No
-- cycle can create its own promise without an explicit contract.
def complete (known pending : Table) : Nat → Option Table
  | 0 => if pending.isEmpty then some known else none
  | n+1 => do
    if pending.isEmpty then return known
    let next := pending.filterMap fun (key,s) => (forwarded known s).map (key,·)
    guard (!next.isEmpty)
    let rest := pending.filter fun (key,_) => (next.lookup key).isNone
    complete (next ++ known) rest n

def bind (pages : List Packages.Page) (fs : Package) : Option Table := do
  let table ← declared pages fs
  let (anchors,pending) := table.partition fun (_,f) =>
    f.contract.isSome || f.func.head.pureFn ||
      (f.func.head.result != some .slice && !f.func.head.params.any (·.2.ty == .slice))
  if pending.isEmpty then return table
  let linked ← complete anchors pending pending.length
  table.mapM fun (k,_) => do pure (k,← linked.lookup k)

def Spec.inputs (f : Spec) := f.contract.toList.flatMap Summary.demands
def Spec.promise (f : Spec) := f.contract.bind (·.returns.head?)
def Spec.formal (f : Spec) (slot : Site) := f.inputs.find? (·.input.binder == slot)
def Spec.guarded (f : Spec) := f.inputs.any (·.clause.test.isSome)

-- A guard is evaluated on this activation's own returned value. In the
-- caller the two possible outcomes produce different successor frames.
def Demand.active (d : Demand) (flag : Bool) :=
  d.clause.test.all (·.positive == flag)

def Demand.moves (d : Demand) (flag : Bool) :=
  (d.clause.kind == .take || d.clause.kind == .consume) && d.active flag

abbrev Check := Except (Option Cause)
def outside {α : Type} : Check α := .error none
def require (ok : Bool) : Check Unit := if ok then .ok () else outside
def obtain? {α : Type} : Option α → Check α
  | some v => .ok v
  | none => outside

def reject {α : Type} (p : Site) (sites : List Site := []) (rule := "contract-check") : Check α :=
  .error (some ⟨"check",rule,p,sites⟩)

def label : Kind → String
  | .read => "contract-read"
  | .write => "contract-write"
  | .exclusive => "contract-exclusive"
  | .consume => "contract-consume"
  | .take => "contract-take"
  | .drain => "contract-drain"
  | .owns => "contract-owns"
  | .returnOwned => "contract-return-owned"
  | .returnView => "contract-return-view"

def mismatch {α : Type} (d : Demand) : Check α :=
  reject d.clause.atClause [d.input.binder] (label d.clause.kind)

-- The abstract identity is per activation. A call returning an owner
-- introduces a new authority even when it forwards the physical bits of
-- a take input. Existing aliases keep the retired authority.
structure Reference where
  roots : List Site
  whole : Bool
  writable : Bool
  use : Site
  -- Token of a derived borrow, shared by copies of its header.
  loan : Option Site := none
  deriving DecidableEq

inductive Item where
  | scalar
  | truth (value : Bool)
  | header (ref : Reference)
  deriving DecidableEq

structure Loan where
  id : Site
  roots : List Site
  exclusive : Bool
  deriving DecidableEq

structure Frame where
  cells : List (Site × Item) := []
  stack : List Item := []
  -- Owner-producing contract calls must be discharged by the caller.
  debts : List Site := []
  ended : List (Site × Site) := []
  loans : List Loan := []
  expired : List (Site × Site) := []
  pending : List (Site × Site) := []
  choices : List (Site × Bool) := []
  closed : Bool := false
  deriving DecidableEq

def initial (f : Spec) : Frame :=
  {cells := f.func.head.params.map fun (_,b) =>
    let item := if b.ty == .slice then
      Item.header ⟨[b.atName],true,b.permission != .readOnly,b.atName,none⟩ else .scalar
    (b.atName,item)}

def Frame.set (s : Frame) (slot : Site) (v : Item) :=
  {s with cells := (slot,v)::s.cells.filter (·.1 != slot)}

def Frame.push (s : Frame) (v : Item) := {s with stack := v::s.stack}
def owner (p : Site) := Item.header ⟨[p],true,true,p,none⟩

def overlap (xs ys : List Site) := xs.any ys.contains

-- Expire a prior loan lazily. An earlier use is harmless, even if its
-- variable remains in scope. A later use witnesses a live conflict.
def Frame.touch (s : Frame) (r : Reference) (unique := false) : Check Frame := do
  if let some endAt := r.roots.findSome? (s.ended.lookup ·) then
    return ← reject r.use [endAt]
  if (r.loan.bind (s.expired.lookup ·)).isSome then
    return ← reject r.use [] "contract-exclusive"
  let newly := s.loans.filterMap fun old =>
    if (unique || old.exclusive) && some old.id != r.loan && overlap old.roots r.roots &&
        (s.expired.lookup old.id).isNone then some (old.id,r.use) else none
  return {s with expired := newly ++ s.expired}

def Frame.read (s : Frame) (slot use : Site) : Check Frame := do
  let v ← obtain? (s.cells.lookup slot)
  match v with
  | .header r =>
    let actual := {r with use}
    return (← s.touch actual).push (.header actual)
  | _ => return s.push v

def Frame.derive (s : Frame) (r : Reference) (p : Site) (exclusive := false) : Check Frame := do
  require (!r.roots.isEmpty)
  if let some ticket := r.loan then
    if !exclusive then return s.push (.header {r with use := p,whole := false,loan := some ticket})
  require (!s.loans.any (·.id == p))
  let loan : Loan := ⟨p,r.roots,exclusive⟩
  return ({s with loans := loan::s.loans} : Frame).push
    (.header {r with use := p,whole := false,loan := some p})

-- Preserve the original diagnostic span for a write, including its RHS.
def assignment : Nat → Site → List Node → Option Site
  | 0,_,_ => none
  | n+1,p,nodes => (split ";" nodes).findSome? fun row => do
    if let x::idx::eq::_ := row then
      if x.id && idx.text == "[" && eq.text == "=" && span x.site idx.site == p then
        return ← region row
    row.findSome? fun group => if group.text == "{" then assignment n p group.body else none

def mayWrite (f : Spec) (r : Reference) (atWrite : Site) : Check Unit := do
  if let some d := r.roots.findSome? fun id => (f.formal id).filter (·.clause.kind == .read) then
    let origin := (assignment f.func.head.weight atWrite f.func.head.body).getD atWrite
    return ← reject d.clause.atClause [origin] "contract-read"
  if !r.writable then return ← reject atWrite [] "binding-slice"

def Frame.retire (s : Frame) (f : Spec) (p : Site) (r : Reference)
    (forwarded := false) : Check Frame := do
  if !r.whole then return ← reject p
  let [id] := r.roots | outside
  if let some endAt := s.ended.lookup id then return ← reject r.use [endAt]
  if let some d := f.formal id then
    if d.clause.kind.borrow then return ← mismatch d
    if forwarded && d.clause.kind == .consume then return ← outside
  return {s with ended := (id,p)::s.ended}

-- Whitespace, comments and deferred cleanup change the distance
-- between the delete token and its argument. Use the token position.
def operand : Nat → Site → List Node → Option Site
  | 0,_,_ => none
  | n+1,p,nodes => nodes.findSome? fun x =>
    if x.text == "(" && x.site.2.2 == p.2.2 then
      match x.body with
      | [name] => some name.site
      | _ => none
    else if x.text == "{" then operand n p x.body else none

def Frame.release (s : Frame) (f : Spec) (p slot : Site) : Check Frame := do
  let .header r ← obtain? (s.cells.lookup slot) | outside
  -- An explicit delete names its operand inside the call expression.
  let pos := if p == slot then p else (operand f.func.head.weight p f.func.head.body).getD p
  s.retire f p {r with use := pos}

def Frame.unwind (s : Frame) (f : Spec) (base : List (Site × Site)) : Check Frame := do
  require (base <:+ s.pending)
  let toRun := s.pending.take (s.pending.length - base.length)
  toRun.foldlM (fun next (p,slot) => do
    let .header r ← obtain? (next.cells.lookup slot) | outside
    if r.roots.any (fun id => (next.ended.lookup id).isSome) then return ← reject p
    next.release f p slot) {s with pending := base}

end Production.Standard.Contracts
