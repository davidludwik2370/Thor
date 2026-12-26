import P3CallExpr

/- Ownership judgments for a checked function. A distinct allocation or
   call site is a fresh identity. A loop may repeat only when the
   back edge restores the abstract ownership state at its head. A dynamic
   activation uses the generation in the shared heap, never this static
   identity. When a shape is outside the judgment we leave it to the
   remaining source rules. In particular absence of a derivation is
   never a successful cleanup or a diagnostic. -/
namespace Production.Standard.Calls.Owners
open PartC
set_option autoImplicit false

inductive Kind where
  | plain
  | emptyText
  | input (binder : Site)
  | whole (source : Site)
  | part (source atView : Site)
  deriving DecidableEq

structure Claim where
  origin : Site
  name : Option Site
  released : Option Site := none
  deriving DecidableEq

structure Ledger where
  cells : List (Site × Kind) := []
  stack : List Kind := []
  claims : List Claim := []
  pending : List (Site × Site) := []
  issue : Option Cause := none
  closed : Bool := false

def ownsResult (ty : Option Ty) := ty == some .slice || ty == some (.info .text)

def initial (h : Header) : Ledger :=
  {cells := h.params.map fun (_,b) =>
    (b.atName,if ownsResult (some b.ty) then .input b.atName else .plain)}

def Ledger.find (s : Ledger) (id : Site) := s.claims.find? (·.origin == id)

def Ledger.change (s : Ledger) (c : Claim) : Ledger :=
  {s with claims := c :: s.claims.filter (·.origin != c.origin)}

def Ledger.fresh (s : Ledger) (p : Site) (name : Option Site) : Option Ledger := do
  guard (s.find p).isNone
  let next := s.change ⟨p,name,none⟩
  return match name with
    | none => {next with stack := .whole p :: s.stack}
    | some n => {next with cells := (n, .whole p) :: s.cells}

def Ledger.live (s : Ledger) : Kind → Bool
  | .plain | .emptyText | .input _ => true
  | .whole p | .part p _ => (s.find p).any fun c => c.released.isNone

def Ledger.bind (s : Ledger) (slot : Site) : Option Ledger := do
  let v::rest := s.stack | none
  let next := {s with cells := (slot,v)::s.cells,stack := rest}
  if let .whole p := v then
    let c ← s.find p
    guard c.released.isNone
    if c.name.isNone then return next.change {c with name := some slot}
  return next

-- A registration carries the identity of a variable. There is no
-- ownership credit until the cleanup actually consumes a live owner.
def Ledger.release (s : Ledger) (use slot : Site) : Option Ledger := do
  if s.cells.lookup slot == some .emptyText then return s
  let some (.whole p) := s.cells.lookup slot | none
  let c ← s.find p
  guard c.released.isNone
  return s.change {c with released := some use}

def Ledger.drain (s : Ledger) (outer : List (Site × Site)) : Option Ledger := do
  let count := s.pending.length - outer.length
  guard (s.pending.drop count == outer)
  (s.pending.take count).foldlM (fun a (use,slot) => a.release use slot)
    {s with pending := outer}

-- Check the captured result only after cleanup of every exited scope.
def leaves (c : Claim) (owner : Option Site) :=
  c.name.isSome && c.released.isNone && owner != some c.origin

def Ledger.discharge (s : Ledger) (owner : Option Site) : Ledger :=
  match s.claims.find? (fun c => leaves c owner) with
  | some c => {s with issue := some ⟨"check","fn-named",c.name.getD c.origin,[]⟩}
  | none => {s with closed := true}

def Ledger.exit (s : Ledger) (resultAt atExit : Site) : Option Ledger := do
  let [v] := s.stack | none
  match v with
  | .plain | .emptyText => return s.discharge none
  | .input binder =>
    return {s with issue := some ⟨"check","fn-result",resultAt,[binder]⟩}
  | .part _ atView =>
    return {s with issue := some ⟨"check","fn-result",resultAt,[atView]⟩}
  | .whole p =>
    let c ← s.find p
    if let some cleanup := c.released then
      return {s with issue := some ⟨"check","storage-clean",atExit,[cleanup,c.origin]⟩}
    return s.discharge (some p)

-- A pure helper receives only loans. It may return its own owner.
-- This summary is usable only in a package where every body is checked.
def borrowCall (s : Ledger) (out : Option Ty) (p : Site) (count : Nat) : Option Ledger := do
  guard (count ≤ s.stack.length &&
    (s.stack.take count).all s.live)
  -- A nested owner used only as an actual needs the scratch
  -- lifetime rules. Do not let it survive as an untracked owner.
  guard ((s.stack.take count).all fun v => match v with
    | .whole site | .part site _ => (s.find site).any (·.name.isSome)
    | _ => true)
  let next := {s with stack := s.stack.drop count}
  if ownsResult out then next.fresh p none
  else if out.isNone then return next
  else return {next with stack := .plain::next.stack}

def call (s : Ledger) (h : Header) (p : Site) (count : Nat) : Option Ledger := do
  guard (h.pureFn && h.params.length == count)
  borrowCall s h.result p count

def simple (t : Table) (h : Header) (s : Ledger) : Step → Option Ledger
  | .read _ slot => do
    let k ← s.cells.lookup slot
    return {s with stack := k::s.stack}
  -- A known empty literal has no backing to borrow. An allocated
  -- string of length zero still has a claim, as does a call result
  -- whose provenance is unknown here.
  | .push (.record value) =>
    let empty := value.ty == "string" && value.bits.isEmpty && value.references.isEmpty
    some {s with stack := (if empty then .emptyText else .plain)::s.stack}
  | .push _ => some {s with stack := .plain::s.stack}
  | .arrange ps => do return {s with stack := ← Parallel.arrange ps s.stack}
  | .patch .. | .discard => do
    let .plain::rest := s.stack | none
    return {s with stack := rest}
  | .bind _ slot => s.bind slot
  | .format (.literal p) => do
    if let .emptyText::_ := s.stack then return s
    let .plain::rest := s.stack | none
    return {s with stack := .input p :: rest}
  | .format (.finish p n _) => do
    guard (n ≤ s.stack.length && (s.stack.take n).all (fun k => k == .plain || k == .emptyText))
    {s with stack := s.stack.drop n}.fresh p none
  | .format action => do
    guard (action.arity ≤ s.stack.length && (s.stack.take action.arity).all s.live)
    return {s with stack := .plain :: s.stack.drop action.arity}
  | .create p slot _ => do
    if p == slot then
      let next ← s.fresh p none
      return {next with stack := s.stack, cells := (slot,.whole p)::s.cells}
    s.fresh p (some slot)
  | .free p slot later => do
    if let some (.input _) := s.cells.lookup slot then
      return {s with issue := some ⟨"check","fn-input",p,[]⟩}
    if later then return {s with pending := (p,slot)::s.pending}
    s.release p slot
  | .gather p op => do
    guard (op.arity ≤ s.stack.length && (s.stack.take op.arity).all s.live)
    let rest := {s with stack := s.stack.drop op.arity}
    if let .seal _ := op then rest.fresh p none
    else if op.result then return {rest with stack := .plain::rest.stack}
    else return rest
  | .series p op => do
    guard (op.arity ≤ s.stack.length && (s.stack.take op.arity).all s.live)
    let rest := {s with stack := s.stack.drop op.arity}
    if op.allocates then rest.fresh p none
    else return {rest with stack := .plain::rest.stack}
  | .measure => do
    let _::tail := s.stack | none
    return {s with stack := .plain::tail}
  | .pick atView form _ => do
    guard ((s.stack.take form.arity).all (· == .plain))
    let k::tail := s.stack.drop form.arity | none
    guard (s.live k)
    let view ← match form,k with
      | _,.input n => some (.input n)
      | .item,_ => some k
      | _,.whole p | _,.part p _ => some (.part p atView)
      | _,.plain | _,.emptyText => none
    return {s with stack := view::tail}
  | .view atView => do
    let k::tail := s.stack | none
    let view ← match k with
      | .input n => some (.input n)
      | .whole p | .part p _ => some (.part p atView)
      | .plain | .emptyText => none
    guard (s.live k)
    return {s with stack := view :: tail}
  | .load _ => do
    let k::tail := s.stack | none
    guard (s.live k)
    return {s with stack := .plain :: tail}
  | .store use => do
    let .plain::k::tail := s.stack | none
    guard (s.live k)
    match k with
    | .whole _ | .part .. => return {s with stack := tail}
    | .input _ => return {s with issue := some ⟨"check","fn-input",use,[]⟩}
    | _ => none
  | .negate | .project _ | .finishSwitch _ | .openFields .. => some s
  | .duplicate => do
    let .plain::_ := s.stack | none
    return {s with stack := .plain::s.stack}
  | .interval _ => do
    let .plain::.plain::.plain::tail := s.stack | none
    return {s with stack := .plain::tail}
  | .reduce _ count _ => do
    guard (count ≤ s.stack.length && (s.stack.take count).all (· == .plain))
    return {s with stack := .plain :: s.stack.drop count}
  | .binary _ | .arithmetic .. => do
    let .plain::.plain::tail := s.stack | none
    return {s with stack := .plain::tail}
  | .construct _ fields => do
    guard (fields.length ≤ s.stack.length)
    return {s with stack := .plain :: s.stack.drop fields.length}
  | .indirect p a checked => do
    guard (a.pureFn && checked && s.stack[a.inputs.length]? == some .plain)
    borrowCall s (a.result.map Port.type) p (a.inputs.length+1)
  | .call p key n => do
    let (_,callee) ← t.find? fun (_,f) => f.symbol == key
    call s callee p n
  | .generic p key actual => do
    let (_,callee) ← t.find? fun (_,f) => f.symbol == key
    call s (← specialize callee actual).head p actual.length
  | .leave p => do
    -- A text result with no provenance is outside this judgment.
    guard (h.result != some (.info .text) || s.stack != [.plain])
    (← s.drain []).exit h.resultAt p
  | _ => none

-- Only the formal slot has parameter semantics. A nearer declaration
-- can have the same name, and a promoted path can have a different one.
def parameterSlot (h : Header) (p : Site) :=
  h.params.any fun formal => formal.2.atName == p

-- A fixed parameter may designate writable storage. Only an
-- explicit #ro on it makes that path read-only. A local fixed
-- binding protects its view independently of any other aliases.
def guarded (c : Check) (slot : Site) :=
  c.locals.any (fun (_,v) => v.atName == slot && v.ty == .slice && v.fixed &&
    (!parameterSlot c.here slot || v.permission == .readOnly))

def protectedAt (c : Check) (slot : Site) :=
  if guarded c slot then some ((c.readOnlyOrigins.lookup slot).getD [slot]) else none

-- A runtime barrier changes the stage, not the mutability of the
-- result. Follow only value-producing reads. An argument to a checked
-- factory cannot make its independently allocated result read-only.
mutual
  def originStep (c : Check) : Step → Option (List Site)
    | .read _ slot => protectedAt c slot
    | .retained _ inner => readOrigin c inner
    | _ => none
  def readOrigin (c : Check) : List Step → Option (List Site)
    | [x] => originStep c x
    | [.read _ slot,.view _] => protectedAt c slot
    | .read _ slot::rest =>
      match rest.getLast? with
      | some (.pick _ (.range ..) _) => protectedAt c slot
      | _ => none
    | _ => none
end

def Ledger.finished (s : Ledger) := s.closed || s.issue.isSome

-- A return has already drained every enclosing scope. Fallthrough
-- discharges exactly the prefix registered inside the current block.
def closeScope (before after : Ledger) : Option Ledger :=
  if after.finished then some after else after.drain before.pending

-- The view of every pre-existing slot must be the same at the head
-- of the next iteration. Compare only visible bindings. Locals cease
-- to be visible on the back edge. Allocations repeated at a site need
-- a separate generation proof and are left to the wider judgment.
def stable (entry last : Ledger) : Bool :=
  !last.finished && last.stack == entry.stack && last.pending == entry.pending &&
    last.claims == entry.claims && entry.cells.all (fun (slot,_) =>
      last.cells.lookup slot == entry.cells.lookup slot)

def repeatable (entry : Ledger) (paths : List Ledger) : Bool :=
  !paths.isEmpty && paths.all (fun last =>
    last.issue.isNone && (last.closed || stable entry last))

def walk (t : Table) (h : Header) : Nat → List Step → Ledger → Option (List Ledger)
  | 0,_,_ => none
  | n+1,xs,init => xs.foldlM (fun states k => do
    let paths ← states.mapM fun s => do
      if s.finished then return [s]
      match k with
      | .candidate _ _ _ _ inner | .retained _ inner => walk t h n inner s
      | .branch _ yes no =>
        let .plain::tail := s.stack | none
        let outer := {s with stack := tail}
        let a ← walk t h n yes outer
        let b ← walk t h n no outer
        -- Any issue on just one syntactic edge needs a separate
        -- reachability judgment. Success requires both edges clean.
        guard ((a ++ b).all (·.issue.isNone))
        (a ++ b).mapM (closeScope outer)
      | .short _ rhs =>
        let .plain::tail := s.stack | none
        let taken ← walk t h n rhs {s with stack := tail}
        guard (!taken.isEmpty && taken.all (stable s))
        return [s]
      | .loop _ test body =>
        let conditions ← walk t h n test s
        guard (!conditions.isEmpty && conditions.all (stable {s with stack := .plain::s.stack}))
        let paths ← walk t h n body s
        let exits ← paths.mapM (closeScope s)
        guard (repeatable s exits)
        -- The zero-trip edge and every normal condition exit have the
        -- same obligations. Keep every possible early return separately.
        return s :: exits.filter (·.closed)
      | _ => return [← simple t h s k]
    return paths.flatten) [init]

mutual
  def storageStep (t : Table) : Step → Bool
    | .gather .. | .series .. | .scan .. | .format .. | .create .. | .load .. | .measure | .pick .. | .free .. | .store .. | .view _ => true
    | .indirect _ a _ => ownsResult (a.result.map Port.type) || a.inputs.contains .slice
    | .call _ k _ | .generic _ k _ => t.any fun (_,f) => f.symbol == k && ownsResult f.result
    | .branch _ a b | .loop _ a b | .again _ a b => storage t a || storage t b
    | .required _ _ _ xs | .candidate _ _ _ _ xs | .retained _ xs | .short _ xs => storage t xs
    | _ => false
  def storage (t : Table) : List Step → Bool
    | [] => false
    | k::ks => storageStep t k || storage t ks
end

def judge (t : Table) (h : Header) (code : List Step) : Option (List Cause) := do
  if !h.pureFn || (!ownsResult h.result && !h.params.any (·.2.ty == .slice) &&
      !storage t code) then return []
  let paths ← walk t h h.weight code (initial h)
  guard (!paths.isEmpty && paths.all Ledger.finished)
  let issues := paths.filterMap Ledger.issue
  guard (issues.isEmpty || paths.length == 1)
  return issues

end Production.Standard.Calls.Owners
