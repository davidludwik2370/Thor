import P3ContractFrame

/- Calls are checked by substitution of references, never by copying
   callee locals into the caller. Recursion needs no call-depth budget.
   The module checks each promised body in addition to every call. -/
namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

structure Actual where
  demand : Demand
  ref : Reference

def actuals (callee : Spec) (args : List Item) : Check (List Actual) := do
  require (args.length == callee.func.head.params.length)
  let selected ← callee.inputs.mapM fun d => do
    let some ((_,_),.header r) :=
      (callee.func.head.params.zip args).find? (fun a => a.1.2.atName == d.input.binder) | outside
    return Actual.mk d r
  return selected

-- The same read/write pair may select one allocation. If either side
-- is linear the allocation has to differ, even for non-overlapping views.
def clashes (xs : List Actual) : Bool :=
  xs.any fun a => a.demand.clause.kind.linear &&
    xs.any (fun b => a.demand.input.binder != b.demand.input.binder && overlap a.ref.roots b.ref.roots)

def prepare (caller : Spec) (site : Site) (xs : List Actual) (s : Frame) : Check Frame := do
  if clashes xs then return ← reject site
  xs.foldlM (fun prior a => do
    let k := a.demand.clause.kind
    let next ← prior.touch a.ref (k == .exclusive)
    if k == .write || k == .exclusive then mayWrite caller a.ref site
    -- Two ordinary formals may refer to one caller allocation. Their
    -- distinct binder sites are not evidence of an exclusive loan.
    if k == .exclusive then
      require (a.ref.roots.all fun key => (caller.formal key).all fun src =>
        src.clause.kind.linear)
    if (k == .consume || k == .take) && !a.ref.whole then return ← reject site
    require (a.demand.destination.isNone && k != .drain)
    return next) s

def applyMoves (caller : Spec) (site : Site) (xs : List Actual) (flag : Bool)
    (s : Frame) : Check Frame :=
  xs.foldlM (fun prior a =>
    if a.demand.moves flag then prior.retire caller site a.ref (a.demand.clause.kind == .take)
    else pure prior) s

def Frame.received (s : Frame) (site : Site) :=
  {s.push (owner site) with debts := site::s.debts}

def returnView (s : Frame) (site : Site) (args : List Actual)
    (sources : List Component) : Check Frame := do
  let possible ← sources.mapM fun v => obtain? (args.find? (·.demand.input == v))
  let ids := (possible.flatMap (·.ref.roots)).eraseDups
  let mutable := possible.all (·.ref.writable)
  let exclusive := possible.any (·.demand.clause.kind == .exclusive)
  -- The result of an exclusive borrow remains exclusive through
  -- projections and through an ordinary forwarding helper.
  let inherited := possible.any fun a => s.loans.any fun loan =>
    some loan.id == a.ref.loan && loan.exclusive
  let r : Reference := ⟨ids,false,mutable,site,none⟩
  s.derive r site (exclusive || inherited)

-- A direct Boolean selector can narrow a multi-origin promise.
-- Use resolved binder identities on both sides. An unknown selector,
-- a different computation or either unlisted arm keeps the full set.
def selectSources (callee : Spec) (values : List Item) (sources : List Component) :
    List Component := Id.run do
  let [.read _ test,.branch _ [.read _ yes,.leave _] [],.read _ no,.leave _] :=
    callee.func.code | return sources
  let some ((_,_),.truth result) :=
    (callee.func.head.params.zip values).find? (fun x => x.1.2.atName == test) | return sources
  let some left := sources.find? (·.binder == yes) | return sources
  let some right := sources.find? (·.binder == no) | return sources
  return [if result then left else right]

def deliver (callee : Spec) (site : Site) (values : List Item) (args : List Actual)
    (flag : Bool) (s : Frame) : Check Frame := do
  match callee.func.head.result with
  | none => return s
  | some .slice =>
    match callee.promise with
    | some ⟨_,_,.view sources⟩ => returnView s site args (selectSources callee values sources)
    | some ⟨_,_,.owned⟩ => return s.received site
    | none =>
      require callee.func.head.pureFn
      return s.push (owner site)
  | some .bool => return s.push (if callee.guarded then .truth flag else .scalar)
  | _ => return s.push .scalar

def invoke (env : Table) (caller : Spec) (site : Site) (key : String) (arity : Nat)
    (s : Frame) : Check (List Frame) := do
  let callee ← obtain? (env.lookup key)
  require (arity ≤ s.stack.length)
  let values := (s.stack.take arity).reverse
  let args ← actuals callee values
  let before := {s with stack := s.stack.drop arity}
  -- Recheck after argument evaluation. A later argument could have
  -- retired an earlier reference before activation began.
  let ready ← values.foldlM (fun t v => match v with
    | .header r => t.touch r
    | _ => pure t) before
  let checked ← prepare caller site args ready
  let outcomes := if callee.guarded then [false,true] else [false]
  outcomes.mapM fun flag => do
    let after ← applyMoves caller site args flag checked
    deliver callee site values args flag after

-- A borrowed result must be a subview of a permitted source. Every
-- source identity in a joined view has to be in the promise. Captured
-- headers are checked after scope cleanup.
def outgoing (f : Spec) (s : Frame) (p : Site) : Check Frame := do
  let some promise := f.promise | return s
  let [.header r] := s.stack | outside
  if r.roots.any (fun id => (s.ended.lookup id).isSome) then
    return ← reject f.block [] (label promise.clause.kind)
  let checked ← s.touch r
  match promise.origin with
  | .view inputs =>
    if r.roots.isEmpty || !r.roots.all (fun id => inputs.any (·.binder == id)) then
      return ← reject r.use [] "contract-return-view"
    return checked
  | .owned =>
    if !r.whole then
      if let [id] := r.roots then
        if let some d := f.formal id then return ← mismatch d
      return ← reject p [] "contract-return-owned"
    let [id] := r.roots | outside
    if let some d := f.formal id then
      if d.clause.kind != .take then return ← mismatch d
    checked.retire f p r true

def honors (d : Demand) (answer : Bool) (s : Frame) :=
  (s.ended.lookup d.input.binder).isSome == d.moves answer

def close (f : Spec) (s : Frame) (site : Site) : Check Frame := do
  require (s.stack.length == (if f.func.head.result.isSome then 1 else 0))
  let checked ← outgoing f (← s.unwind f []) site
  -- Conditional effects are compared across all the exits together.
  for d in f.inputs do
    if d.clause.test.isNone && !honors d false checked then return ← mismatch d
  if let some leak := checked.debts.find? (fun id => (checked.ended.lookup id).isNone) then
    return ← reject leak [] "contract-return-owned"
  return {checked with closed := true}

end Production.Standard.Contracts
