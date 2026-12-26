import P3GeneralOperands
import P3GeneralOption

/- A Boolean optional producer supplies its whole result pack once.
   Only the selected branch can evaluate a fallback or exit the caller.
   Discards remove corresponding positions on both paths. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

def isDiscard (xs : Terms) := xs.map Calls.Node.text == ["_"]

def keep {α : Type} (values : List α) (mask : List Bool) : List α :=
  (values.zip mask).filterMap fun (v,skip) => if skip then none else some v

-- No implicit initializer is fabricated for a discarded default.
def onMiss (s : Scope) (parse : Reader) (types : List Abi) (skip : List Bool)
    (rhs : Terms) : Option Expr := do
  let terms ← if types.length == 1 then some [rhs] else do
    let [list] := rhs | none
    guard (list.text == "(")
    pure (Choice.elements list.body)
  guard (terms.length == types.length && !types.isEmpty)
  let rows ← (terms.zip types).mapM fun (ts,t) => do
    if isDiscard ts then return none
    let e ← expect parse t ts
    guard ((← s.typeOf e) == t)
    return some (t,e)
  guard (Optional.matchesMask types skip (rows.map fun row => row.map Prod.fst))
  return .list (rows.filterMap fun row => row.map Prod.snd)

-- A false status exits before the consuming expression. Preserve the
-- current named prefix, publish false in the final slot, then unwind.
def leaveOnMiss (s : Scope) (p : Site) (status : Expr) : Option Expr := do
  let outputs := s.here.head.outputs
  guard ((← outputs.getLast?).type == .base .bool)
  let slots : List Expr := outputs.filterMap (fun r => r.binder.map fun b => Resolved.Tree.name (b.2,[]))
  if slots.isEmpty then
    guard (outputs.length == 1)
    return .ret p [status]
  guard (slots.length == outputs.length)
  let kept := slots.dropLast.map fun slot => Resolved.Tree.primitive p Operation.load [slot]
  return .namedReturn p slots (kept ++ [status])

def failureAt (s : Scope) (p : Site) (lhs : Terms) : Option Expr := do
  let loc ← Calls.region lhs
  let raw := s.here.catalogue.source
  guard (loc.1 == s.here.head.key.1.1 && loc.2.2 ≤ raw.length)
  let spelling ← ThorFrontLex.decode ((raw.take loc.2.2).drop loc.2.1)
  return .trapAt p (Optional.panicMessage spelling s.here.symbol "false")

def statusBranch (keys : List Callee) (producer ok bad : Expr) (flag : Callee) : Expr :=
  .local (keys ++ [flag]) producer (.conditional (.name flag) ok bad)

def optional (s : Scope) (parse : Reader) (terms : Terms)
    (mask : Option (List Bool)) : Option Expr := do
  let lhs := terms.takeWhile (!Calls.Results.keyword ·)
  let op::rhs := terms.drop lhs.length | none
  let p ← Calls.region terms
  let producer := demandPair (← (parse none lhs).bind Operand.tree)
  let pack ← s.pack producer
  guard ((← pack.getLast?) == .value (.base .bool))
  let payload ← pack.dropLast.mapM fun k => do
    let .value t := k | none
    return t
  let skip := mask.getD (List.replicate payload.length false)
  guard (skip.length == payload.length)
  -- Synthetic names are local to the operator occurrence. Each
  -- position uses a different substitution, including repeated types.
  let keys : List Callee := (List.range payload.length).map fun i =>
    (op.site,[(toString i,⟨"slot",[],[]⟩)])
  let flag : Callee := (op.site,[])
  let ok : Expr := .list ((keep keys skip).map Resolved.Tree.name)
  let bad ← match op.text,rhs with
    | "or_else",_ => onMiss s parse payload skip rhs
    | "or_panic",[] => failureAt s p lhs
    | "or_return",[] => leaveOnMiss s p (.name flag)
    | _,_ => none
  return statusBranch keys producer ok bad flag

end Production.Standard.General.Reference.Surface
