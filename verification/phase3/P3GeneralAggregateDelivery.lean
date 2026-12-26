import P3GeneralDelivery
import P3GeneralGeneric

/- Independent delivery of inline records. The caller may receive
   freshly constructed headers, a whole local result, or a complete
   result forwarded from another checked activation. No caller argument
   enters the local ownership environment. -/
namespace Production.Standard.General.Reference.Surface.RecordDelivery
open PartC Resolved.Core
set_option autoImplicit false

abbrev Keys := List Callee
abbrev Bindings := List (Callee × Callee)

def managed (c : Calls.Catalogue) (ty : Abi) : Option Bool := do
  if ty == .base .slice || ty == .protectedSlice then return true
  if let some (shape,_) := Records.split ty then
    if !(← Records.slots c (c.records.length+1) shape).isEmpty then return true
  Records.carriesText c ty

-- One debt per new binder. A whole copy aliases that debt. When a set
-- of owners is moved into a new record, all earlier aliases lose their
-- separate claim. Keep the list until checking multiplicity.
def due (bs : Bindings) : Keys := (bs.map Prod.snd).eraseDups

def settles (bs : Bindings) (used : Keys) : Bool :=
  decide used.Nodup && (due bs).all used.contains && used.all (due bs).contains

def rebind (bs : Bindings) (k : Callee) (used : Keys) : Option Bindings := do
  guard (decide used.Nodup && used.all (due bs).contains)
  return (k,k)::bs.filter (fun x => !used.contains x.2)

structure Context where
  catalogue : Calls.Catalogue
  delivery : Delivery.Table
  records : Keys

-- Value-only subexpressions may observe data but cannot consume
-- owners, introduce a live result debt or change a header binding.
mutual
def plain (c : Context) : Expr → Bool
  | .name _ | .literal _ => true
  | .list args => plainArgs c args
  | .primitive _ op args =>
    match op with
    | .promoteFields .. | .disposeField _ | .release | .retire | .scopedOwner | .dynamic _
    | .makeView | .cloneView | .sortedView | .buildText | .cloneText | .exactOp _
    | .replaceView _ => false
    | _ => plainArgs c args
  | .direct _ key args => !c.delivery.slices.contains key && plainArgs c args
  | .conditional a b d => plain c a && plain c b && plain c d
  | _ => false
def plainArgs (c : Context) : List Expr → Bool
  | [] => true
  | x::xs => plain c x && plainArgs c xs
end

def nameOf : Expr → Option Callee
  | .name key => some key
  | .primitive _ .load [v] | .primitive _ (.localCell _) [v]
  | .primitive _ (.ascribe _) [v] | .primitive _ (.seal _) [v] => nameOf v
  | _ => none

-- Record construction preserves initializer order. Each supplied
-- reference field has its own derivation. Omitted fields start nil.
-- A direct recursive edge is conditional on the same check for every
-- eligible body in the resolved graph, including unused branches.
mutual
def owners (c : Context) (bs : Bindings) : Expr → Option Keys
  | .name k => (bs.lookup k).map (fun origin => [origin])
  | .literal (.data (.record v)) =>
    if Calls.chunk (.record v) == some [] then some [] else none
  | .primitive _ (.initialize ty) [] => do
    guard (← managed c.catalogue ty)
    return []
  | .primitive _ (.promoteFields ..) [result] =>
    -- Only promotion supplies distinct caller storage for repetitions.
    (owners c bs result).map List.eraseDups
  | .primitive _ (.record shape fs) args => do
    guard (← managed c.catalogue (.base (.record shape)))
    members c bs fs args
  | .primitive _ (.localCell _) [x] | .primitive _ .load [x]
  | .primitive _ (.ascribe _) [x] | .primitive _ (.seal _) [x] => owners c bs x
  | .primitive _ .makeView args | .primitive _ .cloneView args
  | .primitive _ .sortedView args | .primitive _ .cloneText args
  | .primitive _ .buildText args => if plainArgs c args then some [] else none
  | .direct _ key args =>
    if (c.records.contains key || c.delivery.creators.contains key) && plainArgs c args
    then some [] else none
  | .conditional test yes no => do
    guard (plain c test)
    let a ← owners c bs yes
    let b ← owners c bs no
    guard (a.all b.contains && b.all a.contains)
    return a
  | _ => none
def members (c : Context) (bs : Bindings) : List Calls.Field → List Expr → Option Keys
  | [],[] => some []
  | f::fs,x::xs => do
    let part ← if ← managed c.catalogue (Records.fieldAbi f.ty) then owners c bs x
      else if plain c x then some [] else none
    return part ++ (← members c bs fs xs)
  | _,_ => none
end

def bind (c : Context) (bs : Bindings) (k : Callee) (init : Expr) : Option Bindings := do
  if let some old := (nameOf init).bind (fun k => bs.lookup k) then return (k,old)::bs
  -- An initialized result slot has no debt before the first return.
  if let .primitive _ (.localCell _) [.primitive _ (.initialize _) []] := init then return bs
  if let some used := owners c bs init then return ← rebind bs k used.eraseDups
  guard (plain c init)
  return bs

def delivered (c : Context) (bs : Bindings) (v : Expr) : Bool :=
  (owners c bs v).any (settles bs)

-- The continuation is the obligation on fallthrough, never evidence
-- for a return. A new owner may leave the block only through a checked
-- return. Scalar element writes preserve the header and its identity.
def exits (c : Context) (bs : Bindings) (fallthrough : Bool) : Expr → Bool
  | .ret _ [v] | .namedReturn _ _ [v] => delivered c bs v
  | .trapAt .. => true
  | .local [k] init body =>
    match bind c bs k init with
    | some next => exits c next (due next == due bs && fallthrough) body
    | none => false
  | .ensure body (.primitive _ .retire [.name _]) => exits c bs fallthrough body
  | .thenDo a b => exits c bs (exits c bs fallthrough b) a
  | .conditional test yes no =>
    plain c test && exits c bs fallthrough yes && exits c bs fallthrough no
  | .assign _ [.primitive _ (.subscript _ .item) xs] [rhs] =>
    fallthrough && plainArgs c xs && plain c rhs
  | e => fallthrough && plain c e

def catalogueAt (hs : Table) (d : Decl) : Option Calls.Catalogue :=
  (hs.find? (fun row => row.2.matchesContext d.head.key)).map (·.2.catalogue)

def candidate (hs : Table) (d : Decl) : Option Bool := do
  if !d.head.signature.results.any Records.includesRecord then return false
  let c ← catalogueAt hs d
  let mut nested := false
  for t in d.head.signature.results do
    if Records.includesRecord t then
      if (Records.split t).isNone then continue
      if ← managed c t then nested := true
  return nested

def check (hs : Table) (ds : Files) : Bool := Id.run do
  let some flags := ds.flatten.mapM (candidate hs) | return false
  let receiving := (ds.flatten.zip flags).filterMap fun (d,f) => if f then some d else none
  let keys := receiving.map (·.head.key)
  let pureKeys := (receiving.filter (·.head.pureFn)).map (·.head.key)
  return Delivery.checkedWith ds keys fun t d =>
    d.head.signature.results.length == 1 &&
    (catalogueAt hs d).any fun c => exits ⟨c,t,pureKeys⟩ [] false d.body

end Production.Standard.General.Reference.Surface.RecordDelivery
