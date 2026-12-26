import P3GeneralTyped

/- Result provenance after lexical and call resolution. A writable
   header can still be a borrow. A forwarded result can be independent
   even when one of its arguments has pending lexical cleanup. Keep
   origin, access permission and liveness as separate judgments. -/
namespace Production.Standard.General.Resolved.Core.Delivery
open PartC
set_option autoImplicit false

abbrev Keys := List Callee

structure Result where
  -- Every normally produced result comes directly from construction
  -- or a qualifying callee. This is deliberately stronger than "could
  -- be independent". Even a writable parameter fails that test.
  constructed : Bool := false
  scheduled : Bool := false
  -- No standalone owning result in this expression needs accounting.
  plain : Bool := true

-- Moving an allocation through a local variable requires a common
-- binder on every return. A subview or another variable cannot settle
-- this obligation. No header reassignment is admitted on this route.
inductive Transfer where
  | absent
  | single (key : Callee)
  | other
  deriving BEq

def Transfer.merge : Transfer → Transfer → Transfer
  | .absent,x | x,.absent => x
  | .single a,.single b => if a == b then .single a else .other
  | _,_ => .other

structure Report where
  value : Result := {}
  escapes : Bool := false
  directReturns : Bool := true
  transfer : Transfer := .absent

def Result.choice (x y : Result) : Result :=
  ⟨x.constructed && y.constructed,x.scheduled || y.scheduled,x.plain && y.plain⟩

-- Every retained branch contributes its return sites, including an
-- early return preceding another expression or a deferred action.
def combine (x y : Report) (v : Result) : Report :=
  ⟨v,x.escapes || y.escapes,x.directReturns && y.directReturns,x.transfer.merge y.transfer⟩

def join (x y : Report) := combine x y (x.value.choice y.value)

def sequential (x y : Report) :=
  combine x y {y.value with constructed := x.value.plain && y.value.constructed,
                            plain := x.value.plain && y.value.plain}

def propagate (x : Report) (carries : Bool) : Report :=
  {x with value := ⟨false,carries && x.value.scheduled,x.value.plain⟩}

def create (x : Report) : Report :=
  {x with value := ⟨x.value.plain,false,false⟩}

def deliver (x : Report) : Report :=
  let result := x.value
  ⟨{plain := result.plain || result.constructed},
    x.escapes || result.scheduled,x.directReturns && result.constructed,.other⟩

def bindResult (names : Keys) (init body : Report) : Report :=
  let ordinary := sequential init body
  if let [k] := names then
    if init.value.constructed && body.transfer == .single k && !body.escapes then
      -- The initializer is paid for by this return. Keep other debts.
      {ordinary with value := body.value, directReturns := init.directReturns, transfer := .other}
    else ordinary
  else ordinary

def prim (op : Operation) (args : Report) : Report :=
  match op with
  | .integerSet | .makeRows _ | .makeView | .cloneView | .sortedView | .dynamic .make | .buildText | .cloneText
  | .exactOp .toText => create args
  -- The lexical release pays for this construction. It cannot settle
  -- an unrelated debt or make the scheduled result transferable.
  | .scopedOwner => {args with value := ⟨false,true,args.value.constructed⟩}
  | .disposeField _ | .release | .retire => {propagate args false with transfer := .other}
  | .parseSigned _ | .renderField .. | .length | .sumView | .copyView | .observe _ | .dynamic .capacity
  | .dynamic (.append _) | .dynamic .pop => propagate args false
  | _ => propagate args true

structure Table where
  creators : Keys
  slices : Keys

def call (t : Table) (key : Callee) (args : Report) :=
  if t.creators.contains key then create args else
    let v := propagate args true
    if t.slices.contains key then {v with value := {v.value with plain := false}} else v

def inside (pending names : Keys) (x : Report) : Keys :=
  if x.value.scheduled then names ++ pending else pending

-- Sufficient lexical cleanup rule. A read of the length, a formatted
-- field or a clone consumes the header without propagating it. Do not
-- look through unknown operations, header copies, jumps or other
-- possible releases to find a later delete. Check both runtime arms.
inductive Access where
  | read
  | retired

mutual
def clearFor (k : Callee) (mode : Access) : Expr → Bool
  | .literal _ => true
  | .name key => key != k || (match mode with | .read => true | _ => false)
  | .primitive _ .retire [.name key] | .primitive _ .release [.name key] => key != k
  | .primitive _ .retire _ | .primitive _ .release _ => false
  | .primitive _ _ xs | .list xs => allClear k mode xs
  | .direct _ _ xs => allClear k mode xs
  | .conditional a b c => clearFor k mode a && clearFor k mode b && clearFor k mode c
  | .ret _ xs => allClear k mode xs
  | .thenDo a b | .local _ a b | .ensure a b => clearFor k mode a && clearFor k mode b
  | _ => false
def allClear (k : Callee) (mode : Access) : List Expr → Bool
  | [] => true
  | x::xs => clearFor k mode x && allClear k mode xs
end

-- Only an unconditional observation can precede a release. It may
-- produce a fresh value but may not retain any tracked header or
-- contain an exit that bypasses the cleanup.
mutual
def independent (aliases : Keys) : Expr → Bool
  | .literal _ => true
  | .name key => !aliases.contains key
  | .primitive _ .length [.name _] => true
  | .primitive _ (.localCell _) [v] | .primitive _ (.ascribe _) [v] => independent aliases v
  | .primitive _ .buildText xs => independentFields aliases xs
  | .primitive _ .cloneText [.name _] => true
  | _ => false
def independentFields (aliases : Keys) : List Expr → Bool
  | [] => true
  | .literal _::rest => independentFields aliases rest
  | .primitive _ (.renderField ..) [.name _,width]::rest =>
    independent aliases width && independentFields aliases rest
  | _ => false
end

def untouched (aliases : Keys) (mode : Access) (body : Expr) :=
  aliases.all fun k => clearFor k mode body

-- Header aliases share one debt. After an immediate delete no name
-- for this owner may occur in the remaining continuation. A defer
-- instead leaves all aliases available until unwind.
def settled (aliases : Keys) : Expr → Bool
  -- A lexical frame can surround the explicit delete. Retiring a
  -- different slot neither pays nor cancels this owner's obligation.
  | .ensure body (.primitive _ .retire [.name slot]) =>
    !aliases.contains slot && settled aliases body
  | .ensure body (.primitive _ .release [.name key]) =>
    if aliases.contains key then untouched aliases .read body else settled aliases body
  | .thenDo (.primitive _ .release [.name key]) body =>
    if aliases.contains key then untouched aliases .retired body else settled aliases body
  | .local [key] (.name source) body =>
    settled (if aliases.contains source then key::aliases else aliases) body
  | .local _ init body => independent aliases init && settled aliases body
  | .thenDo (.conditional test yes no) tail =>
    untouched aliases .read test && settled aliases yes && settled aliases no &&
      untouched aliases .retired tail
  | .conditional test yes no =>
    untouched aliases .read test && settled aliases yes && settled aliases no
  | _ => false

def paid (k : Callee) := settled [k]

-- Rebase a direct return through an unmodified header copy. An
-- initializer with an explicit release remains unavailable for return.
def localReport (names : Keys) (init body : Expr) (r rest : Report) : Report :=
  let normal := bindResult names r rest
  match names,init with
  | [k],.name source =>
    if rest.transfer == .single k then {normal with transfer := .single source} else normal
  | [k],_ =>
    if r.value.constructed && !r.value.plain && paid k body then
      sequential {r with value := {}} rest
    else normal
  | _,_ => normal

-- Keys identify declarations, including their specialization. A
-- multi-result temporary conservatively propagates ties to every
-- position. It cannot acquire an independent-result certificate.
mutual
def inspect (t : Table) (pending : Keys) : Expr → Report
  | .name k => {value := {scheduled := pending.contains k}}
  | .literal (.data (.record v)) =>
    {value := {constructed := Calls.chunk (.record v) == some []}}
  | .literal _ | .leave .. | .again .. | .fall .. => {}
  | .trapAt .. => {value := {constructed := true}}
  | .list xs => items t pending xs
  | .primitive _ op xs => prim op (items t pending xs)
  | .gather _ _ _ lo hi _ row =>
    create (join (join (inspect t pending lo) (inspect t pending hi)) (inspect t pending row))
  | .direct _ key xs => call t key (items t pending xs)
  | .callback _ _ f xs => propagate (join (inspect t pending f) (items t pending xs)) true
  | .assign _ lhs rhs => propagate (join (items t pending lhs) (items t pending rhs)) false
  | .thenDo a b => sequential (inspect t pending a) (inspect t pending b)
  | .local names init body =>
    let r := inspect t pending init
    localReport names init body r (inspect t (inside pending names r) body)
  | .ensure body cleanup => sequential (inspect t pending cleanup) (inspect t pending body)
  | .conditional test yes no =>
    sequential (inspect t pending test) (join (inspect t pending yes) (inspect t pending no))
  | .select _ arms absent => join (choices t pending arms) (inspect t pending absent)
  | .statementSwitch _ arms => propagate (choices t pending arms) false
  | .loop _ test body post =>
    propagate (join (inspect t pending test)
      (join (inspect t pending body) (inspect t pending post))) false
  | .label _ body => inspect t pending body
  | .ret _ xs =>
    let out := deliver (items t pending xs)
    match xs with
    | [.name k] => {out with transfer := .single k}
    | _ => out
  | .namedReturn _ lhs xs =>
    sequential (items t pending lhs) (deliver (items t pending xs))
def items (t : Table) (pending : Keys) : List Expr → Report
  | [] => {}
  | x::xs =>
    let first := inspect t pending x
    if xs.isEmpty then first else propagate (join first (items t pending xs)) true
def choices (t : Table) (pending : Keys) : List (Option Expr × Expr) → Report
  | [] => {value := {constructed := true}}
  | (none,body)::xs => join (inspect t pending body) (choices t pending xs)
  | (some test,body)::xs =>
    join (sequential (inspect t pending test) (inspect t pending body)) (choices t pending xs)
end

def slice (ty : Abi) := ty == .base .slice || ty == .protectedSlice

def requiresDelivery (ty : Abi) := (match ty with | .rows .. => true | _ => false) ||
  slice ty || ty == .dynamicInts false || ty == .base (.info .text)

def eligible (d : Decl) := d.head.signature.results == [.base .slice] ||
  d.head.signature.results == [.base (.info .text)]

def keep (t : Table) (ds : List Decl) : List Decl :=
  ds.filter fun d => (inspect t [] d.body).directReturns

-- Descend from single-result slice and text declarations. Each changed pass drops
-- at least one candidate. A recursive edge can be used only in a set
-- whose every retained return is closed. No assertion of termination or
-- of fresh allocation by a nonreturning cycle is made here.
def solve (allSlices : Keys) : Nat → List Decl → Keys
  | 0,_ => []
  | n+1,ds =>
    let keys := ds.map (·.head.key)
    let next := keep ⟨keys,allSlices⟩ ds
    if ds.length == next.length then keys else solve allSlices n next

def checkedWith (ds : Files) (aggregate : Keys) (accept : Table → Decl → Bool) : Bool :=
  let candidates := ds.flatten.filter eligible
  let slices := aggregate ++ ds.flatten.filterMap fun d =>
    if d.head.signature.results.any requiresDelivery then some d.head.key else none
  let t := Table.mk (solve slices (candidates.length + 1) candidates) slices
  ds.flatten.all fun d =>
    let output := d.head.signature.results.any requiresDelivery
    if aggregate.contains d.head.key && d.head.pureFn then accept t d else
    if !output && !d.head.pureFn then true else
      let r := inspect t [] d.body
      (!output || !r.escapes) &&
      (!d.head.pureFn || (r.value.plain && (!output || t.creators.contains d.head.key)))

def check (ds : Files) := checkedWith ds [] (fun _ _ => false)

end Production.Standard.General.Resolved.Core.Delivery
