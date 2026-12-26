import ThorPermitProgram

/- Core 8.8. Expected failures include transformations that preserve
   types, values or the number of operations but change ownership. -/
namespace PermissionTests
open ThorPermitAccess (Use Reason Source inspect)
open ThorPermitContract
open ThorPermitFlow (Context Path diagnose)
open ThorPermitOwners (Returned Action)
open ThorRegions (Heap Ref)
open ThorContracts (Permission End)
open ThorTyped (Site)
open ThorCompositionPilot (word)
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 1024

def site : Site := ⟨2,40,45⟩
def decl : Site := ⟨1,10,11⟩
def heap : Heap := fun i => ⟨0,.bytes,2,2,i == 1 || i == 2,true⟩
def ref (i : Nat) : Ref := ⟨i,0,.bytes,0,2,true⟩
def shapes : ThorPermitAccess.Shapes := fun _ => none
def layout : ThorLocalAccess.LayoutOf := fun _ _ => none
def load : Use := {
  atSite := site, declaration := decl, cell := ⟨.wrap "[]" word,.fresh⟩,
  parts := [.index],kind := .read,source := .input,ref := ref 1 }

def permission (fnOnly : Bool) (src : Source) (frozen write dead : Bool)
    (loans : List (Nat × Bool)) :=
  let u := {load with
    cell := ⟨load.cell.ty,if frozen then .protect .fresh else .fresh⟩
    source := src, loans, kind := if write then .write else .read
    ref := {ref 1 with epoch := if dead then 1 else 0}}
  (inspect fnOnly layout heap u).map ThorPermitAccess.Error.reason

example : inspect false layout heap {load with parts := [.deref]} =
    some ⟨site,decl,.missing⟩ := by decide +kernel
example : inspect false layout heap {load with ref := {ref 1 with base := 3,size := 0}} =
    some ⟨site,decl,.expired⟩ := by decide +kernel
example : inspect false layout heap {load with ref := {ref 1 with base := 2,size := 0}} =
    none := by decide +kernel
example : inspect false layout heap {load with ref := {ref 1 with writable := false},kind := .address} =
    some ⟨site,decl,.readOnly⟩ := by decide +kernel
example : inspect false layout heap {load with workers := [⟨7,1,true,false⟩]} =
    some ⟨site,decl,.worker⟩ := by decide +kernel
example : inspect false layout heap {load with workers := [⟨7,1,true,true⟩]} = none := by decide +kernel
example : inspect false layout heap {load with workers := [⟨7,1,false,false⟩]} = none := by decide +kernel
example : inspect false layout heap {load with kind := .write,workers := [⟨7,1,false,false⟩]} =
    some ⟨site,decl,.worker⟩ := by decide +kernel
example : inspect false layout heap {load with
    parts := [],kind := .mutableArg,cell := ⟨load.cell.ty,.join .fresh (.protect .fresh)⟩} =
    some ⟨site,decl,.frozen⟩ := by decide +kernel
example : inspect false layout heap {load with
    parts := [.deref],kind := .write,cell := ⟨.wrap "^" word,.protect .fresh⟩} = none := by decide +kernel

def line (i root : Nat) (perm : Permission) (last : End) : Line :=
  ⟨i,ref root,true,perm,[],last⟩

def moveCase (status guard dst available : Bool) (last : End) :=
  let perm := Permission.take (some guard) (if dst then some 7 else none)
  let outputs := if last = .result then [Return.owned] else []
  let results := if last = .result then [Result.mk .owned (moved (ref 1))] else []
  let spec : Interface := ⟨[(0,perm)],if dst then [(0,7,some guard)] else [],outputs,true⟩
  admit heap {empty := if available then [7] else []} spec [] ⟨status,[line 0 1 perm last],results⟩

def terminal : Permission → End
  | .consume _ => .release
  | _ => .retain

def overlap (x y : Permission) (same : Bool) :=
  admit heap {} ⟨[(1,x),(2,y)],[],[],false⟩ [] ⟨true,
    [line 1 1 x (terminal x),line 2 (if same then 1 else 2) y (terminal y)],[]⟩

def borrowed : Exit := ⟨true,[line 1 1 .read .retain,line 2 2 .write .retain],
    [⟨.view [1,2],{ref 2 with base := 1,size := 1}⟩]⟩
def viewSpec : Interface := ⟨[(1,.read),(2,.write)],[],[.view [1,2]],false⟩
example : admit heap {} viewSpec [] borrowed = true := by decide +kernel
example : admit heap {} viewSpec [] {borrowed with results :=
    [⟨.view [1,2],{ref 2 with base := 1}⟩]} = false := by decide +kernel
example : admit heap {} viewSpec [] {borrowed with results :=
    [⟨.view [1,2],moved (ref 1)⟩]} = false := by decide +kernel
example : admit heap {} {viewSpec with outputs := [.view [1]]} []
    {borrowed with results := [⟨.view [1],ref 2⟩]} = false := by decide +kernel
example : admit heap {loans := [(ref 2,false)]} viewSpec [] borrowed = false := by decide +kernel
example : admit heap {loans := [(ref 1,false)]} viewSpec [] borrowed = true := by decide +kernel
example : admit heap {} ⟨[(0,.exclusive),(1,.read)],[],[],false⟩ [] ⟨true,
    [{line 0 1 .exclusive .retain with ref := {ref 1 with size := 1}},
     {line 1 1 .read .retain with ref := {ref 1 with base := 1,size := 1}}],[]⟩ =
    false := by decide +kernel
example : admit heap {} ⟨[(0,.consume none)],[],[],false⟩ [] ⟨true,
    [{line 0 1 (.consume none) .release with owner := false}],[]⟩ = false := by decide +kernel
example : admit heap {} ⟨[(0,.take none none)],[],[.owned,.owned],false⟩ [] ⟨true,
    [line 0 1 (.take none none) .result],
    [⟨.owned,moved (ref 1)⟩,⟨.owned,moved (ref 1)⟩]⟩ = false := by decide +kernel
example : admit heap {} ⟨[(0,.take none none)],[],[],false⟩ []
    ⟨true,[line 0 1 (.take none none) .result],[]⟩ = false := by decide +kernel
example : Interface.valid ⟨[(0,.take (some true) (some 7))],[(0,7,some false)],[],true⟩ =
    false := by decide +kernel
example : Interface.valid ⟨[(0,.take (some true) none)],[],[],false⟩ =
    false := by decide +kernel
example : Interface.valid ⟨[(0,.take none (some 7)),(1,.take none (some 7))],
    [(0,7,none),(1,7,none)],[],true⟩ = false := by decide +kernel
example : Interface.valid ⟨[(0,.read),(0,.read)],[],[],false⟩ = false := by decide +kernel

def drainCheck (bad alias : Bool) :=
  let root := line 0 1 .write .retain
  let row := line 1 (if alias then 1 else 2) (.consume none) (if bad then .retain else .release)
  admit heap {} ⟨drain root [row],[],[],false⟩ [] ⟨true,[root,row],[]⟩
example : drainCheck false false = true := by decide +kernel
example : drainCheck true false = false := by decide +kernel
example : drainCheck false true = false := by decide +kernel


def scalar : Interface := ⟨[],[],[],false⟩
def plain : Context := ⟨true,shapes,heap,{},scalar⟩
def noneLeft : Path := .leave site ⟨true,[],[]⟩
def event (a : Action) : ThorPermitFlow.Op := ⟨site,.localOp a⟩
def alloc (i : Nat) (named : Bool) :=
  event (.acquire i .bytes [1,2] (if named then some decl else none))
def drop (i : Nat) := event (.drop (.ticket (ref i)))
def send (i : Nat) (tail : Returned := .scalar) :=
  Returned.node (.ticket (ref i)) .scalar tail

def settle (n m d e r t : Bool) : Bool :=
  let outputs := (if r then [ref 3] else []) ++ (if t then [ref 4] else [])
  let post := {scalar with outputs := outputs.map (fun _ => .owned)}
  let selected := if t then send 4 else .scalar
  let result := if r then send 3 selected else selected
  let endAt := Path.leave site ⟨true,[],outputs.map fun v => ⟨.owned,v⟩⟩
  let path := Path.now ⟨site,.assign result⟩ endAt
  let path := if e then Path.later (drop 4) path else path
  let path := if d then Path.later (drop 3) path else path
  let path := Path.now (alloc 3 n) (.now (alloc 4 m) path)
  (diagnose {plain with contract := post} path).isNone

def owed (p : Path) := diagnose plain (.now (alloc 3 true) p)
def read3 := event (.use (ref 3) false)
example : owed noneLeft = some ⟨decl,site,.outstanding⟩ := by decide +kernel
example : owed (.later (drop 3) (.later read3 noneLeft)) = none := by decide +kernel
example : owed (.later read3 (.later (drop 3) noneLeft)) =
    some ⟨site,site,.expired⟩ := by decide +kernel
example : owed (.later (drop 3) (.now (drop 3) noneLeft)) =
    some ⟨site,site,.owned⟩ := by decide +kernel
example : owed (.later (drop 3) (.now (drop 3) (.stop []))) = none := by decide +kernel
example : owed (.now (event (.drop (.borrow (ref 3)))) noneLeft) =
    some ⟨site,site,.owned⟩ := by decide +kernel
example : owed (.now (drop 3) (.now (alloc 3 false) noneLeft)) =
    some ⟨site,site,.duplicate⟩ := by decide +kernel
example : owed (.now (event (.resize (.ticket (ref 3)) [5,6])) (.now read3 noneLeft)) =
    some ⟨site,site,.expired⟩ := by decide +kernel
example : owed (.now (event (.move (.ticket (ref 3)) none)) noneLeft) =
    some ⟨decl,site,.outstanding⟩ := by decide +kernel
example : owed (.now (event (.move (.ticket (ref 3)) (some site))) (.now (drop 3) noneLeft)) =
    some ⟨site,site,.owned⟩ := by decide +kernel
example : owed (.now (event (.move (.ticket (ref 3)) none))
    (.now (event (.drop (.ticket (moved (ref 3))))) noneLeft)) = none := by decide +kernel
example : owed (.now ⟨site,.assign (.node (.borrow (ref 3)) .scalar .scalar)⟩ noneLeft) =
    some ⟨site,site,.owned⟩ := by decide +kernel
example : owed (.now ⟨site,.assign (send 3 (send 3))⟩ noneLeft) =
    some ⟨site,site,.contract⟩ := by decide +kernel

def ownedSpec : Interface := {scalar with outputs := [.owned]}
def give (v : Ref) : Path := .leave site ⟨true,[],[⟨.owned,v⟩]⟩
def late (i : Nat) (stop : Path) :=
  Path.now (alloc i true) (.later ⟨site,.assign (send i)⟩ stop)
example : diagnose {plain with contract := ownedSpec} (late 3 (give (ref 3))) =
    none := by decide +kernel
example : diagnose {plain with contract := ownedSpec} (late 1 (give (ref 1))) =
    some ⟨site,site,.duplicate⟩ := by decide +kernel
example : diagnose {plain with contract := ownedSpec} (late 3 (give (ref 4))) =
    some ⟨site,site,.contract⟩ := by decide +kernel
example : diagnose {plain with contract := ownedSpec} (late 3 (.later (drop 3) (give (ref 3)))) =
    some ⟨site,site,.owned⟩ := by decide +kernel
example : diagnose plain (.now ⟨site,.external⟩ (.stop [])) =
    some ⟨site,site,.effect⟩ := by decide +kernel

def sink : Context := {plain with
  pureFn := false, contract := ⟨[(3,.consume none)],[],[],false⟩ }
def close : Path := .leave site ⟨true,[line 3 1 (.consume none) .release],[]⟩
def rel : ThorPermitFlow.Op := ⟨site,.argument 3 .release⟩
def write : ThorPermitFlow.Op := ⟨site,.argument 3 (.touch 0 true)⟩
def afterWrite : Path := .leave site
    ⟨true,[{line 3 1 (.consume none) .release with touches := [(0,true)]}],[]⟩
example : diagnose sink (.later rel close) = none := by decide +kernel
example : diagnose sink close = some ⟨site,site,.contract⟩ := by decide +kernel
example : diagnose sink (.now rel (.later rel close)) =
    some ⟨site,site,.contract⟩ := by decide +kernel
example : diagnose sink (.later rel (.now write afterWrite)) = none := by decide +kernel
example : diagnose sink (.now rel (.now write afterWrite)) =
    some ⟨site,site,.contract⟩ := by decide +kernel
example : diagnose sink (.now ⟨site,.argument 4 .release⟩ (.now rel close)) =
    some ⟨site,site,.contract⟩ := by decide +kernel
example : diagnose sink (.later rel (.stop [line 3 1 (.consume none) .retain])) =
    none := by decide +kernel

open ThorPermitGraph
def db : Catalog
  | 0 => some scalar
  | 1 => some ownedSpec
  | _ => none

def instanceAt (i : Nat) (pureFn : Bool) (contract := 0) : ThorElabProgram.Instance := {
  spec := ⟨⟨1,i,1⟩,[],[],{args := [],results := if contract == 1 then [.wrap "[]" word] else [],pureFn,contract}⟩
  ids := if contract == 1 then [("x",0)] else [], body := fun _ => .exec (.give site (.values [])), ownsResult := contract == 1 }
def procNode (i : Nat) (pureFn := true) : Node :=
  ⟨decl,instanceAt i pureFn,[⟨heap,{},noneLeft⟩],[],0⟩
def fn1 := procNode 1
def fn2 := procNode 2
def fn3 := procNode 3 false
def edge : Edge := ⟨site,fn1.code.spec.abi,[fn1.code.spec,fn2.code.spec],false⟩
def root := {fn1 with calls := [edge]}
example : check db shapes [root,{fn2 with calls := [edge]}] = none := by decide +kernel
example : check db shapes [root] = some ⟨site,decl,.target⟩ := by decide +kernel
example : check db shapes [{root with calls := [{edge with targets := []}]}] =
    some ⟨site,decl,.target⟩ := by decide +kernel
example : check db shapes [{root with calls := [{edge with targets := [],nilOnly := true}]}] =
    none := by decide +kernel
example : check db shapes [{root with calls := [{edge with targets := [fn3.code.spec]}]},fn3] =
    some ⟨site,decl,.target⟩ := by decide +kernel
example : check db shapes [{root with calls := [⟨site,fn3.code.spec.abi,[fn3.code.spec],false⟩]},fn3] =
    some ⟨site,decl,.target⟩ := by decide +kernel
example : check db shapes [root,{fn2 with exits :=
    [⟨heap,{},noneLeft⟩,⟨heap,{},.now (alloc 3 true) noneLeft⟩]}] =
    some ⟨decl,site,.outstanding⟩ := by decide +kernel
example : check db shapes [{fn1 with exits := []}] =
    some ⟨decl,decl,.contract⟩ := by decide +kernel
example : check db shapes [{fn1 with code := {fn1.code with ownsResult := true}}] =
    some ⟨decl,decl,.contract⟩ := by decide +kernel
example : check db shapes [{fn1 with code := instanceAt 1 true 2}] =
    some ⟨decl,decl,.contract⟩ := by decide +kernel
def installed (t : Bool) (n : Nat) :=
  let d := instanceAt 1 t n
  (ThorElabProgram.install ⟨{},16⟩ [] [d.spec] d).map fun p => p.2.header.promoted
example : installed true 1 = some true := by decide +kernel
example : installed false 1 = some false := by decide +kernel
example : installed true 0 = some false := by decide +kernel


-- Caller inventory across a transfer, forwarding and final disposal.
open ThorPermitSession (publish resume caller)
def forward (v : Ref) : Exit :=
  ⟨true,[⟨0,v,true,.take none none,[],.result⟩],[⟨.owned,moved v⟩]⟩
def first := forward (ref 1)
def second := forward (moved (ref 1))
def after := resume [ref 1,ref 2] first
def transferred : Interface := ⟨[(0,.take none none)],[],[.owned],false⟩
example : caller [] first = false := by decide +kernel
example : caller [ref 1,ref 2] first = true := by decide +kernel
example : after = [ref 2,moved (ref 1)] := by decide +kernel
example : caller after first = false := by decide +kernel
example : caller after second = true := by decide +kernel
example : admit (publish heap first) {} transferred [] first = false := by decide +kernel
example : admit (publish heap first) {} transferred [] second = true := by decide +kernel
example : resume [ref 1,ref 2] ⟨true,[line 1 1 (.consume none) .release],[]⟩ = [ref 2] :=
    by decide +kernel
example : resume [ref 1] ⟨true,[line 1 1 (.take none (some 4)) (.store 4)],[]⟩ =
    [moved (ref 1)] := by decide +kernel
example : diagnose {plain with pureFn := false,contract := ownedSpec} (late 3 (give (ref 3))) =
    some ⟨site,site,.invalid⟩ := by decide +kernel
example : diagnose plain (.now ⟨site,.access {load with kind := .write}⟩ noneLeft) =
    some ⟨site,decl,.effect⟩ := by decide +kernel

-- Specialized record fields and inline arrays. Missing layouts fail closed.
open ThorFrontInfer (Ty)
def row := Ty.wrap "[]" word
def recTy := Ty.record "Box" .endArgs
def schema : ThorPermitAccess.Shapes := fun t =>
  if t == recTy then some ⟨{},[⟨"mark",word,⟨8,8,1⟩⟩,⟨"row",row,⟨16,8,5⟩⟩]⟩ else none
example : slots false schema 2 (.wrap "[3]" recTy) = some 3 := by decide +kernel
example : slots true schema 2 (.wrap "[3]" recTy) = some 3 := by decide +kernel
example : slots true schema 1 (.wrap "[3]" recTy) = none := by decide +kernel
example : slots true shapes 3 recTy = none := by decide +kernel
example : slots true schema 0 (.wrap "^" recTy) = some 0 := by decide +kernel
example : fits true shapes fn1 ownedSpec = false := by decide +kernel
example : fits false shapes {fn1 with code := instanceAt 1 true 1} scalar =
    false := by decide +kernel
example : fits true shapes fn1 {scalar with hasStatus := true} = false := by decide +kernel
example : inspect false (ThorPermitAccess.fields true schema) heap
    {load with cell := ⟨recTy,.protect .fresh⟩,parts := [.member "row",.index],kind := .write} =
    some ⟨site,decl,.frozen⟩ := by decide +kernel

-- Exercise the complete mandatory builder, generic selection and execution
-- with a scalar sibling of a returned slice. A wrong snapshot changes 5 to 3.
open ThorInvokePilot (num)
def key : ThorTyped.Key := ⟨7,1,3⟩
def arg : ThorFrontInfer.Actual := ⟨(1,0),word,none,false⟩
def generic : ThorElabRank.Template := {
  origin := key, family := 1, formals := [⟨"x",.bind "T",.required⟩],
  results := [("m",.use "T"),("v",.wrap "[]" (.use "T"))],parameters := [{name := "T"}] }
def choice : ThorElabRank.Choice :=
  ⟨generic,[("T",word)],[⟨⟨"x",.bind "T",.required⟩,[arg]⟩],1,[word],[word,row]⟩
def profile (pure : Bool) : ThorElabSpecialize.Effects := {pureFn := pure,contract := 1}
def request (pure : Bool) : ThorElabProgram.Request := {
  scope := ⟨⟨7,3⟩,[("pair",(⟨7,3⟩,1),.function [] [])],[]⟩
  catalog := [(key,[generic])], name := "pair", explicit := [], actuals := [arg]
  site := site, effects := fun _ => profile pure, statics := fun _ => [], defaults := fun _ => []
  original := [], pack := fun _ _ => none, saved := [((1,0),num 42)] }
def sliceValue := ThorPlaceBounds.encode row ⟨3,0,2,1,true⟩
def tuple (pure : Bool) : Node :=
  let d := ThorElabProgram.instanceOf (profile pure) [] choice fun _ l =>
    let address := ThorPlaceOps.localAt site word (l.results[0]?.getD ⟨999,0,0,false⟩)
    .deferred (.exec (.assign ⟨site,[⟨site,(("m",0),word),1,some address⟩],.values [num 5]⟩))
      (.exec (.give site (.values [num 3,sliceValue])))
  let path := Path.now (alloc 3 true) (.now ⟨site,.assign (send 3)⟩ (give (ref 3)))
  ⟨decl,{d with ownsResult := true},[⟨heap,{},path⟩],[],0⟩

def lib : ThorValues.MathPow := fun t x y => t+x+y
def trial (native pure : Bool) (ds : List Node) (cfg : ThorTyped.Config := {}) :
    Option (List ThorExpressions.Value) := do
  let .ok (some (prog,c,xs)) := ThorPermitProgram.build native db shapes ds ⟨cfg,16⟩ [] []
    (request pure) | none
  let w : ThorCompositionPilot.World := {state := {}}
  let h := if native then
      ThorInvokeHistory.run (ThorInvokeLink.scalar true lib) lib
        (ThorInvokeProgram.compile (fun _ => id) prog) (ThorInvokeProgram.prepare c) xs w
    else ThorInvokeHistory.observe (ThorInvokeLink.scalar false lib) lib prog c xs w
  let .ok _ vs := h 0 1 | none
  return vs
example : trial false true [tuple true] = some [num 5,sliceValue] := by decide +kernel
example : trial true true [tuple true] = some [num 5,sliceValue] := by decide +kernel
example : trial true false [tuple false] = some [num 3,sliceValue] := by decide +kernel
example : trial false false [tuple false] = some [num 3,sliceValue] := by decide +kernel
def wrong := {(tuple true) with code := {(tuple true).code with ownsResult := false}}
def unchecked : ThorTyped.Config := {checked := false,assertions := false,typeAssertions := false}
example : trial true true [wrong] unchecked = none := by decide +kernel
example : trial true true [tuple true] unchecked = some [num 5,sliceValue] := by decide +kernel
example : trial true true [tuple true,tuple true] = none := by decide +kernel
example : trial true true [tuple false] = none := by decide +kernel


-- The target's slot-only instructions would accept a borrowed handle.
-- This deliberate counterexample checks why the preflight is mandatory.
open ThorPermitOwners (step lower target untag unpack)
def stock : ThorPermitOwners.State := ⟨[3],[⟨ref 3,[8,9],some decl⟩]⟩
def asLoan := Action.drop (.borrow (ref 3))
example : step stock asLoan = none := by decide +kernel
example : target stock (lower asLoan) = some ⟨[3],[]⟩ := by decide +kernel
example : target stock (lower (.drop (.ticket (ref 3)))) = some ⟨[3],[]⟩ := by decide +kernel
example : target stock (lower (.move (.ticket (ref 3)) none)) =
    some ⟨[3],[⟨moved (ref 3),[8,9],some decl⟩]⟩ := by decide +kernel
example : unpack stock (untag (send 3)) = some (.node [8,9] .nil .nil) := by decide +kernel
example : unpack stock (untag (send 4)) = none := by decide +kernel
example : unpack stock (untag (send 3)) ≠ some (.node [9,8] .nil .nil) := by decide +kernel
example : lower (.drop (.ticket (ref 3))) ≠ lower (.drop (.ticket (ref 4))) := by decide +kernel
example : lower (.use (ref 3) false) ≠ lower (.use (ref 3) true) := by decide +kernel
example : lower (.use (ref 3) false) ≠ lower (.use {ref 3 with base := 1,size := 1} false) :=
    by decide +kernel


-- Repetition in a pure result is allowed, sharing its delivered backing isn't.
def doubleOut (w : Ref) :=
  let c := {plain with contract := {scalar with outputs := [.owned,.owned]}}
  let z : Exit := ⟨true,[],[⟨.owned,ref 3⟩,⟨.owned,w⟩]⟩
  diagnose c (.now (alloc 3 true) (.now ⟨site,.assign (send 3 (send 3))⟩ (.leave site z)))
example : doubleOut (ref 4) = none := by decide +kernel
example : doubleOut (ref 3) = some ⟨site,site,.duplicate⟩ := by decide +kernel
example : doubleOut (ref 1) = some ⟨site,site,.contract⟩ := by decide +kernel
example : doubleOut {ref 4 with size := 1} = some ⟨site,site,.contract⟩ := by decide +kernel
example : doubleOut {ref 4 with epoch := 1} = some ⟨site,site,.contract⟩ := by decide +kernel
example : ThorPermitOwners.route false [3] [] [ref 3,ref 3] [ref 3,ref 4] = false := by decide +kernel
example : ThorPermitOwners.route true [3,4] [] [ref 3,ref 3] [ref 3,ref 4] = false := by decide +kernel
example : ThorPermitOwners.route true [3] [] [ref 3,ref 3] [ref 4,ref 3] = false := by decide +kernel
example : ThorPermitOwners.route true [3] [] [ref 3,ref 3] [ref 3] = false := by decide +kernel

