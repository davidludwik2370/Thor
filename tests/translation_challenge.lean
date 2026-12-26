import ThorProductionReplay

/- Core 6 executable test input. No theorem depends on these finite cases.
   Use distinct keys even where the native generator shadows a lexical name. -/
open ThorTyped ThorExtension
namespace Challenge

structure Case where
  shadow : Bool
  exitKind : Nat
  call : Nat
  separate : Bool
  forced : Bool
  positive : Bool

inductive Edit where
  | original | operand | binding | output | cleanup | phase | callee | repeatCall
  deriving DecidableEq

def site (n : Nat) : Site := ⟨0,n,n+1⟩
def outer : Key := ⟨1,1,0⟩
def inner (c : Case) : Key := if c.shadow then ⟨1,1,1⟩ else ⟨1,2,0⟩
def traceKey : Key := ⟨9,1,0⟩
def sig := {ThorProduction.api with imports := [traceKey]}
def arg : Input := ⟨[],{},fun _ n _ => .returns n⟩
def num (k : Key) (i : Int) := Source.Expr.index (site 20) false (.use k) (.integer i)
def put (k : Key) (i : Int) (v : Source.Expr) :=
  Surface.core (.assign (site 21) [.index (site 21) true (.use k) (.integer i)] [v])
def note (k : Key) (i : Nat) :=
  put k i (.call (site 22) traceKey (num k (if i == 1 then -1 else 0)))

def helpers : List ThorProduction.Unary :=
  [⟨"negate","x",false,true⟩,⟨"identity","x",true,false⟩,⟨"same","x",false,false⟩]

def choose (c : Case) (edit : Edit) (x : Source.Expr) : Surface :=
  let ds := helpers.zipIdx.map fun (d,i) => d.declaration i
  let id := if edit == .callee then (if c.call == 0 || c.call == 2 then 2 else 0)
            else if c.call == 3 then 2 else if c.call == 1 then 1 else 0
  let dst : Key := ⟨4,0,0⟩
  let target : Key := ⟨0,id+1,(id == 1).toNat⟩
  let call := fun req table => Surface.invoke (site 5) req table x dst (put (inner c) 1 (.use dst))
  if c.call < 2 then call .overload (ds.filter (·.key == target))
  else call (.callback (some target) ⟨7,0,0⟩) ds

def body (c : Case) (edit : Edit) : Surface :=
  let k := inner c
  let endOfBody := match c.exitKind with
    | 0 => Surface.core .skip
    | 1 => .core (.jump true 1)
    | 2 => .core (.jump false 1)
    | 3 => .tail (if edit == .output then .integer 99 else num k (-1))
    | _ => .core (.panicAt (site 12))
  let call := Surface.branch (.interval true false (num outer 1) (.integer (-8)) (.integer (-1)))
    (choose c edit (if edit == .operand then .integer 9 else num outer (-1)))
    (choose c edit (.integer (if edit == .operand then 9 else 13)))
  let compute := if edit == .repeatCall then Surface.sequence call call else call
  let run := Surface.sequence compute endOfBody
  let one := note k 1
  let two := Surface.sequence one (put k 1 (.integer 41))
  let delayed := if edit == .cleanup then Surface.deferAt (site 7) two (.deferAt (site 6) one run)
                 else .deferAt (site 6) one (.deferAt (site 7) two run)
  let slot := if edit == .binding then 0 else c.separate.toNat
  let localView := Surface.borrow (site 8) slot k true delayed
  if c.separate then .withOwner (site 8) 1 (.transform .identity [0,0]) localView
  else localView

def program (c : Case) (edit : Edit) : Option Surface := do
  let loop := Surface.loop 1 (.interval true false (num outer 0) (.integer 0) (.integer 0))
    (body c edit) (put outer 0 (.integer 1))
  let done := Surface.tail (if edit == .output then .integer 99 else num outer (-1))
  let rest := Surface.deferAt (site 9) (.sequence (note outer 0) (note outer 1)) (.sequence loop done)
  let seed : ThorProduction.Store :=
    ⟨1,if edit == .phase then !c.forced else c.forced,if c.positive then "same" else "negate",7⟩
  let s : ThorProduction.Shape := ⟨helpers,"entry","row",2,none,[seed],"same",-1,none⟩
  guard (s.good && seed.selected s)
  let store ← if seed.fold then do pure (put outer 1 (.integer (← seed.evaluate s)))
    else pure (s.invoke (site 2) seed.callee (.integer 7) (put outer 1 (.use (ThorProduction.temp (site 2)))))
  return .withOwner (site 1) 0 (.transform .identity [0,0])
    (.borrow (site 1) 0 outer true (.sequence store rest))

def encode : Event → List Int
  | .acquire p n g count => [1,p.first,n,g,count]
  | .enter p k [a] => [2,p.first,k.declaration,k.specialization,a]
  | .leave p k (some a) => [3,p.first,k.declaration,k.specialization,a]
  | .write r i a => [4,r,i,a]
  | .cleanup p => [5,p.first]
  | .call p k a => if k == traceKey then [6,p.first,a] else []
  | .reply k a => if k == traceKey then [7,a] else []
  | .retire p g => [8,p.first,g]
  | .refused p count => [9,p.first,count]
  | _ => []

def observation (s : Flow.Sample) : List (List Int) :=
  let last : List Int := match s.final with
    | some (.result (.returned (.num n))) => [10,n]
    | some (.result (.stopped p .allocation)) => [11,p.first]
    | some (.result (.stopped p .panic)) => [12,p.first]
    | _ => []
  s.state.events.map encode ++ [last,s.state.memory.heap.live.map (fun b => b.toNat)]

def run (c : Case) (cfg : Config) (deny : Nat) := Id.run do
  let some s := program c .original | return []
  let some b := expand cfg s | return []
  let u : UnitCode := ⟨sig,.thor s⟩
  let some t := build cfg u | return []
  unless accepts cfg sig arg && accepted cfg u && Flow.admissible cfg t &&
      ThorProduction.agrees cfg u t do return []
  let pol : Storage.Policy := fun p _ _ => if p.first == deny then .refuse else .fresh
  let a := Flow.path (Flow.source cfg pol) (Flow.start b arg) 100
  let z := Flow.path (Flow.targetStep cfg pol) (Flow.start t.code arg) 100
  if observation a != observation z || a.state != z.state then return []
  return observation a

-- Require well-typed mutations and distinguish them by observation as well
-- as by exact replay. A mutation rejected just for ill-typing is a test failure.
def distinguish (c : Case) (edit : Edit) : Bool := Id.run do
  let some s := program c .original | return false
  let some other := program c edit | return false
  let some t := build {} ⟨sig,.thor other⟩ | return false
  let pol : Storage.Policy := fun _ _ _ => .fresh
  let changed := Flow.path (Flow.targetStep {} pol) (Flow.start t.code arg) 100
  let actual := observation changed
  return Flow.admissible {} t && !ThorProduction.agrees {} ⟨sig,.thor s⟩ t &&
    actual != run c {} 0 && actual.all (!·.isEmpty) && actual[actual.length-2]?.any (·.head? == some 10)

def bits := [false,true]
def cases (exits : List Nat) :=
  bits.flatMap fun sh => exits.flatMap fun e =>
  (List.range 4).flatMap fun call => bits.flatMap fun sep =>
  bits.flatMap fun forced => bits.map fun pos => Case.mk sh e call sep forced pos

def normal := cases [0,1,2,3]
def policies : List Config := [{}, {assertions := false},
  {checked := false,assertions := false,typeAssertions := false}]

def variants (c : Case) :=
  let edits := [Edit.operand,.output,.cleanup,.phase,.callee,.repeatCall] ++
    (if c.separate then [.binding] else [])
  edits.map fun edit => (distinguish c edit).toNat

-- A false static branch removes an invalid binding. Even an unreachable
-- arm of a runtime branch must be checked. Check both scopes at each site.
def refusals (c : Case) := Id.run do
  let some s := program c .original | return false
  let bad := Surface.require (site 20) (.immutable (inner c) [outer,inner c]) s
  let active := Surface.branch (.flag true) s bad
  let dead := Surface.whenEq 1 2 bad s
  let invalidResult := Surface.branch (.flag true) s (.tail (.use (inner c)))
  return diagnose {} active == [(site 20,.immutable)] && diagnose {} dead == [] &&
    (build {} ⟨sig,.thor active⟩).isNone && (build {} ⟨sig,.thor dead⟩).isSome &&
    (build {} ⟨sig,.thor invalidResult⟩).isNone

#eval IO.println <| toString (policies.map fun cfg => normal.map fun c => run c cfg 0)
#eval IO.println <| toString (normal.map fun c => run c {} 1)
#eval IO.println <| toString ((normal.filter (·.separate)).map fun c => run c {} 8)
#eval IO.println <| toString ((cases [4]).map fun c => run c {} 0)
#eval IO.println <| toString (normal.map variants)
#eval IO.println <| toString (normal.map fun c => (refusals c).toNat)
end Challenge
