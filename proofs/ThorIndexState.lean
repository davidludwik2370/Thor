import ThorIndexProtocol
import ThorIndexResolve

/- The by-value helper branch of Lower::closed. The cache is local to a
   file. Identity includes its owning block, prefix and span-based name.
   A reserved helper must never be observed as a completed rendered. -/
namespace ThorIndexState
open ThorInput ThorIndexSource ThorIndexResolve ThorIndexPlan ThorIndexBridge
open ThorIndexProduction
open ThorIndexBytes (Example raw)

structure Plan where
  site : Site
  block : Nat
  captures : List (Nat × Bytes)
  deriving DecidableEq

def unique (uses : List Symbol) :=
  uses.foldl (fun acc s =>
    if (acc.lookup s.ident).isSome then acc else acc ++ [(s.ident,s.name)])
    ([] : List (Nat × Bytes))

def plan (r : Resolution) : Plan :=
  ⟨r.site,r.block,unique (r.base :: r.key.toList)⟩

def shape (e : Example) : Plan := match e with
  | .last => ⟨expected e,13,[(7,word "xs")]⟩
  | .left => ⟨expected e,17,[(7,word "xs"),(12,word "i")]⟩
  | .right => ⟨expected e,17,[(8,word "ys"),(12,word "i")]⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

theorem capture_order (e : Example) :
    (witness e).map plan = some (shape e) := by cases e <;> decide +kernel

abbrev Key := Nat × String × String
abbrev Frame := List (Nat × Nat)
structure State where
  helpers : List (Key × Option String)
  stack : List Frame
  modules : List String

def empty : State := ⟨[],[],[]⟩

def aliases (p : Plan) : Frame := p.captures.zipIdx.map fun ((i,_),k) => (i,k)
def helper (p : Plan) (pre : String) :=
  stem p.site pre ++ toString p.site.stop
def key (p : Plan) (pre : String) : Key := (p.block,pre,helper p pre)
def reserve (s : State) (p : Plan) (pre : String) : State :=
  ⟨(key p pre,none)::s.helpers,aliases p :: s.stack,s.modules⟩

def refName (pre : String) (slot : Nat) :=
  "(" ++ pre ++ ("capture_" ++ toString slot ++ ")")

def args (src : Bytes) (p : Plan) (pre path : String) (s : State) :
    Option Arguments := do
  let frame::_ := s.stack | none
  let (base,_)::rest := p.captures | none
  let header := refName pre (← frame.lookup base)
  let subscript ← match p.site.index, rest with
    | .negative ds, [] => some ("-" ++ textOf ds)
    | .variable .., [(i,_)] => (frame.lookup i).map (refName pre)
    | _,_ => none
  return {argsOf src p.site pre path with header,subscript}

def complete (s : State) (p : Plan) (pre rendered : String) : State :=
  ⟨(key p pre,some rendered)::s.helpers.tail,s.stack.tail,
   if s.modules.contains "sequence" then s.modules else "sequence"::s.modules⟩

def close (src : Bytes) (p : Plan) (pre path : String) (s : State) :
    Option State := do
  match s.helpers.lookup (key p pre) with
  | some none => none
  | some (some _) => some s
  | none =>
    let work := reserve s p pre
    let a ← args src p pre path work
    let steps ← ThorIndexDecode.decode production
    match run (supply a) kernel (steps.flatMap emit) [] with
    | (.ok rendered,[.base,.bound]) => some (complete work p pre rendered)
    | _ => none

theorem balanced (s : State) (p : Plan) (pre rendered : String) :
    (complete (reserve s p pre) p pre rendered).stack = s.stack ∧
    (complete (reserve s p pre) p pre rendered).helpers.tail = s.helpers := ⟨rfl,rfl⟩

theorem occupied (s : State) (p : Plan) (src pre path) :
    close src p pre path (reserve s p pre) = none := by
  simp [close,reserve]

theorem reuse (s : State) (p : Plan) (src pre path rendered) :
    let ready := complete (reserve s p pre) p pre rendered
    close src p pre path ready = some ready := by
  simp [close,complete]

def ready (e : Example) (pre path : String) :=
  let p := shape e
  complete (reserve empty p pre) p pre (odin (argsOf (raw e) p.site pre path))

theorem captured (e : Example) (pre path : String) :
    args (raw e) (shape e) pre path (reserve empty (shape e) pre) =
      some (argsOf (raw e) (shape e).site pre path) := by cases e <;> rfl

theorem built (e : Example) (pre path : String) :
    close (raw e) (shape e) pre path empty = some (ready e pre path) := by
  simp only [close,empty,List.lookup,ThorIndexDecode.installed]
  rw [show args (raw e) (shape e) pre path (reserve ⟨[],[],[]⟩ (shape e) pre)
       = _ from captured e pre path]
  simp only [bind,Option.bind,ThorIndexBridge.body]
  rfl

def assembleFile (src : Bytes) (p : Plan) (pre : String) (s : State) : Option Bytes := do
  guard (s.stack.isEmpty && s.modules == ["sequence"])
  let some rendered ← s.helpers.lookup (key p pre) | none
  let (_,base)::others := p.captures | none
  let i := p.site
  return src.take i.opening ++ word ("\n" ++ declaration i pre ++ rendered ++ "\n}\n") ++
    (src.drop i.opening).take (i.start - i.opening) ++ word (helper p pre ++ "(") ++
    base ++ [44,32] ++ others.flatMap (fun (_,arg) => arg ++ [44,32]) ++
    word ("type_of(" ++ pre ++ "sequence.element(") ++ base ++ [41,41,41] ++
    src.drop i.stop ++ word ("\nimport " ++ pre ++ "sequence \"__thor_runtime:sequence\"\n")

theorem assembled (e : Example) (salt path : String) :
    assembleFile (raw e) (shape e) (prefixOf salt) (ready e (prefixOf salt) path) =
      some (layout (raw e) (expected e) salt path) := by
  simp only [assembleFile,ready,complete,List.lookup,beq_self_eq_true]
  cases e <;> rfl

def compile (cfg : Options) (store : Store) (src : Bytes) (salt path : String) :
    Option Bytes := do
  let ns ← nodes cfg (ThorIndexProtocol.parser cfg store) src
  let p ← (resolveIndex src ns).map plan
  let s ← close src p (prefixOf salt) path empty
  assembleFile src p (prefixOf salt) s

theorem emitted (cfg store) (e : Example) (salt path : String) :
    compile cfg store (raw e) salt path = some (layout (raw e) (expected e) salt path) := by
  rw [compile,ThorIndexProtocol.restored]
  change (do
    let p ← (witness e).map plan
    let s ← close (raw e) p (prefixOf salt) path empty
    assembleFile (raw e) p (prefixOf salt) s) = _
  rw [capture_order]
  simp only [bind,Option.bind,built,assembled]

end ThorIndexState
