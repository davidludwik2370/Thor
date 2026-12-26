import P3FinalOdin

/- Machine boundary for the two installed processes. Project facts from
   physical snapshots and individual operations of the loaded image.
   There is no terminal Thor answer, trace, language decision, or
   successful build in the operation interface. -/
namespace Production.Standard.Final.External
open PartC (Platform Tree Notice Effect)
open Provision Provision.Process
open ThorInput (Bytes)
open ThorShipCall (Call)
set_option autoImplicit false

-- A path can only select the actual bytes at this instant. Ambiguous
-- snapshots do not select an arbitrary first image.
def bytesAt (disk : Tree) (path : String) : Option Bytes := do
  let [(_,bs)] := disk.filter (·.1 == path) | none
  guard (!path.isEmpty && bs.all (· < 256))
  return bs

def imageAt (disk : Tree) (path : String) : Option Native.Binary := do
  let bs ← bytesAt disk path
  guard (!bs.isEmpty)
  return ⟨path,bs⟩

def fileChange (before after : Tree) (dir name : String) : Option Native.SourceWrite := do
  let key := Origins.key dir name
  return ⟨dir,name,← bytesAt before key,← bytesAt after key⟩

structure Selection where
  paths : List String
  flags : List String
  locations : List (PartC.Site × PartC.Site)

def snapshot (selection : Selection) (disk : Tree) : Option Tree := do
  guard (decide selection.paths.Nodup)
  selection.paths.mapM fun path => do return (path,← bytesAt disk path)

-- Do not let a selected subset hide an additional package member from
-- an actual Odin launch. Import reads see the whole invocation snapshot.
def roots (disk : Tree) (call : Call) : Option Tree := do
  ThorShipReads.run (Production.Surface.contents disk) (Production.Start.select (← Launch.entry call))

def sameRoots (disk files : Tree) (call : Call) :=
  (roots disk call).any (fun tree => roots files call == some tree)

-- The path and final newline come from stdout. Directory membership and
-- the bytes at exit come from the OS, including unselected siblings.
def receipt (stdout : Bytes) (disk : Tree) : Option Native.Returned := do
  let 10::rest := stdout.reverse | none
  let path := (rest.takeWhile (· != 10)).reverse
  guard (!path.isEmpty && path.all (· < 256))
  let key ← String.fromUTF8? ⟨(path.map UInt8.ofNat).toArray⟩
  let entry := if (disk.lookup key).isSome then Native.Entry.file key
    else .packageDir key ((disk.map Prod.fst).filter (Native.childOf key)).mergeSort
  guard entry.wellFormed
  return ⟨path ++ [10],entry,disk⟩

structure SpawnArgs where
  path : String
  cwd : String
  argv : List String
  stdin : Bytes
  stdout : Bool
  stderr : Bool

def handoff (disk : Tree) (a : SpawnArgs) : Option Native.Spawn := do
  return ⟨← imageAt disk a.path,a.cwd,a.argv,a.stdin,a.stdout,a.stderr⟩

-- Typed OS and observation points at the current instruction. Cache
-- bytes here are the actual value delivered to the process. Never
-- replace a stale reply with an ideal cache hit. The terminal compiler
-- observation must be correct across the permitted histories.
inductive Signal where
  | internal
  | cache (lookup : Native.Lookup) (delivered : Option Bytes)
  | prepare (selected : Selection)
  | discard
  | invoke (call : Call)
  | host (e : Effect)
  | notice (n : Notice)
  | vet (mark : Mark)
  | write (dir name : String)
  | publish (path : String)
  | issue
  | spawn (request : SpawnArgs)
  | exit (code : Int)
  | fault (message : String)

inductive Resume where
  | next
  | cache (reply : Option Bytes)
  | tool (answer : Option Driver.Return)
  | wait (message : Notification)

inductive Boot where
  | compiler (job : Native.Invocation)
  | application (platform : Platform) (image : Native.Binary) (input : PartC.Context)

-- An attempt fixes scheduling and resource choices for the compiler.
-- The child retains all permitted transitions. Booting the child takes
-- only the physical binary, platform and caller state.
structure Machine where
  State : Type
  load : Boot → State
  current : State → Signal
  advance : State → Resume → State
  files : State → Tree
  stdout : State → Bytes
  child : Dynamics State

def engine (h : Machine) : Engine where
  State := h.State
  load p image input := h.load (.application p image input)
  tick := h.child

-- Deliver one OS notification to the actual suspended parent. After
-- that point only internal work is silent. A second handoff, file
-- edit, analysis event or invocation cannot become an ordinary exit.
inductive Waiting (S : Type) where
  | suspended (q : S)
  | running (q : S)

def parent (h : Machine) : Parent where
  State := Waiting h.State
  step q msg := match q with
    | .suspended first => .next (.running (h.advance first (.wait msg)))
    | .running live =>
      match h.current live with
      | .internal => .next (.running (h.advance live .next))
      -- A private cache step can occur between the wait and exit.
      -- Follow the same delivered continuation as the physical trace.
      | .cache _ delivered => .next (.running (h.advance live (.cache delivered)))
      | .exit code => .exit code
      | _ => .failed

end Production.Standard.Final.External
