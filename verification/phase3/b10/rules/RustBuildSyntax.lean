import RustBuildOps
import RustPathSyntax

/- A restricted source grammar for build scripts that watch a sorted
   file set and emit a formatted digest. Each contribution has its own
   syntax and interpretation. The sequence controls evaluation order. -/
namespace Independent.BuildScript
open Cargo (Bytes Files)
open Cargo.Inputs (Env)
open RustPaths (Walker ListBlock Tokens namesOK)
open RustSegment (localName literalOK piece quote)
open BuildOps (Host Query Action Stream Report)
set_option autoImplicit false

inductive Feed where
  | files (item watch failure : String) (sep : Nat)
  | variables (key : String) (names : List String) (sep : Nat)
  | matching (table key value starts : String) (sep : Nat)
  | query (var : String) (spec : Query)

def plain (s : String) := literalOK s && !s.contains '{' && !s.contains '}'
def keyOK (s : String) := !s.isEmpty && !s.contains '=' && literalOK s
def array (xs : List String) := ["["] ++ List.intercalate [","] (xs.map fun s => [quote s]) ++ ["]"]

def Feed.ok (hash paths : String) : Feed → Bool
  | .files x watch why sep => namesOK [hash,paths,x] && plain watch && literalOK why && sep < 256
  | .variables x keys sep =>
    namesOK [hash,paths,x] && !keys.isEmpty && keys.all keyOK && sep < 256
  | .matching table x y starts sep =>
    namesOK [hash,paths,table,x,y] && literalOK starts && sep < 256
  | .query x q =>
    namesOK [hash,paths,x] && keyOK q.key && !q.args.isEmpty && q.args.all literalOK &&
    literalOK q.missing && literalOK q.spawn && plain q.status

def update (hash : String) (value : Tokens) : Tokens := [hash,".","update","("] ++ value ++ [")",";"]

def pair (hash : String) (key value : Tokens) (sep : Nat) : Tokens :=
  let delimiter := update hash ["[",toString sep,"]"]
  update hash key ++ delimiter ++ update hash value ++ delimiter

def Feed.tokens (hash paths : String) : Feed → Tokens
  | .files x watch why sep =>
    ["for",x,"in",paths,"{","println","!","(",quote (watch ++ "{}"),",",x,".","display","(",")",")",";"] ++
    pair hash [x,".","to_string_lossy","(",")",".","as_bytes","(",")"]
      ["fs","::","read","(",x,")",".","expect","(",quote why,")"] sep ++ ["}"]
  | .variables x keys sep =>
    ["for",x,"in"] ++ array keys ++ ["{"] ++
    pair hash [x,".","as_bytes","(",")"]
      ["env","::","var_os","(",x,")",".","unwrap_or_default","(",")",".","to_string_lossy","(",")",
       ".","as_bytes","(",")"] sep ++ ["}"]
  | .matching table x y starts sep =>
    ["let","mut",table,"=","env","::","vars","(",")",".","filter","(","|","(",x,",","_",")","|",
     x,".","starts_with","(",quote starts,")",")",".","collect","::","<","Vec","<","_",">",">",
     "(",")",";",table,".","sort","(",")",";","for","(",x,",",y,")","in",table,"{"] ++
    pair hash [x,".","as_bytes","(",")"] [y,".","as_bytes","(",")"] sep ++ ["}"]
  | .query x q =>
    ["let",x,"=","Command","::","new","(","env","::","var_os","(",quote q.key,")",".","expect","(",
     quote q.missing,")",")",".","args","("] ++ array q.args ++
    [")",".","output","(",")",".","expect","(",quote q.spawn,")",";","if","!",x,".","status",".",
     "success","(",")","{","panic","!","(",quote q.status,")",";","}"] ++ update hash [x,".","stdout"]

def Feed.contribute (fs : Files) (paths : List RustPaths.Path) (env : Env) (h : Host)
    (s : Stream) : Feed → Action
  | .files _ watch why sep => BuildOps.files fs h watch why sep s paths
  | .variables _ keys sep => .ok (BuildOps.named env keys sep s)
  | .matching _ _ _ starts sep => .ok (BuildOps.matching env starts sep s)
  | .query _ q => BuildOps.command env h q s

structure Script where
  walk : Walker
  first : RustSegment.Code
  block : ListBlock
  hash : String
  feeds : List Feed
  result : String
  byte : String
  label : String

def Script.ok (s : Script) : Bool := Id.run do
  let some bound := s.first.scope [] | return false
  let moves := s.feeds.filter fun f => match f with | .files .. => true | _ => false
  return s.walk.ok && s.block.ok s.walk bound &&
    namesOK [s.hash,s.block.var,s.result,s.byte] && moves.length ≤ 1 &&
    s.feeds.all (Feed.ok s.hash s.block.var) && plain s.label

def imports : Tokens :=
  ["use","sha2","::","{","Digest",",","Sha256","}",";",
   "use","std","::","{","env",",","fs",",","path","::","{","Path",",","PathBuf","}",",",
    "process","::","Command","}",";"]

def Script.start (s : Script) : Tokens := imports ++ s.walk.tokens ++ ["fn","main","(",")","{"]

def Script.finish (s : Script) : Tokens :=
  ["let",s.result,"=",s.hash,".","finalize","(",")",".","iter","(",")",".","map","(","|",s.byte,"|",
   "format","!","(",quote ("{" ++ s.byte ++ ":02x}"),")",")",".","collect","::","<","String",">",
   "(",")",";","println","!","(",quote (s.label ++ "{" ++ s.result ++ "}"),")",";","}"]

def Script.tokens (s : Script) : Tokens :=
  s.start ++ s.first.tokens ++ s.block.tokens s.walk ++
  ["let","mut",s.hash,"=","Sha256","::","new","(",")",";"] ++
  s.feeds.flatMap (Feed.tokens s.hash s.block.var) ++ s.finish

-- Check the whole input, even the untaken branches, before any result.
-- The case of an unmatched program remains open. There is no substring
-- search, handpicked entry offset or unchecked continuation.
def recognized (s : Script) (src : Bytes) : Bool :=
  s.ok && src.all (· < 128) &&
    ((s.tokens.foldlM piece src).any fun rest => (RustSegment.trivia rest).isEmpty)

def collect (s : Script) (fs : Files) (cwd : List String) (windows : Bool)
    (env : Env) (h : Host) : Option Action := do
  guard (BuildOps.validEnv env)
  let first ← s.first.eval env {}
  let initial : Stream := {lines := [first.output]}
  if initial.interrupted h then return .error (initial,.write)
  match ← RustPaths.select fs h.view windows cwd s.block.seeds s.block.scans with
  | .failed msg err => return .error (initial,.directory msg err)
  | .ready paths =>
    return s.feeds.foldlM (Feed.contribute fs paths env h) initial

def evaluate (s : Script) (fs : Files) (cwd : List String) (windows : Bool)
    (env : Env) (h : Host) : Option Report := do
  BuildOps.finish h s.label (← collect s fs cwd windows env h)

def run (s : Script) (src : Bytes) (fs : Files) (cwd : List String)
    (windows : Bool) (env : Env) (h : Host) : Option Report := do
  guard (recognized s src)
  evaluate s fs cwd windows env h

theorem inputBound {s src fs cwd windows env h report}
    (ok : run s src fs cwd windows env h = some report) :
    recognized s src ∧ evaluate s fs cwd windows env h = some report := by
  by_cases hit : recognized s src = true
  · exact ⟨hit,by simpa [run,hit,guard] using ok⟩
  · simp [run,hit,guard,show (failure : Option Unit) = none from rfl] at ok

end Independent.BuildScript
