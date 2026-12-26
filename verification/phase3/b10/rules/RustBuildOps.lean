import RustPaths

/- Operations on a script's observable inputs. Only external library
   primitives get abstract meanings. The process receives its executable
   and actual arguments. The digest receives only the ordered byte stream. -/
namespace Independent.BuildOps
open Cargo (Bytes Files ascii)
open Cargo.Inputs (Env)
open RustPaths (View Trouble Path)
set_option autoImplicit false

structure Reply where
  success : Bool
  stdout : Bytes

structure Host where
  view : View := {}
  unreadable : String → Bool := fun _ => false
  output : String → List String → Option Reply
  digest : Bytes → Bytes
  -- A stdout error can interrupt a write. Account for the visible prefix.
  writeLimit : Option Nat := none

inductive Failure where
  | directory (message : String) (reason : Trouble)
  | read (message : String) (file : String)
  | missing (message : String)
  | spawn (message : String)
  | status (message : String)
  | write
  deriving Repr, BEq

structure Report where
  stdout : Bytes
  error : Option Failure
  deriving Repr, BEq

-- Unicode environment with distinct native names and a regular file tree.
-- Use UTF-8 for strings, never code points as bytes for non-ASCII data.
def utf8 (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat

def validEnv (env : Env) : Bool :=
  let keys := env.map Prod.fst
  keys.eraseDups.length == keys.length && env.all fun (k,v) =>
    !k.isEmpty && !k.contains '=' && !k.contains '\x00' && !v.contains '\x00'

structure Stream where
  lines : List Bytes := []
  chunks : List Bytes := []

def Stream.publish (s : Stream) (line : String) : Stream :=
  {s with lines := (utf8 line ++ [10]) :: s.lines}

def Stream.insert (s : Stream) (bs : Bytes) : Stream :=
  {s with chunks := bs :: s.chunks}

def Stream.pair (s : Stream) (name value : Bytes) (sep : Nat) : Stream :=
  (((s.insert name).insert [sep]).insert value).insert [sep]

def Stream.input (s : Stream) := s.chunks.reverse.flatten
def Stream.written (s : Stream) := s.lines.reverse.flatten

def Stream.interrupted (s : Stream) (h : Host) :=
  h.writeLimit.any (fun n => n < s.written.length)

def Stream.report (s : Stream) (h : Host) (err : Option Failure) : Report :=
  let out := s.written
  match h.writeLimit with
  | some limit => if limit < out.length then ⟨out.take limit,some .write⟩ else ⟨out,err⟩
  | none => ⟨out,err⟩

theorem pairOrder (s : Stream) (x y : Bytes) (sep : Nat) :
    (s.pair x y sep).input = s.input ++ x ++ [sep] ++ y ++ [sep] := by
  simp [Stream.pair,Stream.insert,Stream.input,List.append_assoc]

-- A file path is printed before the read can fail. The physical key
-- selects bytes, while the original PathBuf spelling goes to the stream.
abbrev Action := Except (Stream × Failure) Stream

def files (fs : Files) (h : Host) (watch failure : String) (sep : Nat)
    (initial : Stream) (paths : List Path) : Action :=
  paths.foldlM (fun s p => do
    let after := s.publish (watch ++ p.spelling)
    if after.interrupted h then throw (after,.write)
    let bytes := if h.unreadable p.address then none else RustPaths.contents fs p
    let some data := bytes | throw (after,.read failure p.spelling)
    return after.pair (utf8 p.spelling) data sep) initial

def named (env : Env) (keys : List String) (sep : Nat) (s : Stream) : Stream :=
  keys.foldl (fun state name =>
    state.pair (utf8 name) (utf8 ((env.lookup name).getD "")) sep) s

def matching (env : Env) (starts : String) (sep : Nat) (s : Stream) : Stream :=
  let selected := env.filter fun p => p.1.startsWith starts
  -- Keys are distinct. Pair ordering therefore only needs the first field.
  let ordered := selected.mergeSort (fun a b => decide (a.1 ≤ b.1))
  ordered.foldl (fun state p => state.pair (utf8 p.1) (utf8 p.2) sep) s

structure Query where
  key : String
  missing : String
  args : List String
  spawn : String
  status : String
  deriving Repr, BEq

def command (env : Env) (h : Host) (q : Query) (s : Stream) : Action := do
  let some exe := env.lookup q.key | throw (s,.missing q.missing)
  let some reply := h.output exe q.args | throw (s,.spawn q.spawn)
  if !reply.success then throw (s,.status q.status)
  return s.insert reply.stdout

theorem commandInput (env : Env) (h : Host) (q : Query) (s : Stream)
    (exe : String) (bs : Bytes) (found : env.lookup q.key = some exe)
    (answer : h.output exe q.args = some ⟨true,bs⟩) :
    command env h q s = .ok (s.insert bs) := by
  simp [command,found,answer]
  rfl

def hex (bs : Bytes) : String :=
  let digit := fun n => Char.ofNat (if n < 10 then n + 48 else n + 87)
  String.ofList (bs.flatMap fun b => [digit (b / 16),digit (b % 16)])

def finish (h : Host) (label : String) (a : Action) : Option Report := do
  match a with
  | .error (s,why) => return s.report h (some why)
  | .ok s =>
    let contents := s.input
    guard (contents.all (· < 256))
    let bs := h.digest contents
    guard (bs.length == 32 && bs.all (· < 256))
    return (s.publish (label ++ hex bs)).report h none

theorem failed (h : Host) (label : String) (s : Stream) (why : Failure) :
    finish h label (.error (s,why)) = some (s.report h (some why)) := rfl

end Independent.BuildOps
