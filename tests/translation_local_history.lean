import ThorLocalHistory
import translation_local_native

open ThorLocalNative ThorLocalTyping ThorLocalHistory LocalNativeTests
open ThorLocalEmission (tokensAt)
open ThorInput (Bytes)
open ThorLocalAccess (frozen)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

namespace LocalHistoryTests

def fixture (raw : Bytes) (c : Context) (extra : Bindings) (fs : Factories) (suffix : String) :
    Inputs :=
  let s := scope extra
  ⟨true,[],rules raw,accepts,fun _ _ => none,s,store extra,summaries raw s,c,fs,bytes suffix,[]⟩

-- Lift each real 8.1f observation through every history. The declaration
-- position and external fixture facts stay fixed, even for a fresh worker.
def replayFrom (h : History) (w : Image) (raw : Bytes) (pos : Nat) (c : Context)
    (extra : Bindings) (fs : Factories) (suffix : String) (actual : Evidence) :=
  let skip := (((tokensAt raw 0).getD []).takeWhile (·.pos < pos)).length
  validate (fun img _ => fixture img.source c extra fs suffix) h {w with source := raw}
    ⟨skip,0⟩ actual

theorem replayFresh (h w raw pos c extra fs suffix actual) :
    replayFrom h w raw pos c extra fs suffix actual =
      LocalNativeTests.check raw pos c extra fs suffix actual := by
  unfold replayFrom
  rw [validateExact rfl]
  rfl

-- Every request goes to the same bucket, even across schema, source and
-- parser changes. Decode failures fall through rather than caching a
-- negative semantic answer.
def codec (tag : Nat) : Codec where
  schema := [tag]
  bucket := fun _ => 0
  pack := fun r => tag :: r.source
  unpack := fun data k =>
    if data.head? == some tag then some (parseAt data.tail k) else none
  law := by intro r k x; simp; exact Eq.symm

def disk : Disk :=
  {digest := ⟨fun _ => List.replicate 64 0,by simp⟩, arena := codec 1, raw := codec 2}

def src : Image := ⟨bytes "x: int > y;",[0],[],[],"macos",[],[],false,true,true⟩
def edit := {src with source := bytes "x: int = y;"}
def parserChange := {src with parser := [1]}
def dep := {src with files := [([1],some [42])]}
def off := {src with defines := [("A",true),("A",false)]}
def onAgain := {off with defines := off.defines ++ [("A",true)]}
def key : Key := ⟨0,0⟩

-- The declaration requires int. A new module, build mode or specialization
-- can change the type of y without changing even one parser byte.
def env (w : Image) (k : Key) : Inputs :=
  let changed := !w.files.isEmpty || w.debug || k.specialization != 0
  let t := if changed then atom "bool" else int
  {fixture w.source ⟨7,some 3,"t"⟩ [("y",localSymbol lib 99 t)] [] "" with
    selected := w.target != "omit"
    path := [(.config "A" true,true),(.pending,false)]
    needs := if w.assertions then [] else [9]}

def first : State := ⟨src,disk,ThorFrontCache.empty false⟩
def start (es : List Event) := run env first es
def hit (s : State) (w : Image) :=
  (fetch disk.digest disk.arena s.disk.arenas w 0).isSome
def cache := start [.publishArena src true,.publishRaw src true]
example : hit cache src = true := by decide +kernel
example : hit cache edit = false := by decide +kernel
example : hit cache parserChange = false := by decide +kernel
example : hit cache dep = true := by decide +kernel
example : (fetch disk.digest disk.raw cache.disk.arenas src 0).isSome = false := by decide +kernel
example : hit (start [.publishArena src true,.publishArena edit false]) src = true := by decide +kernel
example : hit (start [.publishArena src true,.publishArena edit true]) src = false := by decide +kernel
example : hit (start [.publishArena src true,.evict (fun _ => false)]) src = false := by decide +kernel
example : (fetch disk.digest disk.arena cache.disk.arenas src 5).isSome = true := by decide +kernel
example : (readDisk cache.disk src 5).isSome = false := by decide +kernel

def grade : Result → Nat
  | .inactive => 0
  | .active none => 1
  | .active (some p) => if frozen p.item then 2 else 3

def outcomes (es : List Event) := (trace env first es).map grade

example : outcomes [.compile key,.compile key,.compile ⟨0,1⟩,.compile key,
    .change dep,.compile key,.compile key,.change src,.compile key] =
    [2,2,1,2,1,1,2] := by decide +kernel
example : outcomes [.publishRaw src true,.publishArena edit true,.compile key,
    .change edit,.compile key,.policy true false,.change src,.compile key,
    .policy false true,.change edit,.compile key] = [2,3,2,3] := by decide +kernel
example : outcomes [.compile key,.change off,.compile key,.change onAgain,.compile key,
    .change {src with target := "omit"},.compile key,.change {src with debug := true},
    .compile key,.restart,.change src,.compile key] = [2,0,2,0,1,2] := by decide +kernel

def lookup (es : List Event) := ThorFrontCache.lookup (start es).memo key
example : ((lookup [.compile key]).bind id).isSome = true := by decide +kernel
example : (lookup [.change dep,.compile key]).isSome = true := by decide +kernel
example : ((lookup [.change dep,.compile key]).bind id).isSome = false := by decide +kernel
example : (lookup [.compile key,.change dep]).isSome = false := by decide +kernel
example : (lookup [.compile key,.change src]).isSome = true := by decide +kernel
example : (lookup [.compile key,.change {src with bounds := false}]).isSome = false := by decide +kernel
example : (lookup [.compile key,.change {src with files := [([1],none)]}]).isSome = false := by decide +kernel
example : (lookup [.compile key,.change {src with tools := [[1]]}]).isSome = false := by decide +kernel
example : (lookup [.compile key,.change {src with options := ["-o:speed"]}]).isSome = false := by decide +kernel
example : (lookup [.compile key,.fork true true]).isSome = true := by decide +kernel
example : (lookup [.compile key,.fork true false]).isSome = false := by decide +kernel
example : (lookup [.compile key,.retry]).isSome = true := by decide +kernel
example : (lookup [.cutoff key none [7]]).isSome = false := by decide +kernel
example : outcomes [.compile key,.cutoff key none [7],.compile key,.retry,.compile key] =
    [2,2,2] := by decide +kernel
def pending : List Event := [.change {src with assertions := false},.tracking true,.compile key]
example : (start pending).memo.pending = [9] := by decide +kernel
example : (lookup (pending ++ [.retry])).isSome = false := by decide +kernel
example : (lookup (pending ++ [.fork true true])).isSome = false := by decide +kernel
example : (lookup [.change {src with assertions := false},.compile key,.tracking true]).isSome =
    false := by decide +kernel

-- Hold a single memo alive while different #run records are offered.
-- A stale packet must not select a different arm or hide a type failure.
def job (w : Image) : ThorReuse.Inputs :=
  ⟨⟨.normal,w.debug,[0],[0],[],w.tools,1⟩,[],w.files,
   ⟨⟨.scalar,[[.add 1]],false⟩,false,false,.call ⟨6,true,false,0,5,10⟩⟩⟩
def candidate (n : Nat) : Records := fun _ _ _ => some ⟨job src,ThorFresh.integer n⟩
def interpret : Interpret := fun w k values =>
  {env w k with selected := decide (values = [.folded ⟨.scalar,[7]⟩])}
def sequence : List (Event × Records) := [
    (.compile key,candidate 8),(.compile key,candidate 7),(.restart,candidate 0),
    (.compile key,fun _ _ _ => none),(.change dep,candidate 7),(.compile key,candidate 7)]
example : (playback (fun w _ => [job w]) interpret first sequence).map grade = [2,2,2,1] :=
  by decide +kernel

-- A report for the old declaration cannot validate the new one, even
-- when the source and generated statement have the same width.
def saved : History := ⟨src,cache.disk,[.compile key,.fork true true]⟩
def reuseReport (w : Image) :=
  let i := env src key
  match after env saved src key with
  | .active (some p) =>
    validate env saved w key (report i.scope i.factories i.ctx i.suffix p)
  | _ => false
example : reuseReport src = true := by decide +kernel
example : reuseReport edit = false := by decide +kernel
example : reuseReport dep = false := by decide +kernel
example : reuseReport off = false := by decide +kernel

-- Read the actual stored permission, independently of the new parser
-- marker. Reusing responses by token position alone gets BOTH edits wrong.
def mayWrite (s : State) : Option Bool := do
  let .active (some p) := (build env s key).1 | none
  let [(_,cell)] := p.batch | none
  return ThorLocalAccess.allows (fun _ _ => none) cell [] .write

def warmMutable := start [.change edit,.compile key]
def warmLocked := start [.compile key]
example : mayWrite (switchTo warmMutable src) = some false := by decide +kernel
example : mayWrite (switchTo warmLocked edit) = some true := by decide +kernel
-- Negative controls intentionally bypass switchTo, outside the permitted
-- histories. These should disagree with the two results immediately above.
example : mayWrite {warmMutable with image := src} = some true := by decide +kernel
example : mayWrite {warmLocked with image := edit} = some false := by decide +kernel
example : grade (build env {warmLocked with image := dep} key).1 = 2 := by decide +kernel
example : grade (build env (switchTo warmLocked dep) key).1 = 1 := by decide +kernel

end LocalHistoryTests
open LocalHistoryTests
