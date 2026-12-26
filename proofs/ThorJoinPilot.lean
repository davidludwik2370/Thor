import ThorJoinDriver
import ThorRenderBoundary

/- Ordinary scalar files. Derive the target read from the argument vector.
   The file handed to Odin, not a saved rendering or a certificate, supplies
   the observations. Directory packages use the separate listing theorem. -/
namespace ThorJoinPilot
open ThorScalar ThorScalarDelivery ThorScalarDriver ThorBoundary
open ThorJoinDriver
open ThorIndexPublish (Disk)
open ThorShipPublish (image)
open ThorPrintSyntax (bytes)
open ThorShipCall (Call Options)
open ThorShipReads (resource run)

def encode (b : Bytes) := b.map UInt8.toNat
def decode (b : ThorInput.Bytes) := b.map Nat.toUInt8

theorem roundtrip (b) : decode (encode b) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [encode,decode] at *; exact ih

def request (r : Request) : ThorShipInput.Request :=
  ⟨.build,("",""),r.flags.map spell,[],[]⟩
def options (r : Request) (o : Options) : Options :=
  {o with file := true, flags := r.flags.map spell ++ o.flags, raw := false}

-- Opening a directory, attempting a second entry or changing the verb is
-- never evidence of the direct -file translation.
def openTarget (d : Disk) : Option Call → Option Bytes
  | some (_,"build"::target::"-file"::_,_) => (d.files (bytes target)).map decode
  | _ => none

def send (d : Disk) (o : Options) (r : Request) (out : Bytes) :=
  let want := image [(bytes o.target,encode out)]
  let after := ThorIndexPublish.publish d want
  match drive (ε:=Unit) (request r) false false (.accepted (options r o))
      (.error ()) (.error ()) (fun _ => .ok 0) with
  | .ok (.invoke _ c) => openTarget after (some c)
  | _ => none

theorem handoff (d o r out) : send d o r out = some out := by
  let want := image [(bytes o.target,encode out)]
  have placed : want (bytes o.target) = some (encode out) := by simp [want,image]
  change ((ThorIndexPublish.publish d want).files (bytes o.target)).map decode = _
  rw [ThorShipPublish.installed d _ _ placed,Option.map_some,roundtrip]

def attempt (r : Request) (s : Bytes) : Option Bytes := do
  let object ← recognize (r.flags.map spell)
  if s.length > 65536 then none else ThorScalarRust.execute object s

def launch (d : Disk) (o : Options) (fallback : Fallback) (r : Request) (s : Bytes) :=
  match attempt r s with
  | none => fallback r s
  | some out => send d o r out

-- This equation is independent of validity. A decline takes the original
-- bytes and flags to the ordinary loader once. No general pass is assumed
-- correct or even available for the closed pilot.
theorem joins (d o fallback r s) : launch d o fallback r s = start fallback r s := by
  cases h : recognize (r.flags.map spell) with
  | none => simp [launch,attempt,start,h]
  | some b =>
    by_cases big : s.length > 65536
    · simp [launch,attempt,start,h,big]
    cases e : ThorScalarRust.execute b s <;> simp [launch,attempt,start,h,big,e,handoff,delivered]

theorem production {w} (width : 32 ≤ w) (W : Type) (d o fallback) :
    Correct (source w W) (target w W) (launch d o fallback) := by
  intro r s ok
  rw [joins]
  exact ThorScalarDriver.production width W fallback r s ok

def file (world : ThorShipReads.World) (base name : String) (d : Disk) (o : Options) (fallback : Fallback) (r : Request) : Option Bytes := do
  let some raw ← run world (resource base name) | none
  launch d o fallback r (decode raw)

theorem missing {world base name d o fallback r}
    (miss : run world (resource base name) ≠ none → run world (resource base name) = some none) :
    file world base name d o fallback r = none := by
  by_cases h : run world (resource base name) = none
  · simp [file,h]
  · simp [file,miss h]

-- No certificate or opt-in mode, and no hypotheses about the parser,
-- transformation, emitter, fallback, cache content or previous outputs.
def plain (history : History) (key : Nat) : Request := ⟨false,[],key,history⟩
theorem ordinaryFile {w world base name dir s} (width : 32 ≤ w) (W : Type)
    (binds : world (ThorShipReads.Query.binding base) = some (.resolved dir))
    (reads : world (.file dir name) = some (.data (encode s)))
    (word : ['-'].isPrefixOf name.toList = false) (history key)
    (ok : domain (plain history key) s) (d o fallback) :
    ThorJoinEntry.classify "build" [name] [] false true = .translate .native ∧
    ThorJoinEntry.source [name] = name ∧
    ∃ t, file world base name d o fallback (plain history key) = some t ∧
      Refines (source w W) (target w W) (plain history key) s t := by
  have read := ThorShipReads.bound.mpr ⟨dir,binds,reads⟩
  have sep : name ≠ "--" := fun e => by subst name; exact (by decide : ['-'].isPrefixOf "--".toList ≠ false) word
  have ver : "--version" ≠ name := fun e => by subst name; exact (by decide : ['-'].isPrefixOf "--version".toList ≠ false) word
  refine ⟨?_,?_,?_⟩
  · have hv : ThorJoinEntry.version ["build",name] = false := by
      simp [ThorJoinEntry.version,ThorJoinEntry.heads,sep,ver,
        show ThorJoinEntry.takes "build" = false by decide]
    rw [ThorJoinEntry.classify,hv]; decide
  · simp [ThorJoinEntry.source,ThorJoinEntry.heads,sep,word]
  · simp [file,read,roundtrip]
    exact production width W d o fallback _ _ ok

end ThorJoinPilot
