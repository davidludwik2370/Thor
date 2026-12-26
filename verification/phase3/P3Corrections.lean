import P3Client
import P3Exact

/- Only writes visible in the real terminal history enter the edit
   relation. An edit proposal is neither a write nor evidence that a
   proposed replacement works. Observe one final replacement per changed
   file, including its contents just before the replacement. -/
namespace Production.Corrections
open PartC Native
open ThorInput (Bytes word)
set_option autoImplicit false

abbrev Batch := List SourceWrite
def address (w : SourceWrite) := (w.dir,w.file)

def applyDisk (writes : Batch) (disk : ThorShipReads.World) : ThorShipReads.World
  | .file d f =>
    match (writes.map fun w => (address w,w.updated)).lookup (d,f) with
    | some b => some (.data b)
    | none => disk (.file d f)
  | q => disk q

def revised (x : Input) (writes : Batch) : Input :=
  {x with source := applyDisk writes x.source}

-- An operand or program argument spelling --apply is just data.
def switchOn (c : Argv.Command) (name : String) :=
  c.options.any fun f => f.head == name && f.operand.isNone

def yes (bs : Bytes) :=
  let line := (bs.takeWhile (· != 10)).map fun n => if 65 ≤ n && n ≤ 90 then n+32 else n
  let blanks := fun n => [9,11,12,13,32].contains n
  let answer := ((line.dropWhile blanks).reverse.dropWhile blanks).reverse
  answer == word "y" || answer == word "yes"

def permits (x : Input) (c : Argv.Command) :=
  c.action == .vet && x.overlays.isEmpty &&
    (if switchOn c "--ask" then !switchOn c "--apply" && yes x.stdin else switchOn c "--apply")

def edited (x : Input) (c : Argv.Command) :=
  permits x c && switchOn c "--apply" && !switchOn c "--ask" &&
    Client.ordinary {c with options := c.options.filter (·.head != "--apply")}

-- Every proposed source replacement must match the exact selected
-- snapshot. A listing entry alone, a stale buffer or the bytes of a
-- same-named file in a dependency cannot justify a change.
def Fresh (x : Input) (i : Origins.Prepared) (w : SourceWrite) :=
  x.source (.file w.dir w.file) = some (.data w.prior) ∧
  Physical.overrideAt x.overlays w.dir w.file = none ∧
  ⟨w.dir,w.file,w.prior⟩ ∈ i.entries ∧
  w.file.endsWith ".thor" ∧ w.prior ≠ w.updated ∧ Scope.bytes w.updated

def Bound (p : Platform) (x : Input) (ws : Batch) :=
  (ws.map address).Nodup ∧ ∃ i,
    ThorShipReads.run (Physical.effective x) (Origins.prepare p (Origins.request x)) = some i ∧
    ∀ w ∈ ws, Fresh x i w

-- Record the source location map alongside the mathematical edit
-- witness. All spans refer to the OLD file. Adjacent rewrites and a
-- marker inserted before a replacement are allowed, overlap is not.
structure Change where
  lo : Nat
  hi : Nat
  text : Bytes
  deriving DecidableEq

def splice : Bytes → Nat → List Change → Option Bytes
  | bytes,_,[] => some bytes
  | bytes,atPos,e::es => do
    guard (atPos ≤ e.lo && e.lo ≤ e.hi && e.hi ≤ atPos + bytes.length)
    let tail ← splice (bytes.drop (e.hi - atPos)) e.hi es
    return bytes.take (e.lo - atPos) ++ e.text ++ tail

abbrev Script := List ((String × String) × List Change)

-- Right bias for starts, left bias for ends. A span ending before
-- an inserted attribute does not grow to include the attribute.
def offset (start : Bool) (pos : Nat) : Nat → Nat → List Change → Nat
  | old,new,[] => new + (pos - old)
  | old,new,e::es =>
    if pos < e.lo || (pos == e.lo && !start) then new + (pos - old)
    else if pos < e.hi then new + (e.lo - old) + (if start then 0 else e.text.length)
    else offset start pos e.hi (new + (e.lo - old) + e.text.length) es

def moved (plan : Script) (site : Site) : Site :=
  match plan.find? (fun ((d,f),_) => Origins.key d f == site.1) with
  | none => site
  | some (_,es) =>
    let lo := offset true site.2.1 0 0 es
    (site.1,lo,max lo (offset false site.2.2 0 0 es))

def rebase (plan : Script) : Observation → Observation
  | .finite es (.trapped site msg) s => .finite es (.trapped (moved plan site) msg) s
  | o => o

end Production.Corrections
