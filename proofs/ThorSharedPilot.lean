import ThorSharedRoute

/- Ordinary directory requests corresponding to the two published pilot
   files. Their source domains are fixed *before* calling the compiler.
   No hypothesis of parser success, selected edits, delivery or output. -/
namespace ThorSharedPilot
open ThorScalar ThorScalarDelivery ThorSharedRoute
open ThorSharedOutput (targetFile validSalt shadowed full)
open ThorIndexPublish (Tracked)
set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

def exampleFile (lib : Bool) : File :=
  if lib then ⟨ascii "calc",ascii "scale",ascii "a",
    [⟨ascii "inverted",ascii "9",45⟩,⟨ascii "scaled",ascii "12",42⟩]⟩
  else ⟨ascii "main",ascii "quad",ascii "x",[⟨ascii "result",ascii "4",42⟩]⟩

theorem edits (lib : Bool) : matchesFile lib (exampleFile lib) := by
  unfold matchesFile
  cases lib <;> decide +kernel

theorem ordinary (lib : Bool) {w d salt}
    (files : present w (text .thor lib (exampleFile lib))) (managed : Tracked scope d)
    (freshName : validSalt salt) (W : Type) (es slot h) :
    Preserved lib (exampleFile lib) W salt es slot w d h := by
  apply transfer _ _ (edits lib) files managed freshName
  · cases lib <;> decide +kernel
  · cases lib <;> decide +kernel

-- A separate, observational bridge for arbitrary scalar files. A target
-- cannot establish source validity, and the runner must supply the actual
-- source and target bytes independently. Makes no availability claim.
def compare (lib : Bool) (salt s raw : Bytes) : Bool := Id.run do
  let some f := read .thor lib s | return false
  return s.length ≤ 65536 && validSalt salt && full salt lib f == raw

theorem observation {lib salt s raw} (ok : compare lib salt s raw) (W : Type) (h) :
    domain (request lib h) s ∧
    ∃ qual, ThorBoundary.Refines (source 64 W) (targetFile 64 W salt qual)
      (request lib h) s raw := by
  cases e : read .thor lib s with
  | none => simp [compare,e] at ok
  | some f =>
    simp [compare,e] at ok
    obtain ⟨⟨len,name⟩,same⟩ := ok
    obtain ⟨admissible,rfl⟩ := exact_read.mp e
    subst raw
    exact ⟨⟨by cases lib <;> rfl,len,f,admissible,rfl⟩,_,
      ThorSharedOutput.preserves (by decide) W _ name admissible⟩
-- For any further concrete file, discharge the edit calculation for
-- those very bytes. An observation alone does not establish this link.
def replay (lib : Bool) (salt s raw : Bytes) (args : List String) : Bool := Id.run do
  let some f := read .thor lib s | return false
  return args == (command lib).2.1 && compare lib salt s raw &&
    ThorSharedRender.prepare true (key lib) (input s) == some (ThorSharedRender.expected lib f)

theorem replayed {lib salt s raw args w d}
    (ok : replay lib salt s raw args) (files : present w s) (managed : Tracked scope d)
    (W : Type) (es slot h) :
    ∃ c : ThorShipCall.Call, ∃ final qual, c.2.1 = args ∧ build lib salt es slot w d = some (c,final) ∧
      consumeDir c final = some raw ∧
      (∀ p, scope p = true → final.files p = packageImage raw p) ∧
      ThorBoundary.Refines (source 64 W) (targetFile 64 W salt qual) (request lib h) s raw := by
  cases e : read .thor lib s with
  | none => simp [replay,e] at ok
  | some f =>
    simp [replay,e] at ok
    obtain ⟨⟨argv,seen⟩,ran⟩ := ok
    simp [compare,e] at seen
    obtain ⟨⟨_,name⟩,same⟩ := seen
    obtain ⟨valid,rfl⟩ := exact_read.mp e
    subst raw
    exact ⟨_,_,_,argv.symm,available (lib:=lib) (f:=f) ran files salt es slot d,
      consumed lib d _,ThorIndexPublish.exact_files managed _,
      ThorSharedOutput.preserves (by decide) W _ name valid⟩

-- State the same correctness contract as for the direct route. Choose
-- the family by source grammar alone, independently of any compiler run.
def examples (W : Type) : Model 64 W :=
  { (source 64 W) with
    valid := fun r s =>
      r = request r.object r.history ∧ s = text .thor r.object (exampleFile r.object) }

def directory (w : ThorShipReads.World) (s : Bytes) : ThorShipReads.World
  | .binding "." => some (.resolved "input")
  | .listing "input" => some (.members ["pilot.thor"])
  | .file "input" "pilot.thor" => some (.data (s.map UInt8.toNat))
  | q => w q

def translate (w : ThorShipReads.World) (d : ThorIndexPublish.Disk) (salt : Bytes)
    (es : List ThorShipStore.Event) (slot : Nat) (r : Request) (s : Bytes) : Option Bytes :=
  (ThorSharedRoute.build r.object salt es slot (directory w s) d).bind
    fun (c, final) => consumeDir c final

theorem correct {d salt} (managed : Tracked scope d) (freshName : validSalt salt)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (examples W) (targetFile 64 W salt false)
      (translate w d salt es slot) := by
  intro r s valid
  obtain ⟨lib,fs,i,h⟩ := r
  change (⟨lib,fs,i,h⟩ : Request) = request lib h ∧ s = text .thor lib (exampleFile lib) at valid
  obtain ⟨eq,rfl⟩ := valid
  have files : present (directory w (text .thor lib (exampleFile lib)))
      (text .thor lib (exampleFile lib)) := ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,_,_,final,raw,built,sent,_,ref⟩ := ordinary lib files managed freshName W es slot h
  rw [eq]
  have unshadowed : shadowed (exampleFile lib) = false := by cases lib <;> decide +kernel
  rw [unshadowed] at ref
  refine ⟨raw,?_,ref.valid,ref.interface_eq,ref.accepts,ref.progress,ref.allowed⟩
  unfold translate
  change (ThorSharedRoute.build lib salt es slot _ d).bind _ = _
  rw [built]
  exact sent

-- Both directions for the modeled observation. This check cannot
-- systematically reject a package covered by ordinary.
theorem replay_iff {lib salt w d} (files : present w (text .thor lib (exampleFile lib)))
    (freshName : validSalt salt) (es slot raw args) :
    replay lib salt (text .thor lib (exampleFile lib)) raw args = true ↔
      ∃ c final, ThorSharedRoute.build lib salt es slot w d = some (c,final) ∧
        c.2.1 = args ∧ consumeDir c final = some raw := by
  have valid : admissible lib (exampleFile lib) := by cases lib <;> decide +kernel
  have small : (text .thor lib (exampleFile lib)).length ≤ 65536 := by cases lib <;> decide +kernel
  have reads : read .thor lib (text .thor lib (exampleFile lib)) = some (exampleFile lib) :=
    exact_read.mpr ⟨valid,rfl⟩
  have ready := available (edits lib) files salt es slot d
  have plan := edits lib
  unfold matchesFile at plan
  have equivalence : replay lib salt (text .thor lib (exampleFile lib)) raw args = true ↔
      args = (ThorSharedRoute.command lib).2.1 ∧ full salt lib (exampleFile lib) = raw := by
    simp [replay,compare,reads,plan,small,freshName]
  rw [equivalence]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,ready,rfl,consumed ..⟩
  · rintro ⟨c,final,ok,eq,got⟩
    rw [ready] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rw [consumed] at got
    exact ⟨eq.symm,Option.some.inj got⟩
end ThorSharedPilot
