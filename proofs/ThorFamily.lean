import ThorFamilyApply
import ThorSharedPilot

/- General scalar directory proof. This reader uses the common byte
   scanner and an integer-only projection, not the full packet reader.
   Keep agreement with the latter a separately checkable obligation. -/
namespace ThorFamily
open ThorScalar ThorScalarDelivery ThorSharedRoute
open ThorFamilyLex (enc)
open ThorFamilyPlan (readPlan planned enough)
open ThorSharedRender (assemble expected)
open ThorSharedOutput (full validSalt shadowed targetFile header guards pre)
open ThorIndexPublish (Tracked publish)
open ThorSharedPilot (directory)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def layout (img : ThorFrontDiscovery.Image) : Bool := Id.run do
  let some abi := ThorSemanticLayout.target img | return false
  let some size := ThorSemanticLayout.leaf abi (.atom "int" false) | return false
  return size.bytes == 8 && size.alignment == 8 && size.cells == 1

def project (k : ThorShipStore.Key) (img : ThorFrontDiscovery.Image) :
    Option ThorSharedRender.View := do
  let [file] := img.disk | none
  guard (layout img)
  let ts ← ThorFrontLex.scan file.raw 0
  let p ← readPlan (k.2 == "object") 65536 ts
  ThorFamilyDispatch.view file.raw p

def prepare : Reader := fun k img => (project k img).bind assemble

theorem projected {lib f} (ok : admissible lib f) (size : (text .thor lib f).length ≤ 65536) :
    project (key lib) (input (text .thor lib f)) = some (ThorFamilyApply.sourceView lib f) := by
  have bit : ((key lib).2 == "object") = lib := by cases lib <;> rfl
  have inline (s : Bytes) : project (key lib) (input s) =
      (ThorFrontLex.scan (enc s) 0).bind (fun ts =>
        (readPlan ((key lib).2 == "object") 65536 ts).bind (ThorFamilyDispatch.view (enc s))) := by
    have abi : layout (input s) = true := by
      change layout (input []) = true
      decide +kernel
    simp only [input] at abi
    simp only [project,input]
    simp only [abi]
    rfl
  rw [inline,bit,ThorFamilyLex.scanned ok,Option.bind_some,
    planned ok (enough size),Option.bind_some,ThorFamilyApply.selected ok]

theorem edits {lib f} (ok : admissible lib f) (size : (text .thor lib f).length ≤ 65536) :
    prepare (key lib) (input (text .thor lib f)) = some (expected lib f) := by
  rw [prepare,projected ok size,Option.bind_some,ThorFamilyApply.rendered]

-- A potentially shadowed type query must be identified from the published
-- file alone. The reader still validates the complete guards and trailer.
def qualified (lib : Bool) (salt raw : Bytes) : Bool :=
  let h := header lib (ThorSharedOutput.names lib raw)
  let call := pre salt ++ ascii "pure_validate_4f53cda18c2baa0c("
  ((raw.drop h.length).drop call.length).head? == some 95

theorem qualification {lib f} (ok : admissible lib f) (salt) :
    qualified lib salt (full salt lib f) = shadowed f := by
  have cut (tail : Bytes) : (header lib (ThorSharedOutput.names lib
      (header lib f ++ tail))).length = (header lib f).length := by
    rw [ThorSharedOutput.recovered ok]; rfl
  have g (rest : Bytes) (b : Bool) :
      (((guards salt lib b f.param ++ rest).drop
        (pre salt ++ ascii "pure_validate_4f53cda18c2baa0c(").length).head? ==
        some 95) = b := by
    let call := pre salt ++ ascii "pure_validate_4f53cda18c2baa0c("
    let query := (if b then pre salt ++ ascii "builtin." else []) ++ ascii "type_of("
    have split : ∃ z, guards salt lib b f.param ++ rest = call ++ (query ++ z) := by
      unfold guards
      unfold call query
      generalize pre salt = p
      generalize ascii "pure_validate_4f53cda18c2baa0c(" = v
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    obtain ⟨z,e⟩ := split
    change (((guards salt lib b f.param ++ rest).drop call.length).head? == some 95) = b
    rw [e,List.drop_left]
    cases b <;> rfl
  dsimp only [qualified,full]
  rewrite [List.append_assoc,List.append_assoc,cut,List.drop_left]
  exact g _ _

def outputModel (W : Type) (salt : Bytes) : Model 64 W :=
  let meaning := fun (r : Request) raw => targetFile 64 W salt (qualified r.object salt raw)
  { valid := fun r t => (meaning r t).valid r t
    api := fun r t => (meaning r t).api r t
    permits := fun r t => (meaning r t).permits r t
    observes := fun r t => (meaning r t).observes r t }

def programs (W : Type) : Model 64 W :=
  { (source 64 W) with
    valid := fun r s => r = request r.object r.history ∧ s.length ≤ 65536 ∧
      ∃ f, admissible r.object f = true ∧ text .thor r.object f = s }

def translate (w : ThorShipReads.World) (d : ThorIndexPublish.Disk) (salt : Bytes)
    (es : List ThorShipStore.Event) (slot : Nat) (r : Request) (s : Bytes) : Option Bytes :=
  (buildWith prepare r.object salt es slot (directory w s) d).bind
    fun (c, final) => consumeDir c final

theorem ordinary {lib f w d salt} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (managed : Tracked scope d) (es slot) :
    ∃ final, buildWith prepare lib salt es slot w d = some (command lib,final) ∧
      consumeDir (command lib) final = some (full salt lib f) ∧
      ∀ p, scope p = true → final.files p = packageImage (full salt lib f) p :=
  ⟨_,availableWith _ (edits ok size) files salt es slot d, consumed ..,
     ThorIndexPublish.exact_files managed _⟩

theorem correct {d salt} (managed : Tracked scope d) (freshName : validSalt salt)
    (W : Type) (w es slot) :
    ThorBoundary.Correct (programs W) (outputModel W salt) (translate w d salt es slot) := by
  intro r s valid
  change r = request r.object r.history ∧ s.length ≤ 65536 ∧
    ∃ f, admissible r.object f = true ∧ text .thor r.object f = s at valid
  obtain ⟨_,size,f,ok,rfl⟩ := valid
  have files : present (directory w (text .thor r.object f))
      (text .thor r.object f) := ⟨rfl,rfl,rfl⟩
  obtain ⟨final,built,sent,_⟩ := ordinary (salt:=salt) ok size files managed es slot
  have ref := ThorSharedOutput.preserves (by decide : 32 ≤ 64) W r freshName ok
  rw [← qualification ok salt] at ref
  refine ⟨full salt r.object f,?_,?_⟩
  · unfold translate
    rewrite [built]
    exact sent
  · exact ⟨ref.valid,ref.interface_eq,ref.accepts,ref.progress,ref.allowed⟩

-- Replay actual observations. The source reader only classifies the
-- input. Neither it nor the observed Odin bytes supply the edit plan.
def replay (lib : Bool) (salt s raw : Bytes) (args : List String) : Bool := Id.run do
  if !(read .thor lib s).isSome || s.length > 65536 || !validSalt salt then return false
  let some v := prepare (key lib) (input s) | return false
  return args == (ThorSharedRoute.command lib).2.1 && ThorSharedRender.write salt v == raw

theorem replay_iff {lib f salt w d} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (files : present w (text .thor lib f))
    (freshName : validSalt salt) (es slot raw args) :
    replay lib salt (text .thor lib f) raw args = true ↔
      ∃ c final, buildWith prepare lib salt es slot w d = some (c,final) ∧
        c.2.1 = args ∧ consumeDir c final = some raw := by
  have reads : read .thor lib (text .thor lib f) = some f := exact_read.mpr ⟨ok,rfl⟩
  have ready := availableWith _ (edits ok size) files salt es slot d
  have equivalence : replay lib salt (text .thor lib f) raw args = true ↔
      args = (ThorSharedRoute.command lib).2.1 ∧ full salt lib f = raw := by
    simp [replay,reads,edits ok size,Nat.not_lt_of_ge size,freshName,ThorSharedRender.printed]
  rw [equivalence]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,ready,rfl,consumed ..⟩
  · rintro ⟨c,final,built,eq,got⟩
    rw [ready] at built
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj built)
    rw [consumed] at got
    exact ⟨eq.symm,Option.some.inj got⟩

-- Equality is over the input, spans, ordered edits, qualification and
-- sites before assembly. A failing full parser cannot satisfy agreement.
def agrees (lib : Bool) (s : Bytes) :=
  ThorSharedRender.packet true (key lib) (input s) = project (key lib) (input s)

theorem bridge {lib f} (ok : admissible lib f) (size : (text .thor lib f).length ≤ 65536)
    (agreement : agrees lib (text .thor lib f)) : matchesFile lib f := by
  unfold agrees at agreement
  rw [matchesFile,ThorSharedRender.prepare,agreement]
  exact edits ok size

theorem transfer {lib f w d salt} (ok : admissible lib f)
    (size : (text .thor lib f).length ≤ 65536) (agreement : agrees lib (text .thor lib f))
    (files : present w (text .thor lib f)) (managed : Tracked scope d)
    (freshName : validSalt salt) (W : Type) (es slot h) :
    Preserved lib f W salt es slot w d h :=
  ThorSharedRoute.transfer ok size (bridge ok size agreement) files managed freshName W es slot h
end ThorFamily
