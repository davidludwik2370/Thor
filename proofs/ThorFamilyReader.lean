import ThorFamilyValid
import ThorSemanticProgram

/- The actual syntax readers, including the two project readers, are
   total on the grammar. No successful parse, supplied tree, compiler
   output, replay or bound on the number of bindings is a premise. -/
namespace ThorFamilyReader
open ThorScalar (admissible)
open ThorFamilyParse (raw)
open ThorFamilyWire (packet)
open ThorFamilyRows (rows body header entry)
open ThorFamilyDetails (positions)
open ThorFrontParse (thorMode)
open ThorSemanticScope (cold loadFile readFile)
open ThorSyntaxPacket (assemble)
open ThorSemanticSites (openFile)
open ThorFrontProject (index)
open ThorFrontDiscovery (Header)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def syntaxData (lib : Bool) (f : ThorScalar.File) : ThorSyntaxPacket.Raw := (packet lib f,positions lib f)
def arena (lib : Bool) (f : ThorScalar.File) : ThorSyntaxPacket.Arena :=
  (syntaxData lib f,rows lib f,ThorFrontResolve.links (packet lib f).input)
def file (lib : Bool) (f : ThorScalar.File) : ThorSemanticSites.File :=
  ⟨raw lib f,arena lib f,ThorFrontResolve.observe (packet lib f).input⟩

theorem read {lib f} (ok : admissible lib f) {name} (mode : thorMode name false) :
    readFile name (raw lib f) = some (syntaxData lib f) := by
  simp [readFile,ThorFamilyWire.selected ok mode,ThorFamilyDetails.parsed ok,syntaxData]

theorem assembled (lib f) : assemble (syntaxData lib f) = arena lib f := by
  simp [syntaxData,assemble,arena,ThorFamilyWire.resolved]

theorem direct {lib f} (ok : admissible lib f) {name} (mode : thorMode name false) :
    cold name (raw lib f) = some (arena lib f) := by
  rw [cold,read ok mode,Option.map_some,assembled]

theorem cached {lib f} (ok : admissible lib f) {name} (mode : thorMode name false)
    (key) (fits : ThorIndexCache.Fits key) (bytes : key.source = raw lib f)
    (d : ThorIndexCache.Digest) (bucket : ThorIndexCache.Request → Nat)
    (enable persistent : Bool) {actions} (legal : ∀ a ∈ actions, ThorIndexCache.ValidAction a) :
    ThorSyntaxInput.routeCache (readFile name) key fits d bucket enable persistent actions =
      some (arena lib f) := by
  rw [ThorSemanticScope.cached name key fits d bucket enable persistent legal,bytes,direct ok mode]

theorem opened {lib f} (ok : admissible lib f) {name} (mode : thorMode name false) :
    openFile name (raw lib f) = some (file lib f) := by
  simp [openFile,direct ok mode,arena,ThorFamilyValid.valid ok,guard,file,syntaxData]

-- A candidate cannot change even one raw field or one observation.
-- The observation is the resolver's own result. Its semantic correctness
-- is a separate obligation from exact receipt of the syntax packet.
theorem accepted {lib f} (ok : admissible lib f) (p obs) :
    ThorFrontParse.checks (raw lib f) p obs = true ↔
      p = packet lib f ∧ obs = (file lib f).table := by
  constructor
  · intro check
    obtain ⟨seen,_,derived⟩ := ThorFrontParse.origin check
    have same := Option.some.inj (seen.symm.trans (ThorFamilyWire.parsed ok))
    subst p
    exact ⟨rfl,derived.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp [ThorFrontParse.checks,ThorFrontParse.agrees,ThorFamilyWire.parsed ok,
      ThorFrontResolve.exact,ThorFamilyWire.resolved,ThorFamilyValid.valid ok,file]

theorem project {lib f} (ok : admissible lib f) {h : Header}
    (active : h.active) (mode : thorMode h.source.name false) (src : h.source.raw = raw lib f) (c i) :
    ThorFrontProject.build c i h = some (some (index c i (packet lib f))) ∧
    loadFile cold c i h = some (some (index c i (packet lib f),positions lib f)) := by
  constructor
  · simp [ThorFrontProject.build,active,src,ThorFamilyWire.selected ok mode,guard,
      ThorFamilyWire.resolved,ThorFamilyValid.valid ok]
  · have recovered : ThorSemanticScope.restore c i (arena lib f) = index c i (packet lib f) := by
      rw [← assembled]; rfl
    have valid : ThorFrontResolve.valid (raw lib f) (arena lib f).2.1 := ThorFamilyValid.valid ok
    simp [loadFile,active,src,direct ok mode,valid,guard,recovered]
    <;> rfl

def dependent (r : ThorIndexFrontend.Row) : Bool :=
  ["When","Import","ImportBlock","ForeignBlock"].contains r.kind

theorem localOnly (p x xs i up) : (body p x xs i up).any dependent = false := by
  induction xs generalizing p x i with
  | nil => rfl
  | cons a as ih => exact ih _ _ (i+5)

theorem independent (lib f) : ThorSemanticProgram.independent (file lib f) := by
  change (!(rows lib f).any dependent) = true
  have head : (header lib f).any dependent = false := by cases lib <;> rfl
  rw [rows,List.any_append,List.any_append,head,localOnly]
  cases lib <;> rfl

-- The packet records spans for integer literals. Equal-width changes
-- can leave it unchanged, so verify the bytes fetched through those spans.
def literals (src : List Nat) (w : ThorIndexFrontend.Wire) :=
  w.filterMap fun r => if r.kind == "Literal" then some (ThorIndexRoute.field src r.span) else none

theorem bodyValues {src xs x used lib p} (ok : ThorScalar.well used xs)
    (h : ThorFamilyValid.Spells src (ThorFamilyLex.body lib p x xs)) (i up) :
    literals src (body p x xs i up) = xs.map (ThorFamilyLex.enc ·.literal) := by
  induction xs generalizing used p x i with
  | nil => rfl
  | cons a as ih =>
    simp only [ThorScalar.well,Bool.and_eq_true_iff] at ok
    rw [ThorFamilyLex.body] at h
    have ⟨head,tail⟩ := ThorFamilyValid.split h
    have num : ThorFamilyWords.ordinary a.literal :=
      by simp [ThorFamilyWords.ordinary,ok.1.1.2]
    have bytes := head (ThorFamilyWords.token a.literal (p+4+a.localName.length+4))
      (by simp [ThorFamilyLex.one,ThorFamilyWords.token]) (ThorFamilyTokens.noSemi num)
    rw [body,literals,List.filterMap_append]
    change ThorIndexRoute.field src (ThorFrontParse.extent (ThorFamilyWords.token a.literal
      (p+4+a.localName.length+4))) :: literals src (body (ThorFamilyLex.next p x a) a.localName
        as (i+5) up) = _
    rw [bytes,ih ok.2 tail]; rfl

theorem values {lib f} (ok : admissible lib f) :
    literals (file lib f).bytes (file lib f).w = f.steps.map (ThorFamilyLex.enc ·.literal) := by
  have h := (ThorFamilyValid.split (ThorFamilyValid.spelled ok)).2
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have start : literals (raw lib f) (header lib f) = [] := by cases lib <;> rfl
  have more (b i) : literals (raw lib f) (if lib then [] else entry b i) = [] := by cases lib <;> rfl
  have app (a b) : literals (raw lib f) (a ++ b) = literals (raw lib f) a ++ literals (raw lib f) b :=
    List.filterMap_append
  change literals (raw lib f) (rows lib f) = _
  rw [rows,app,app,start,more,bodyValues ok.2 h,List.nil_append,List.append_nil]

theorem total {lib f} (ok : admissible lib f) {name} (mode : thorMode name false) :
    openFile name (raw lib f) = some (file lib f) ∧
    ThorSemanticProgram.independent (file lib f) ∧
    (file lib f).w.length = (if lib then 17 else 21) + f.steps.length*5 ∧
    (file lib f).d.immutables = ThorFamilyDetails.spans (ThorFamilyLex.pivot lib f) f.param f.steps ∧
    literals (file lib f).bytes (file lib f).w = f.steps.map (ThorFamilyLex.enc ·.literal) :=
  ⟨opened ok mode,independent lib f,ThorFamilyRows.size lib f,rfl,values ok⟩

end ThorFamilyReader
