import ThorGrammarCoverage
import ThorProjectChoice
import ThorSyntaxInput
import ThorShipInput

/- A coverage judgment keeps each original occurrence, including its
   provenance. It does not merge by spelling, span or binding. The source
   classification can run before selection. It is independent of whether
   lowering or even the local packet reader succeeds. -/
namespace ThorGrammarProject
open ThorGrammarTables ThorGrammarCoverage ThorProjectChoice ThorProjectConfig
open ThorFrontGrammar ThorFrontParse ThorInput
open ThorIndexFrontend (Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- All combinations, including a debug build with optimization enabled.
-- These are effective choices, not an enumeration of tested CLI profiles.
def policies : Sheet := [
  ("policy/assert-type",["checked","unchecked"]),
  ("policy/assertions",["active","disabled"]),
  ("policy/bounds",["inherited","checked","unchecked"]),
  ("policy/build",["debug","optimized"]),
  ("policy/cache",["cold","reused"]),
  ("policy/environment",["host","target"]),
  ("policy/fold",["normal","required","aggressive","override"]),
  ("policy/instrumentation",["ordinary","tracked"]),
  ("policy/language",["thor","native-odin","migrated-odin"]),
  ("policy/phase",["required","optional","barrier","override","inactive"]),
  ("policy/purpose",["type-query","runtime","helper"])]

theorem axes : members.filter (fun p => p.1.startsWith "policy/") = policies ∧
    (keys policies).Nodup := by decide +kernel

def usesMarker (afterPackage : Bytes) :=
  let tag := word "/*odin-bounds*/"
  ((afterPackage.dropWhile (fun c => c == 32 || c == 9)).take tag.length) == tag

def language (name : String) (forced : Bool) (suffix : Option Bytes) :=
  if !thorMode name forced then "native-odin"
  else if suffix.any usesMarker then "migrated-odin" else "thor"

theorem dialect (file forced suffix) :
    let lang := language file forced suffix
    lang ∈ ["thor","native-odin","migrated-odin"] ∧
    (lang = "native-odin" ↔ thorMode file forced = false) ∧
    (lang ≠ "thor" ↔ thorMode file forced = false ∨ suffix.any usesMarker = true) := by
  cases h : thorMode file forced <;> cases t : suffix.any usesMarker <;> simp [language,h,t]

def settings (xs : List (String × String)) :=
  xs.all (fun p => (policies.lookup p.1).any (·.contains p.2))

theorem choices (xs) : settings xs = true ↔
    ∀ p ∈ xs, p.1.startsWith "policy/" = true ∧ p.1 ∈ contexts p.2 := by
  have m : (keys members).Nodup := by rw [spellings.2.1]; exact distinct .contract
  simp only [settings,List.all_eq_true,Option.any_eq_true]
  constructor
  · intro h p hit
    obtain ⟨ys,look,mem⟩ := (h p hit)
    have row := (lookup axes.2).mp look
    rw [← axes.1,List.mem_filter] at row
    exact ⟨row.2,exactContexts.mpr ⟨ys,(lookup m).mpr row.1,List.contains_iff_mem.mp mem⟩⟩
  · intro h p hit
    obtain ⟨pref,mem⟩ := h p hit
    obtain ⟨ys,look,ok⟩ := exactContexts.mp mem
    refine ⟨ys,(lookup axes.2).mpr ?_,List.contains_iff_mem.mpr ok⟩
    rw [← axes.1,List.mem_filter]
    exact ⟨(lookup m).mp look,pref⟩

-- Keep the whole request. A missing or conflicting target cannot become
-- evidence for the host by falling back on a successful example profile.
def request (r : ThorShipInput.Request) := (r,ThorShipInput.config r)
theorem target (r : ThorShipInput.Request) :
    (request r).1 = r ∧
    (ThorShipInput.targets r = [] →
      (request r).2.map (fun i => (i.system,i.arch)) = some r.host) ∧
    (∀ a b more, ThorShipInput.targets r = a::b::more → (request r).2 = none) ∧
    (∀ img, (request r).2 = some img →
      img.testing = (r.action == .test || r.flags.contains "-build-mode:test") ∧
      img.collections = r.collections ∧ img.overlay = r.overlays) :=
  ⟨rfl,ThorShipInput.defaultTarget,fun _ _ _ => ThorShipInput.conflict,fun _ => ThorShipInput.policy⟩

-- A total classification including malformed input, explicit native
-- boundaries, opaque packets and unknown future alternatives. These are
-- distinct outcomes. No generic "other is inherited Odin" rule.
inductive Disposition where
  | unknown | malformed | unresolved | external | classified
  deriving DecidableEq, Repr

def status : Option (List String) → Disposition
  | none | some [] => .unknown
  | some cs =>
    if cs.contains "boundary/bad" then .malformed
    else if cs.contains "effect/unclassified" then .unresolved
    else if cs.contains "boundary/native-asm" || cs.contains "syntax/external" ||
      cs.contains "syntax/unsafe" then .external
    else .classified

abbrev Symbol := Alphabet × String
def report (s : Symbol) := (table s.1).lookup s.2

theorem recognized (s) : status (report s) ≠ .unknown ↔ s.2 ∈ domain s.1 := by
  rw [total]
  unfold report
  cases (table s.1).lookup s.2 with
  | none => simp [status]
  | some xs =>
    cases xs with
    | nil => simp [status]
    | cons x xs => simp [status]; grind

-- These equations apply to lists of *arbitrary* payloads. A payload
-- can be the complete syntax tree with all links, paths or byte ranges.
def mark (kind : α → Symbol) (x : α) := (x,report (kind x))

def decorate (kind : α → Symbol) : Tree α → Tree (α × Option (List String))
  | .rows xs => .rows (xs.map (mark kind))
  | .seq a b => .seq (decorate kind a) (decorate kind b)
  | .branch cond a b => .branch cond (decorate kind a) (decorate kind b)

theorem commute (kind : α → Symbol) (c) (t) :
    chosen c (decorate kind t) = (chosen c t).map (List.map (mark kind)) := by
  induction t with
  | rows => rfl
  | seq a b ha hb =>
    cases h : chosen c a <;> cases g : chosen c b <;> simp [decorate,chosen,ha,hb,h,g]
  | branch test a b ha hb =>
    cases h : eval c test with
    | none => simp [decorate,chosen,h]
    | some v => cases v <;> simp [decorate,chosen,h,ha,hb]

theorem allArms (kind : α → Symbol) (t) :
    potential (decorate kind t) = (potential t).map (mark kind) := by
  induction t <;> simp_all [potential,decorate]

-- Classify even disabled arms. The second component describes what is
-- executable. In particular a malformed active guard returns none while
-- a hidden file contributes no active occurrence.
def inspectFile (kind : α → Symbol) (c : Config) (h : Header) (t : Tree α) :=
  let rows := flatten (decorate kind t)
  (rows.flatMap Prod.snd, if select c h then scan c rows else some [])

theorem project (kind : α → Symbol) (c h t) :
    let out := inspectFile kind c h t
    out.1 = (potential t).map (mark kind) ∧
    (Enabled c h → out.2 = (chosen c t).map (List.map (mark kind))) ∧
    (¬Enabled c h → out.2 = some []) := by
  simp only [inspectFile,reservations,allArms,branches,commute]
  rw [← ThorProjectConfig.selection]
  split <;> simp_all

theorem occurrence (kind : α → Symbol) (c h t) (i : Nat) :
    ((inspectFile kind c h t).1[i]?).map Prod.fst = (potential t)[i]? ∧
    (((inspectFile kind c h t).1[i]?).any (fun p => status p.2 == .unknown) = true ↔
      ∃ x, (potential t)[i]? = some x ∧ (kind x).2 ∉ domain (kind x).1) := by
  rw [(project kind c h t).1,List.getElem?_map]
  cases (potential t)[i]? with
  | none => simp
  | some x => simp [mark,←recognized]

-- All interactions, including repeated occurrences of the same syntax
-- at different locations. A sublist does not have to be contiguous.
theorem interaction (kind : α → Symbol) (c h t) (xs : List α) :
    (xs.map (mark kind)).Sublist (inspectFile kind c h t).1 ↔ xs.Sublist (potential t) := by
  rw [(project kind c h t).1]
  constructor
  · intro sub
    simpa [List.map_map,Function.comp_def,mark] using sub.map Prod.fst
  · exact fun sub => sub.map _

end ThorGrammarProject
