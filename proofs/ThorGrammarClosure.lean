import ThorGrammarSource

/- The domain is the specification alphabet, before any decision to
   compile. A missing role, a misspelled member or an unknown new symbol
   cannot satisfy this condition. Classification keeps open obligations. -/
namespace ThorGrammarClosure
open ThorGrammarTables ThorGrammarCoverage ThorGrammarProject
open ThorProjectChoice ThorProjectConfig
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Source where
  | sdk | native | packet | overlay | token | nativeToken
  deriving DecidableEq, Repr

def alphabet : Source → Alphabet
  | .sdk => .sdk
  | .native => .native
  | .packet => .packet
  | .overlay => .overlay
  | .token => .token
  | .nativeToken => .nativeToken

inductive Use where
  | syntaxForm (a : Source) (tag : String)
  | contextual (context text : String)
  | judgment (rule goal : String)
  deriving DecidableEq, Repr

-- Explicit roles distinguish homonyms. Retain the source even when a
-- term has multiple applicable contexts or the same case occurs twice.
def specified : Use → Prop
  | .syntaxForm a tag => tag ∈ domain (alphabet a)
  | .contextual k text => ∃ xs, (k,xs) ∈ members ∧ text ∈ xs
  | .judgment r goal => ∃ xs, (r,xs) ∈ judgments ∧ goal ∈ xs

def symbol : Use → Symbol
  | .syntaxForm a tag => (alphabet a,tag)
  | .contextual k _ => (.contract,k)
  | .judgment r _ => (.rule,r)

def obligations (r : String) := (judgments.lookup r).getD []
def ruleList (k : String) := (links.lookup k).getD []
def required : Use → List String
  | .syntaxForm a tag => ((table (alphabet a)).lookup tag).getD [] |>.flatMap ruleList
  | .contextual k text => if (contexts text).contains k then ruleList k else []
  | .judgment r goal => if (obligations r).contains goal then [r] else []

def plan (u : Use) := (required u).map (fun r => (r,obligations r))

theorem linked {k rs} (h : links.lookup k = some rs) (n : rs ≠ []) :
    ∀ r ∈ rs, r ∈ domain .rule :=
  fun r m => (caseRules r).mpr ⟨k,rs,(total .contract _).mpr ⟨_,h,n⟩,h,m⟩

theorem loaded {r} (m : r ∈ domain .rule) :
    (r,obligations r) ∈ judgments ∧ obligations r ≠ [] := by
  obtain ⟨gs,h,n⟩ := (total _ _).mp m
  change judgments.lookup r = some gs at h
  simp only [obligations,h,Option.getD_some]
  exact ⟨(classify (a := .rule)).mp h,n⟩

theorem requiredRules (u : Use) :
    (specified u → required u ≠ [] ∧ ∀ r ∈ required u, r ∈ domain .rule) ∧
    (¬ specified u → required u = []) := by
  cases u with
  | syntaxForm a tag =>
    refine ⟨fun h => ?_, fun no => by simp [required,unknown (a := alphabet a) (k := tag) no]⟩
    obtain ⟨cs,hc,nc⟩ := (total (alphabet a) tag).mp h
    have all := routes (by cases a <;> decide) (by cases a <;> decide) hc
    simp only [required,hc,Option.getD_some]
    constructor
    · obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil cs nc
      obtain ⟨rs,hr,nr,_⟩ := all c m
      obtain ⟨r,hit⟩ := List.exists_mem_of_ne_nil rs nr
      have mem : r ∈ cs.flatMap ruleList :=
        List.mem_flatMap.mpr ⟨c,m,by simpa [ruleList,hr] using hit⟩
      exact List.ne_nil_of_mem mem
    · intro r hit
      obtain ⟨c,m,hr⟩ := List.mem_flatMap.mp hit
      obtain ⟨rs,eq,n,_⟩ := all c m
      exact linked eq n r (by simpa [ruleList,eq] using hr)
  | contextual k text =>
    constructor
    · rintro ⟨xs,mem,h⟩
      obtain ⟨role,rs,r,n,ok⟩ := everyMember mem h
      simpa [required,role,ruleList,r] using And.intro n ok
    · intro no
      have bad : k ∉ contexts text := by
        simp only [contexts,List.mem_map,List.mem_filter,List.contains_iff_mem]
        rintro ⟨⟨_,xs⟩,⟨m,h⟩,rfl⟩; exact no ⟨xs,m,h⟩
      simp [required,bad]
  | judgment r goal =>
    constructor
    · rintro ⟨gs,h,hg⟩
      have yes : goal ∈ obligations r := by
        have eq : judgments.lookup r = some gs := (classify (a := .rule)).mpr h
        simp [obligations,eq,hg]
      have mem : r ∈ domain .rule := List.mem_map_of_mem (f := Prod.fst) h
      simp [required,yes,mem]
    · intro no
      have bad : goal ∉ obligations r := by
        unfold obligations
        cases h : judgments.lookup r with
        | none => simp
        | some xs => exact fun g => no ⟨_,(classify (a := .rule)).mp h,g⟩
      simp [required,bad]

theorem complete (u : Use) : specified u ↔ plan u ≠ [] ∧
    ∀ p ∈ plan u, p ∈ judgments ∧ p.2 ≠ [] := by
  constructor
  · intro h
    obtain ⟨n,all⟩ := (requiredRules u).1 h
    refine ⟨by simpa [plan] using n,fun p m => ?_⟩
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp m
    exact loaded (all r hit)
  · intro h
    apply Classical.byContradiction
    intro no
    exact h.1 (by simp [plan,(requiredRules u).2 no])

-- Inventory the whole file, including disabled alternatives. A failure
-- to evaluate an active guard remains a failure, never an empty success.
def cover (c : Config) (h : Header) (t : Tree Use) :=
  let out := inspectFile symbol c h t
  let attach := fun p : Use × Option (List String) => (p.1,p.2,plan p.1)
  (out.1.map attach,out.2.map (List.map attach))

def entry (u : Use) := (u,report (symbol u),plan u)

theorem wholeFile (c h t) :
    let out := cover c h t
    out.1 = (potential t).map entry ∧
    ((∀ u ∈ potential t, specified u) ↔ ∀ p ∈ out.1, p.2.2 ≠ [] ∧
        ∀ j ∈ p.2.2, j ∈ judgments ∧ j.2 ≠ []) ∧
    (Enabled c h → out.2 = (chosen c t).map (List.map entry)) ∧
    (¬Enabled c h → out.2 = some []) := by
  obtain ⟨all,yes,no⟩ := project symbol c h t
  simp only [cover,all,List.map_map,Function.comp_def,mark]
  refine ⟨rfl,?_,fun active => ?_,fun hidden => ?_⟩
  · simp only [List.forall_mem_map,←complete]
  · rw [yes active]; simp [Function.comp_def,mark]; rfl
  · rw [no hidden]; rfl

theorem extent : (values judgments).length = 626 ∧
    (judgments.all fun p => p.2.contains "extent" && p.2.contains "interaction") = true := by
  decide +kernel

-- Bind the abstract calculation to a concrete occurrence in the
-- normalized reader. Keep the original packet and normalized row even
-- for "Other", for malformed trees and when a role cannot be recovered.
open ThorIndexFrontend (Row Wire)
open ThorSyntaxPacket (Arena assemble)
open ThorIndexCache (Request Fits Digest ValidAction)

def syntaxUse (r : Row) := Use.syntaxForm .packet (ThorGrammarSource.kind r).2
def classifyRows (w : Wire) := w.map fun r => (r,entry (syntaxUse r))

theorem packet (src w) (valid : ThorFrontResolve.valid src w = true) :
    (classifyRows w).map Prod.fst = w ∧
    ∀ p ∈ classifyRows w, p.2.2.2 ≠ [] ∧
      (∀ j ∈ p.2.2.2, j ∈ judgments ∧ j.2 ≠ []) ∧
      status p.2.2.1 ≠ .unknown := by
  refine ⟨by simp [classifyRows,Function.comp_def],?_⟩
  intro p hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  have original : r.kind ∈ ThorFrontSyntax.grammar := by
    simpa [ThorFrontSyntax.grammar,or_assoc] using ThorFrontResolve.classified valid hi
  have member : (ThorGrammarSource.kind r).2 ∈ domain .packet := by
    unfold ThorGrammarSource.kind
    simp only
    split
    · decide +kernel
    · exact original
  obtain ⟨n,ok⟩ := (complete (syntaxUse r)).mp member
  exact ⟨n,ok,(recognized (.packet,(ThorGrammarSource.kind r).2)).mpr member⟩

-- A bidirectional cache theorem. Neither direction assumes a successful
-- read. The catalog can only obtain an arena from the local byte grammar.
def catalog (a : Arena) := (a,classifyRows a.2.1)

theorem bytes (cfg testing forced name key) (fits : Fits key)
    (d : Digest) (bucket : Request → Nat) (enable arena : Bool)
    {actions} (ok : ∀ a ∈ actions, ValidAction a) (out) :
    (ThorSyntaxInput.routeCache (ThorSyntaxInput.read cfg testing forced name)
      key fits d bucket enable arena actions).map catalog = some out ↔
    ∃ tags p observations, ThorFrontGrammar.FileEvidence ThorFrontGrammar.LocalRead
        cfg testing forced name key.source tags (some p) ∧
      ThorFrontGrammar.PositionEvidence key.source p observations ∧
      out = (assemble (p,observations),classifyRows (ThorFrontResolve.rows p.input)) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨a,read,rfl⟩
    obtain ⟨tags,p,pos,tree,positions,rfl⟩ :=
      (ThorSyntaxInput.characterization cfg testing forced name key fits d bucket enable arena ok a).mp read
    exact ⟨tags,p,pos,tree,positions,rfl⟩
  · rintro ⟨tags,p,pos,tree,positions,rfl⟩
    exact ⟨_,(ThorSyntaxInput.characterization cfg testing forced name key fits d bucket enable arena
      ok (assemble (p,pos))).mpr ⟨tags,p,pos,tree,positions,rfl⟩,rfl⟩

-- The set of candidate files may contain duplicate spellings or identical
-- trees. Preserve physical occurrence and per-file policy at every index.
abbrev UnitInput := String × Bool × Option ThorInput.Bytes × Header × Tree Use

def withLanguage (f : UnitInput) : Tree Use :=
  .seq (.rows [.contextual "policy/language" (language f.1 f.2.1 f.2.2.1)]) f.2.2.2.2

def directory (c : Config) (fs : List UnitInput) :=
  fs.map fun f => (f,cover c f.2.2.2.1 (withLanguage f))

theorem files (c fs) :
    (directory c fs).map Prod.fst = fs ∧
    ∀ p ∈ directory c fs,
      ((∀ u ∈ potential p.1.2.2.2.2, specified u) ↔
        ∀ row ∈ p.2.1, row.2.2 ≠ [] ∧ ∀ j ∈ row.2.2, j ∈ judgments ∧ j.2 ≠ []) ∧
      (Enabled c p.1.2.2.2.1 →
        p.2.2 = (chosen c (withLanguage p.1)).map (List.map entry)) ∧
      (¬ Enabled c p.1.2.2.2.1 → p.2.2 = some []) := by
  refine ⟨by simp [directory,Function.comp_def],?_⟩
  intro p hit
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,equiv,active,inactive⟩ := wholeFile c f.2.2.2.1 (withLanguage f)
  refine ⟨?_,active,inactive⟩
  have lang : specified (.contextual "policy/language" (language f.1 f.2.1 f.2.2.1)) :=
    ⟨["thor","native-odin","migrated-odin"],by decide +kernel,(dialect _ _ _).1⟩
  rw [← equiv]
  simp [withLanguage,potential,lang]

end ThorGrammarClosure
