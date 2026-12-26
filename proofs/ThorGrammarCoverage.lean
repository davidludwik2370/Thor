import ThorGrammarTables
import ThorFrontParser
import ThorFrontSyntax

/- Grammar coverage is a total classification, not permission to translate.
   Keep both the input identity and every plausible role. An invalid tree,
   a marker or an unrecognized symbol can never count as a syntax proof. -/
namespace ThorGrammarCoverage
open ThorGrammarTables

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def keys (s : Sheet) := s.map Prod.fst
def values (s : Sheet) := s.flatMap Prod.snd

-- These are independent alphabets. Neither a visitor default nor the
-- intersection of the two Odin APIs defines the language.
inductive Alphabet where
  | sdk | native | packet | overlay | token | nativeToken | contract | rule
  deriving DecidableEq, Repr

def marker (s : String) := s.startsWith "_" || s == "COUNT"
def domain : Alphabet → List String
  | .sdk => nodeNames
  | .native => compilerNames.filter (fun s => !marker s && s != "Invalid")
  | .packet => ThorFrontSyntax.grammar
  | .overlay => features
  | .token => (toolTokens.map Prod.fst).filter (!·.startsWith "B_")
  | .nativeToken => compilerTokenNames.filter (fun s => !marker s && s != "Count")
  | .contract => keys members
  | .rule => keys judgments

def table : Alphabet → Sheet
  | .sdk => tooling
  | .native => compiler
  | .packet => wire
  | .overlay => flagCases
  | .token => tokens
  | .nativeToken => compilerTokens
  | .contract => links
  | .rule => judgments

-- Use a boolean check with a general reflection lemma. No trusted VM
-- evaluator and no external certificate of success are needed.
def onto (xs ys : List String) := xs.all (ys.contains ·)
def same (xs ys : List String) := xs == ys || (onto xs ys && onto ys xs)
def populated (s : Sheet) := s.all fun p => !p.2.isEmpty
def respects (a : Alphabet) (s : Sheet) :=
  same (domain a) (keys s) && populated s &&
  match a with
  | .contract => same (values s) (domain .rule)
  | .rule => true
  | _ => onto (values s) (domain .contract)

theorem finite (a : Alphabet) : respects a (table a) = true := by
  cases a <;> decide +kernel

-- Check the ascending certificate in linear comparisons. A pairwise
-- decision over hundreds of long, common-prefix identifiers is expensive.
def ascending : List String → Bool
  | [] | [_] => true
  | x::y::ys => decide (x < y) && ascending (y::ys)

theorem linear {xs} (h : ascending xs = true) : List.Pairwise (· < ·) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [ascending,Bool.and_eq_true,decide_eq_true_eq] at h
      have ord := ih h.2
      apply List.pairwise_cons.mpr
      refine ⟨?_,ord⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact h.1
      · exact Std.lt_trans h.1 ((List.pairwise_cons.mp ord).1 a hm)

theorem distinct (a : Alphabet) : (keys (table a)).Nodup := by
  have h : ascending (keys (table a)) = true := by cases a <;> decide +kernel
  exact (linear h).imp (fun lt => Std.ne_of_lt lt)

theorem spellings : populated members = true ∧ keys members = keys links ∧
    (keys judgments).length = 94 ∧ members.length = 332 ∧ (values members).length = 741 ∧
    (values links).length = 614 := by decide +kernel

theorem surface :
    sdkUnions.lookup "Any_Node" = some nodeNames ∧
    (sdkUnions.all fun p => onto p.2 nodeNames) = true ∧
    same ((ThorFrontSyntax.overlays.map Prod.fst) ++ ThorFrontSyntax.layoutOnly)
      (features ++ ["ComprehensionBody","CompileSwitch","Run","Runtime","Interpolation",
       "SetType","Comprehension","SwitchExpr","CompileSwitchExpr","SwitchResults",
       "SwitchBreak","FallbackList"]) = true ∧
    same (ThorFrontParser.labels.map Prod.snd) operators = true ∧
    (ThorFrontParser.labels ++ ThorFrontParser.keywords).all
      (fun p => toolTokens.lookup p.1 == some p.2) = true := by decide +kernel

theorem includes {xs ys : List String} (h : onto xs ys = true) {x} (hit : x ∈ xs) : x ∈ ys :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h x hit)

theorem sameKeys {xs ys : List String} (h : same xs ys = true) (x) : x ∈ xs ↔ x ∈ ys := by
  simp only [same,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
  rcases h with rfl | ⟨l,r⟩
  · rfl
  · exact ⟨includes l,includes r⟩

theorem lookup {s : Sheet} {k ys} (unique : (keys s).Nodup) :
    s.lookup k = some ys ↔ (k,ys) ∈ s := by
  induction s with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨x,xs⟩ := head
    simp only [keys,List.map_cons,List.nodup_cons] at unique
    by_cases h : k = x
    · subst k
      have no : (x,ys) ∉ tail := fun mem => unique.1 (List.mem_map_of_mem mem)
      simp [no,eq_comm]
    · have ne : (k == x) = false := by simpa using h
      simp [List.lookup,h,ne,ih unique.2]

theorem classify {a k results} :
    (table a).lookup k = some results ↔ (k,results) ∈ table a :=
  lookup (distinct a)

theorem total (a : Alphabet) (k : String) :
    k ∈ domain a ↔ ∃ results, (table a).lookup k = some results ∧ results ≠ [] := by
  have base := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (finite a)).1)
  rw [sameKeys base.1]
  constructor
  · intro h
    obtain ⟨⟨_,res⟩,m,rfl⟩ := List.mem_map.mp h
    exact ⟨_,classify.mpr m,by simpa using List.all_eq_true.mp base.2 _ m⟩
  · rintro ⟨res,h,_⟩
    exact List.mem_map_of_mem (f := Prod.fst) (classify.mp h)

theorem unknown {a k} (h : k ∉ domain a) : (table a).lookup k = none := by
  cases r : (table a).lookup k with
  | none => rfl
  | some ys =>
    have sameRows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (finite a)).1).1
    exact False.elim (h ((sameKeys sameRows _).mpr (List.mem_map_of_mem (f := Prod.fst) (classify.mp r))))

theorem caseRules (x : String) : x ∈ domain .rule ↔
    ∃ k rs, k ∈ domain .contract ∧ links.lookup k = some rs ∧ x ∈ rs := by
  have eq := (Bool.and_eq_true_iff.mp (finite .contract)).2
  rw [← sameKeys (xs := values links) eq]
  constructor
  · intro h
    obtain ⟨⟨k,rs⟩,m,hit⟩ := List.mem_flatMap.mp h
    have r := (classify (a := .contract)).mpr m
    exact ⟨k,rs,(total _ _).mpr ⟨_,r,by intro e; rw [e] at hit; contradiction⟩,r,hit⟩
  · rintro ⟨k,rs,_,r,h⟩
    exact List.mem_flatMap.mpr ⟨_,(classify (a := .contract)).mp r,h⟩

-- A context-free lookup must keep *all* cases, including homonyms such
-- as 'using-stmt' in a language feature and in a vet option.
def contexts (text : String) := (members.filter (fun p => p.2.contains text)).map Prod.fst

theorem exactContexts {text k} :
    k ∈ contexts text ↔ ∃ forms, members.lookup k = some forms ∧ text ∈ forms := by
  have unique : (keys members).Nodup := by rw [spellings.2.1]; exact distinct .contract
  simp only [contexts,List.mem_map,List.mem_filter,List.contains_iff_mem,lookup unique]
  constructor
  · rintro ⟨⟨x,xs⟩,⟨m,h⟩,rfl⟩; exact ⟨_,m,h⟩
  · rintro ⟨xs,m,h⟩; exact ⟨_,⟨m,h⟩,rfl⟩

theorem everyMember {k forms text} (member : (k,forms) ∈ members) (hit : text ∈ forms) :
    k ∈ contexts text ∧ ∃ rs, links.lookup k = some rs ∧ rs ≠ [] ∧ ∀ r ∈ rs, r ∈ domain .rule := by
  have h := (total .contract k).mp (List.mem_map_of_mem (f := Prod.fst) member)
  obtain ⟨rs,r,n⟩ := h
  exact ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨member,List.contains_iff_mem.mpr hit⟩,rfl⟩,
    rs,r,n,fun x hx => (caseRules x).mpr ⟨k,rs,(total _ _).mpr ⟨_,r,n⟩,r,hx⟩⟩

theorem routes {a : Alphabet} (source : a ≠ .contract) (notRule : a ≠ .rule)
    {k cs} (hit : (table a).lookup k = some cs) (c : String) (hc : c ∈ cs) :
    ∃ rs, links.lookup c = some rs ∧ rs ≠ [] ∧
      ∀ r ∈ rs, ∃ goals, judgments.lookup r = some goals ∧ goals ≠ [] := by
  have closed : onto (values (table a)) (domain .contract) = true := by
    have h := (Bool.and_eq_true_iff.mp (finite a)).2
    cases a <;> first | exact h | contradiction
  have covered := includes closed (List.mem_flatMap.mpr ⟨_,classify.mp hit,hc⟩)
  obtain ⟨rs,r,n⟩ := (total _ _).mp covered
  exact ⟨rs,r,n,fun x hx => (total .rule x).mp ((caseRules x).mpr ⟨c,rs,covered,r,hx⟩)⟩

theorem operator (ctx : ThorFrontParser.Context) {p} (h : p ∈ ThorFrontParser.labels) :
    p.2 ∈ operators ∧ toolTokens.lookup p.1 = some p.2 ∧
    ∀ level, ThorFrontParser.continues ctx p.1 level = true ↔
      ThorFrontParser.rank ctx p.2 = level ∧ ThorFrontParser.guardKind ctx p.1 = true := by
  have ops := surface.2.2.2
  exact ⟨(sameKeys ops.1 _).mp (List.mem_map_of_mem h),
    eq_of_beq (List.all_eq_true.mp ops.2 p (List.mem_append_left _ h)),
    fun _ => by simp [ThorFrontParser.continues,ThorFrontParser.agreement ctx h]⟩

end ThorGrammarCoverage
