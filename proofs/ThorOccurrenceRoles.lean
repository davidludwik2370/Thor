import ThorCompositeSelection
import ThorSemanticScope

/- B1. A packet contains two views of a row. Keep both and give each
   occurrence the ordinal of the file and row that introduced it. A
   spelling alone is insufficient to choose the contract of an operator. -/
namespace ThorOccurrenceRoles
open ThorIndexFrontend ThorGrammarClosure ThorFrontOverlay
open ThorCompositeSelection (checked reviewed)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def infixRole : String → String
  | "+" | "/" | "%" => "operator/arithmetic"
  | "++" => "operator/concat"
  | "-" => "operator/difference"
  | "==" | "!=" => "operator/equality"
  | ".." | "..<" => "operator/exclusive-end"
  | "..=" => "operator/inclusive-end"
  | "||" | "&&" => "operator/lazy"
  | "in" | "not_in" => "operator/membership"
  | "%%" | "&~" | "<<" | ">>" => "operator/native"
  | "or_else" => "operator/optional"
  | "<" | "<=" | ">" | ">=" => "operator/order"
  | "**" => "operator/power"
  | "*" => "operator/product"
  | "|" | "&" | "~" => "operator/set-or-bitwise"
  | _ => ""

-- A question-mark placeholder in a type has no prefix operator.
-- An unrecognised infix or prefix remains an unsatisfied occurrence.
def roles (k op : String) : List Use :=
  match k with
  | "Unary" => if op == "?" then [] else
      [.contextual (if op == "**" then "role/expand" else "role/prefix") op]
  | "Binary" => [.contextual (infixRole op) op]
  | "CaseComparison" => [.contextual (if op == "!=" then "operator/equality" else "operator/order") op]
  | "Selector" => [.contextual "role/member" op]
  | "Deref" => [.contextual "role/suffix" "^"]
  | "Ternary" => [.contextual "operator/condition" op]
  | "WhenExpr" => [.contextual "operator/static" "when"]
  | "Assignment" =>
    -- The implicit binder of a type switch is encoded as Assignment in.
    if op == "in" then [.contextual "syntax/switch" "TypeSwitch"]
    else [.contextual "role/write" op]
  | "OrElse" => [.contextual "operator/optional" "or_else"]
  | _ => []

def uses (r : Row) := syntaxUse r :: roles r.kind r.op

theorem exponent : roles "Binary" "**" = [.contextual "operator/power" "**"] ∧
    roles "Unary" "**" = [.contextual "role/expand" "**"] ∧
    roles "Assignment" "**=" = [.contextual "role/write" "**="] := by decide

theorem infixCoverage : ∀ p ∈ ThorGrammarTables.members, p.1.startsWith "operator/" →
    p.1 ≠ "operator/condition" → p.1 ≠ "operator/static" →
      ∀ s ∈ p.2, infixRole s = p.1 := by decide +kernel

theorem parserTable : ∀ p ∈ ThorFrontParser.labels,
    p.2 ∈ ["?","if","when"] ∨ infixRole p.2 ≠ "" := by decide +kernel

abbrev Site := Nat × Nat
abbrev Event := Site × Row × List Use

def events (file : Nat) (w : Wire) : List Event :=
  w.zipIdx.map fun (r,i) => ((file,i),r,uses r)

theorem atRow (f w) (i : Nat) :
    (events f w)[i]? = w[i]?.map (fun r => ((f,i),r,uses r)) := by
  simp [events,List.getElem?_zipIdx,Function.comp_def]

theorem faithful (f w) : (events f w).map (·.2.1) = w ∧
    (events f w).map Prod.fst = (List.range w.length).map (f,·) := by
  constructor
  · apply List.ext_getElem?
    intro i
    simp [atRow,Function.comp_def]
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map,atRow, Option.map_map, Function.comp_def]
    by_cases h : i < w.length
    · simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (show i < (List.range w.length).length by simpa)]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]; rfl

theorem atSite {f w i r xs} :
    ((f,i),r,xs) ∈ events f w ↔ w[i]? = some r ∧ xs = uses r := by
  simp [List.mem_iff_getElem?,atRow]
  grind

theorem accounted {f w} (ok : (events f w).all (fun e => e.2.2.all checked))
    {i : Nat} {r} (h : w[i]? = some r) :
    ∀ u ∈ syntaxUse r :: roles r.kind r.op, specified u ∧
      ∀ p ∈ plan u, p ∈ ThorGrammarTables.judgments ∧ p.2 ≠ [] := by
  have m := (atSite (f := f) (xs := uses r)).mpr ⟨h,rfl⟩
  exact fun _ hu => reviewed (List.all_eq_true.mp (List.all_eq_true.mp ok _ m) _ hu)

def featureUse (f : Feature) : Use :=
  if ThorGrammarTables.features.contains f.tag then .syntaxForm .overlay f.tag
  else if (ThorFrontSyntax.target f.tag).isSome then .syntaxForm .packet f.tag
  else .syntaxForm .overlay f.tag

theorem featureKind (f) : symbol (featureUse f) = ThorGrammarSource.feature f := by
  unfold featureUse ThorGrammarSource.feature
  split <;> first | rfl | split <;> rfl

def editUse (src : ThorInput.Bytes) (e : ThorFrontParse.Edit) :=
  Use.contextual (ThorGrammarSource.editSymbol src e).2 (if e.2.2 == "" then "erase" else e.2.2)

theorem editKind (src e) : symbol (editUse src e) = ThorGrammarSource.editSymbol src e := rfl

-- Resolve overlays *sequentially*, against the actual current kind.
-- Layout flags only mark a HelperType and never retag its contents.
def matchesRow (f : Feature) (r : Row) :=
  if ThorFrontSyntax.layoutOnly.contains f.tag then r.kind == "HelperType" && r.span == f.span
  else accepts f r

def targetId (w : Wire) (f : Feature) :=
  (w.zipIdx.find? (fun a => matchesRow f a.1)).map Prod.snd

theorem located {w f i} (h : targetId w f = some i) :
    (∃ r, w[i]? = some r ∧ matchesRow f r) ∧
      ∀ j : Nat, j < i → ∀ r, w[j]? = some r → matchesRow f r = false := by
  obtain ⟨⟨r,k⟩,a,eq⟩ := Option.map_eq_some_iff.mp h
  change k = i at eq
  subst k
  have m := List.mem_of_find?_eq_some a
  have b := List.find?_some a
  simp [List.mem_iff_getElem?,List.getElem?_zipIdx] at m
  refine ⟨⟨r,by grind,b⟩,?_⟩
  obtain ⟨xs,ys,split,no⟩ := List.find?_eq_some_iff_append.mp a |>.2
  have pos : w.zipIdx[xs.length]? = some (r,i) := by simp [split]
  simp [List.getElem?_zipIdx] at pos
  have same : xs.length = i := by grind
  intro j lt u hit
  have prev : w.zipIdx[j]? = some (u,j) := by simp [List.getElem?_zipIdx,hit]
  rw [split,List.getElem?_append_left (by omega)] at prev
  simpa using no _ (List.mem_of_getElem? prev)

abbrev Flag := Feature × Option Nat × Use
def flags (w : Wire) : List Feature → List Flag
  | [] => []
  | f::fs => (f,targetId w f,featureUse f)::flags (oneFeature f w) fs

theorem retained (w fs) : (flags w fs).map Prod.fst = fs := by
  induction fs generalizing w <;> simp [flags, *]

theorem sequential (w pre f rest) :
    (flags w (pre ++ f::rest))[pre.length]? =
      some (f,targetId (applyAll w pre) f,featureUse f) := by
  induction pre generalizing w with
  | nil => rfl
  | cons a pre ih => simpa [flags,applyAll] using ih (oneFeature a w)

theorem samePositions (f w fs) :
    (events f (applyAll w fs)).map (fun e => (e.1,skeleton e.2.1)) =
    (events f w).map (fun e => (e.1,skeleton e.2.1)) := by
  apply List.ext_getElem?
  intro i
  have h := congrArg (fun xs => xs[i]?) (stable w fs)
  simp only [List.getElem?_map] at h
  simpa [atRow,Function.comp_def] using congrArg (Option.map (fun s => ((f,i),s))) h

end ThorOccurrenceRoles
