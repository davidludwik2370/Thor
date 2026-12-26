import ThorGrammarClosure
import ThorCompositeStage
import ThorCompositeMachine

/- Keep an occurrence attached to its payload while selecting, preparing
   and installing it. A grammar plan says which obligations apply. It
   cannot stand in for execution of the corresponding typed body. -/
namespace ThorCompositeSelection
open ThorGrammarClosure (Use symbol specified plan)
open ThorGrammarProject (language inspectFile report status Disposition mark)
open ThorProjectChoice (Tree chosen potential)
open ThorProjectConfig (Config Header select Enabled)
open ThorStageSnapshot (Frozen)
open ThorStageSchedule (Stream)
open ThorCompositeMachine (Inputs)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- The report for a contextual occurrence is a list of rule names,
-- whereas the report for a syntactic form contains contract names.
-- Treating both as contracts loses the boundary on an explicit role.
def disposition (u : Use) :=
  if (plan u).isEmpty then Disposition.unknown else
  match u with
  | .contextual k _ => status (some [k])
  | _ => status (report (symbol u))

def checked (u : Use) := disposition u == .classified

theorem reviewed {u} (ok : checked u) :
    specified u ∧ ∀ p ∈ plan u, p ∈ ThorGrammarTables.judgments ∧ p.2 ≠ [] := by
  have h : specified u := by
    apply Classical.byContradiction
    intro bad
    simp [checked,disposition,plan,(ThorGrammarClosure.requiredRules u).2 bad] at ok
  exact ⟨h,((ThorGrammarClosure.complete u).mp h).2⟩

abbrev Values := List (ThorTyped.Site × Option Frozen)
abbrev Table := List (String × Nat × Use × ThorGrammarTables.Sheet)
abbrev Demand := ThorStagePlan.Plan ThorStageCache.Key

structure Decl (n : Nat) where
  key : ThorTyped.Key
  atSite : Nat
  uses : List Use
  stages : Demand
  make : Values → ThorInvokeProgram.Procedure (Inputs n)

structure File (n : Nat) where
  name : String
  forced : Bool
  suffix : Option ThorInput.Bytes
  header : Header
  tree : Tree (Decl n)

variable {n : Nat}
abbrev Row (n : Nat) := String × String × Decl n

def row (f : File n) (d : Decl n) : Row n :=
  (f.name,language f.name f.forced f.suffix,d)

def annotations (r : Row n) : List Use :=
  [.contextual "policy/language" r.2.1, .syntaxForm .packet "Procedure"] ++ r.2.2.uses

def obligations (r : Row n) : Table := (annotations r).map fun u =>
  (r.1,r.2.2.atSite,u,plan u)

def receipt (rs : List (Row n)) := rs.flatMap obligations

def source (c : Config) (f : File n) :=
  if select c f.header then (chosen c f.tree).map (List.map (row f)) else some []

def identifier (_ : Decl n) := symbol (.syntaxForm .packet "Procedure")

def target (c : Config) (f : File n) :=
  (inspectFile identifier c f.header f.tree).2.map (List.map (fun p => row f p.1))

theorem file (c) (f : File n) : target c f = source c f := by
  obtain ⟨_,yes,no⟩ := ThorGrammarProject.project identifier c f.header f.tree
  unfold target source
  split
  · rename_i h
    rw [yes ((ThorProjectConfig.selection ..).mp h)]
    simp [Function.comp_def,mark]
  · rename_i h
    rw [no (mt (ThorProjectConfig.selection ..).mpr h)]
    rfl

def scan (read : File n → Option (List (Row n))) (files : List (File n)) :=
  (files.mapM read).map List.flatten

theorem selected (c) (fs : List (File n)) : scan (target c) fs = scan (source c) fs := by
  rw [show target c = source (n := n) c from funext (file c)]

def permit (rs : List (Row n)) :=
  decide (rs.map fun r => r.2.2.key).Nodup && (receipt rs).all (fun x => checked x.2.2.1)

theorem covered {rs : List (Row n)} (ok : permit rs) :
    (rs.map fun r => r.2.2.key).Nodup ∧
    ∀ x ∈ receipt rs, specified x.2.2.1 ∧ x.2.2.2 = plan x.2.2.1 ∧
      x.2.2.2 ≠ [] ∧ ∀ p ∈ x.2.2.2, p ∈ ThorGrammarTables.judgments ∧ p.2 ≠ [] := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,fun x m => ?_⟩
  have h := (reviewed (ok.2 x m)).1
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨h,rfl,(ThorGrammarClosure.complete _).mp h⟩

-- Ordered plans remain recoverable after concatenating files. Equal
-- spellings are distinct list positions, even at the same offset.
theorem order (xs ys : List (Row n)) :
    receipt (xs ++ ys) = receipt xs ++ receipt ys := by simp [receipt]

def demand (rs : List (Row n)) : Demand :=
  rs.foldr (fun r a => .seq r.2.2.stages a) .skip

theorem demanded (rs : List (Row n)) :
    ThorStagePlan.discover (demand rs) false [] =
      rs.flatMap (fun r => ThorStagePlan.demand r.2.2.stages) := by
  rw [ThorStagePlan.once]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [demand,ThorStagePlan.demand] at ih ⊢; exact ih

end ThorCompositeSelection
