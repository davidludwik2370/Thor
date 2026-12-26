import ThorFamilyTargets

/- The generated type_of guard needs qualification exactly when that
   spelling is bound. A package name by itself is not a binding. -/
namespace ThorFamilyShadow
open ThorFamilyRegistry
open ThorFamilyReader (file)
open ThorFamilyRows (header entry body binding rows)
open ThorFamilyLex (pivot next)
open ThorScalar (File Step Bytes admissible well ascii)
open ThorIndexFrontend (Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def shadow (r : Row) := r.kind == "Ident" && r.name == "type_of"

theorem labelEq {x} (h : ThorScalar.name x) :
    (label x == "type_of") = (x == ascii "type_of") := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun e => ThorFamilyRegistry.inj h (by decide) e,fun e => by rw [e]; rfl⟩

theorem locals {x xs used} (h : ThorScalar.name x) (ok : well used xs) (p i up) :
    (body p x xs i up).any shadow =
      ((x::xs.map Step.localName).contains (ascii "type_of")) := by
  induction xs generalizing p i x used with
  | nil =>
    change (false || ((true && (label x == "type_of")) || false)) = _
    apply Bool.eq_iff_iff.mpr
    simp [labelEq h] <;> grind
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    rw [body,List.any_append,ih ok.1.1.1.1 ok.2]
    have line : (binding p x a i up).any shadow =
        ((label a.localName == "type_of") || (label x == "type_of")) := by
      simp only [binding,List.any_cons,List.any_nil,shadow,ThorFamilyRows.ident]
      simp
      rfl
    rw [line,labelEq h,labelEq ok.1.1.1.1]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_cons,List.map_cons,Bool.or_eq_true,beq_iff_eq]
    grind

theorem names {lib f} (ok : admissible lib f) :
    (file lib f).w.any shadow = (ThorFamilyPlan.derived lib f).qual := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have before : (header lib f).any shadow =
      ((label f.symbol == "type_of") || (label f.param == "type_of")) := by
    have t (p) : ThorFrontParse.txt (ThorFrontGrammar.tok "int" p) = "int" := rfl
    have a (p) : ThorFrontParse.txt (ThorFrontGrammar.tok "export" p) = "export" := rfl
    cases lib <;> simp [header,ThorFamilyRows.ident,shadow,t,a] <;> rfl
  change (rows lib f).any shadow = (f.param::f.symbol::f.steps.map Step.localName).contains (ascii "type_of")
  rw [rows,List.any_append,List.any_append,before,locals ok.1.1.1.2 ok.2,
    labelEq ok.1.1.1.1.2,labelEq ok.1.1.1.2]
  have rest (b i) : (if lib then [] else entry b i).any shadow = false := by cases lib <;> rfl
  rw [rest]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_cons,Bool.or_eq_true,beq_iff_eq]
  grind

end ThorFamilyShadow
