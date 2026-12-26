import ThorFamilyBindings

namespace ThorFamilyUnique
open ThorFrontResolve (Binding)
open ThorFamilyRegistry
open ThorFamilyLocals (locals)
open ThorFamilySignature (param)
open ThorFamilyBindings
open ThorFamilyLookup (table)
open ThorScalar (File admissible well)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem distinct {xs used} (ok : well used xs) (lib f up i) :
    let labels := ((locals up i xs ++ globals lib f).map Binding.text)
    labels.Nodup ∧ "int" ∉ labels ∧ ∀ x ∈ used, ThorScalar.name x → label x ∉ labels := by
  induction xs generalizing used i with
  | nil =>
    simp only [locals,List.nil_append]
    refine ⟨?_,?_,?_⟩
    · cases lib <;> simp [globals]
    · cases lib <;> simp [globals]
    · intro x _ h
      cases lib <;> simp [globals,(real h).2.2.2]
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    have ha := ok.1.1.1.1
    have fresh := ok.1.1.1.2
    simp at fresh
    have ⟨tail,no,avoid⟩ := ih ok.2 (i+5)
    simp only [locals,List.cons_append,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    refine ⟨⟨avoid _ (by simp) ha,tail⟩,⟨Ne.symm (real ha).2.2.1,no⟩,?_⟩
    intro x mem hx
    exact ⟨fun e => fresh ((ThorFamilyRegistry.inj hx ha e) ▸ mem),
      avoid _ (List.mem_cons_of_mem _ mem) hx⟩

theorem names {lib f} (ok : admissible lib f) :
    ((table (input lib f)).map Binding.text).Nodup ∧
    "int" ∉ (table (input lib f)).map Binding.text := by
  rw [registered ok]
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have funName := ok.1.1.1.1.2
  have argName := ok.1.1.1.2
  have apart : label f.symbol ≠ label f.param :=
    fun eq => bne_iff_ne.mp ok.1.1.2 (ThorFamilyRegistry.inj funName argName eq)
  have ⟨tail,no,avoid⟩ := distinct ok.2 lib f (o lib+9) (o lib+10)
  simp only [entries,List.map_cons,symbol,param,List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨⟨apart,avoid _ (by simp) funName⟩,avoid _ (by simp) argName,tail⟩,
    Ne.symm (real funName).2.2.1,Ne.symm (real argName).2.2.1,no⟩

theorem intTypes {lib f} (ok : admissible lib f) :
    let file := ThorFamilyReader.file lib f
    ThorSemanticSites.builtin file (o lib+5) "int" ∧
    ThorSemanticSites.builtin file (o lib+8) "int" := by
  have h := ThorFamilySignature.segment lib f
  have a := h.get 5 rfl
  have b := h.get 8 rfl
  have h1 := ThorFamilyLookup.absent (p:=input lib f) a rfl (by simp [ThorFamilyRows.ident,ThorFrontGrammar.tok,ThorFrontParse.extent,ThorFrontParse.finish,ThorInput.word]) (names ok).2
  have h2 := ThorFamilyLookup.absent (p:=input lib f) b rfl (by simp [ThorFamilyRows.ident,ThorFrontGrammar.tok,ThorFrontParse.extent,ThorFrontParse.finish,ThorInput.word]) (names ok).2
  change (ThorFrontFrames.tag (ThorFamilyRows.rows lib f) (o lib+5) == "Ident" &&
    ((ThorFamilyRows.rows lib f)[o lib+5]?.map ThorIndexFrontend.Row.name).getD "" == "int" &&
    (ThorFamilyLookup.answer (input lib f) (o lib+5)).isNone) = true ∧
    (ThorFrontFrames.tag (ThorFamilyRows.rows lib f) (o lib+8) == "Ident" &&
    ((ThorFamilyRows.rows lib f)[o lib+8]?.map ThorIndexFrontend.Row.name).getD "" == "int" &&
    (ThorFamilyLookup.answer (input lib f) (o lib+8)).isNone) = true
  have wireEq : ThorFamilyRows.rows lib f = wire lib f := (ThorFamilyWire.resolved lib f).symm
  rw [h1,h2,wireEq]
  simp only [ThorFrontFrames.tag,a,b]
  exact ⟨rfl,rfl⟩

end ThorFamilyUnique
