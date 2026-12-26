import ThorFamilyTokens

/- Check the second scan that collects spans outside tokens. A virtual
   semicolon consumes no bytes. Newlines belong to the next gap. -/
namespace ThorFamilyGaps
open ThorFrontGrammar (gaps trivia)
open ThorFamilyLex (enc next pivot symbolAt)
open ThorScalar (Bytes Step File well admissible)
open ThorInput (word Tokens Token)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem consume {p q : Nat} {gap ts} {t : List Nat} {src} (no : t ≠ [59])
    (size : q = p+gap.length) (clean : trivia q gap.length gap = some [])
    (more : gaps (q+t.length) src ts = some []) :
    gaps p (gap ++ (t ++ src)) (⟨t,q⟩::ts) = some [] := by
  have h : p ≤ q := by omega
  have n : q-p = gap.length := by omega
  simp only [gaps,beq_eq_false_iff_ne.mpr no, Bool.false_eq_true,ite_false,guard,h,ite_true,n,
    List.take_left,← List.drop_drop,List.drop_left,clean,ThorFrontParse.finish,more]
  rfl

theorem wordGap {p q : Nat} {ts} {t : Bytes} {src} (h : ThorFamilyWords.ordinary t)
    (gap : List Nat) (size : q = p+gap.length) (clean : trivia q gap.length gap = some [])
    (more : gaps (q+t.length) src ts = some []) :
    gaps p (gap ++ (enc t ++ src)) (⟨enc t,q⟩::ts) = some [] := by
  apply consume (ThorFamilyTokens.noSemi h) size clean
  rwa [ThorFamilyLex.length]

theorem semi {p ts src} (i) (more : gaps p src ts = some []) :
    gaps p src (⟨[59],i⟩::ts) = some [] := by simpa [gaps] using more

theorem lines {xs used x} (ok : well used xs) (prev : ThorScalar.name x) (lib j) :
    gaps j (10::enc (ThorScalar.rows .thor lib x xs)) (ThorFamilyLex.body lib (j+1) x xs) = some [] := by
  induction xs generalizing x used j with
  | nil =>
    simp only [ThorFamilyLex.body,ThorFamilyLex.finish,ThorScalar.rows,ThorFamilyLex.joined]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    refine wordGap (t:=x) (by simp [ThorFamilyWords.ordinary,prev]) [10,32,32,32,32] rfl rfl ?_
    apply semi
    cases lib <;> simp [gaps,guard,ThorFrontParse.finish,word,ThorScalar.suffixText,ThorScalar.ascii,
      enc,trivia,ThorFrontGrammar.gapSpace,ThorFrontGrammar.space,ThorFrontParse.horizontal]
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨id,_⟩,lit⟩,op⟩,more⟩ := ok
    simp only [ThorFamilyLex.body,ThorFamilyLex.one,ThorScalar.rows,ThorFamilyLex.joined]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    refine wordGap (by simp [ThorFamilyWords.ordinary,id]) [10,32,32,32,32] rfl rfl ?_
    refine consume (t:=[58]) (gap:=[32]) (by decide) rfl rfl ?_
    refine consume (t:=[62]) (gap:=[]) (by decide) rfl rfl ?_
    refine wordGap (by simp [ThorFamilyWords.ordinary,lit]) [32] rfl rfl ?_
    have real : [a.op.toNat] ≠ [59] := by
      simp [ThorScalar.supported] at op
      rcases op with (h|h)|h <;> rw [h] <;> decide
    refine consume real (gap:=[32]) rfl rfl ?_
    refine wordGap (t:=x) (by simp [ThorFamilyWords.ordinary,prev]) [32] rfl rfl ?_
    apply semi
    exact ih more id _


theorem declaration {xs used x sym} (ok : well used xs) (prev : ThorScalar.name x)
    (id : ThorScalar.name sym) (lib j) :
    gaps j (10::(enc sym ++ (enc (ThorScalar.introText .thor) ++ (enc x ++
      (enc (ThorScalar.ascii ": int) -> int {\n") ++ enc (ThorScalar.rows .thor lib x xs))))))
      (ThorFamilyLex.signature (j+1) sym x ++
        ThorFamilyLex.body lib (j+1+sym.length+7+x.length+16) x xs) = some [] := by
  simp only [ThorFamilyLex.signature,List.cons_append,List.nil_append]
  refine wordGap (t:=sym) (by simp [ThorFamilyWords.ordinary,id]) [10] rfl rfl ?_
  refine consume (t:=[58]) (gap:=[32]) (by decide) rfl rfl ?_
  refine consume (t:=[58]) (gap:=[]) (by decide) rfl rfl ?_
  refine consume (t:=word "fn") (gap:=[32]) (by decide) rfl rfl ?_
  refine consume (t:=[40]) (gap:=[]) (by decide) rfl rfl ?_
  refine wordGap (t:=x) (by simp [ThorFamilyWords.ordinary,prev]) [] rfl rfl ?_
  refine consume (t:=[58]) (gap:=[]) (by decide) rfl rfl ?_
  refine consume (t:=word "int") (gap:=[32]) (by decide) rfl rfl ?_
  refine consume (t:=[41]) (gap:=[]) (by decide) rfl rfl ?_
  refine consume (t:=[45]) (gap:=[32]) (by decide) rfl rfl ?_
  refine consume (t:=[62]) (gap:=[]) (by decide) rfl rfl ?_
  refine consume (t:=word "int") (gap:=[32]) (by decide) rfl rfl ?_
  refine consume (t:=[123]) (gap:=[32]) (by decide) rfl rfl ?_
  exact lines ok prev lib (j+1+sym.length+7+x.length+15)

theorem exactGaps {lib f} (h : admissible lib f) :
    gaps 0 (enc (ThorScalar.text .thor lib f)) (ThorFamilyLex.packet lib f) = some [] := by
  simp only [admissible,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨pkg,sym⟩,arg⟩,_⟩,_⟩,xs⟩ := h
  have pk : enc f.pkg ≠ [59] := by
    cases lib
    · change (f.pkg == ThorScalar.ascii "main") = true at pkg
      rw [beq_iff_eq.mp pkg]; decide
    · change ThorScalar.name f.pkg = true at pkg
      exact ThorFamilyTokens.noSemi (by simp [ThorFamilyWords.ordinary,pkg])
  simp only [ThorScalar.text,ThorFamilyLex.joined,List.append_assoc,ThorFamilyLex.packet,
    ThorFamilyLex.opening,List.cons_append,List.nil_append]
  refine consume (t:=word "package") (gap:=[]) (by decide) rfl rfl ?_
  refine consume pk (gap:=[32]) rfl rfl ?_
  rw [ThorFamilyLex.length]
  apply semi
  cases lib
  · exact declaration xs arg sym false (8+f.pkg.length)
  · simp only [ite_true,List.cons_append,List.nil_append]
    refine consume (t:=[64]) (gap:=[10]) (by decide) rfl rfl ?_
    refine consume (t:=[40]) (gap:=[]) (by decide) rfl rfl ?_
    refine consume (t:=word "export") (gap:=[]) (by decide) rfl rfl ?_
    refine consume (t:=[41]) (gap:=[]) (by decide) rfl rfl ?_
    apply semi
    exact declaration xs arg sym true (8+f.pkg.length+10)

end ThorFamilyGaps
