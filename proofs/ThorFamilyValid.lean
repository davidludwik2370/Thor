import ThorFamilyDetails

/- Discharge the resolver's validity guard independently of its search.
   Real names must match the original UTF-8 bytes. Never use an exception
   for a synthetic identifier, even for the two int names in the signature. -/
namespace ThorFamilyValid
open ThorFamilyLex (enc next pivot symbolAt)
open ThorFamilyBody (close)
open ThorFamilyWords (token)
open ThorFamilyRows (rows header entry body binding ident)
open ThorFamilyParse (raw)
open ThorFamilyWire (packet)
open ThorScalar (Bytes File Step well admissible)
open ThorFrontParse (txt extent)
open ThorFrontGrammar (tok)
open ThorFrontResolve (spelling)
open ThorIndexRoute (field)
open ThorInput (Tokens Token)
open ThorIndexFrontend (Wire Row)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem utf8 {xs} (a : ThorFrontLex.ascii xs) :
    (xs.map Char.ofNat).utf8Encode.data.toList.map UInt8.toNat = xs := by
  have single : ∀ n : Fin 128, [Char.ofNat n.val].utf8Encode.data.toList.map UInt8.toNat = [n.val] :=
    by decide +kernel
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ThorFrontLex.ascii,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [List.map_cons,List.utf8Encode_cons,ByteArray.data_append,Array.toList_append,
      List.map_append,ih a.2,single ⟨x,a.1⟩]
    rfl

theorem letters {x} (h : ThorScalar.name x) (p) :
    spelling (txt (token x p)) = enc x := by
  have small := ThorFamilyWords.small (ThorFamilyLex.whole h)
  simp only [txt,token,ThorFrontLex.decode,small,ite_true,Option.getD_some]
  exact utf8 small

def Spells (src : List Nat) (ts : Tokens) :=
  ∀ t ∈ ts, t.text ≠ [59] → field src (extent t) = t.text

theorem split {src as bs} (h : Spells src (as ++ bs)) :
    Spells src as ∧ Spells src bs :=
  ⟨fun t m => h t (List.mem_append_left _ m),fun t m => h t (List.mem_append_right _ m)⟩

theorem spelled {lib f} (h : admissible lib f) :
    Spells (raw lib f) (ThorFamilyTokens.stream lib f) := by
  have scan := ThorFamilyLex.scanned h
  simp only [admissible,Bool.and_eq_true_iff] at h
  rw [← ThorFamilyTokens.joined lib f h.1.1.1.2]
  intro t m real
  obtain ⟨pre,post,file,pos⟩ := ThorFrontParse.lexeme scan m real
  simp only [raw,file,field,extent,ThorFrontParse.finish,pos,Nat.add_sub_cancel_left,
    List.append_assoc,List.drop_left,List.take_left]

def Good (src : List Nat) (r : Row) : Prop :=
  ThorFrontSyntax.grammar.contains r.kind = true ∧ r.span.1 ≤ r.span.2 ∧
  r.span.2 ≤ src.length ∧ (r.kind = "Ident" → field src r.span = spelling r.name) ∧
  r.parent.isSome = true

def All (src : List Nat) (rs : Wire) := ∀ r ∈ rs, Good src r

theorem append {src a b} (ha : All src a) (hb : All src b) : All src (a ++ b) :=
  fun r m => (List.mem_append.mp m).elim (ha r) (hb r)

theorem named {src ts} (h : Spells src ts) {t : Token} (m : t ∈ ts) (real : t.text ≠ [59])
    (spell : spelling (txt t) = t.text) (nonempty : t.text ≠ []) (p) : Good src (ident t p) := by
  have eq := h t m real
  have within : (extent t).2 ≤ src.length ∨ t.text = [] := by
    have len := congrArg List.length eq
    simp only [field,extent,ThorFrontParse.finish,List.length_take,List.length_drop,
      Nat.add_sub_cancel_left] at len
    simp only [extent,ThorFrontParse.finish,← List.length_eq_zero_iff]
    omega
  -- Require the nonempty token even though a zero-width lexeme could
  -- otherwise match the end of every source.
  exact ⟨rfl,Nat.le_add_right _ _,within.resolve_right nonempty,fun _ => eq.trans spell.symm,rfl⟩


theorem user {src ts x} (h : Spells src ts) {p} (ok : ThorScalar.name x)
    (m : token x p ∈ ts) (i) : Good src (ident (token x p) i) :=
  named h m (ThorFamilyTokens.noSemi (by simp [ThorFamilyWords.ordinary,ok])) (letters ok p)
    (by simpa [token,enc] using (ThorFamilyLex.whole ok).2) i

theorem distance (p x xs) : p < close p x xs := by
  induction xs generalizing p x with
  | nil => rw [close]; omega
  | cons a as ih =>
    rw [close]
    exact Nat.lt_trans (by unfold next; omega) (ih _ _)

theorem width (lib p x xs) :
    p+(ThorScalar.rows .thor lib x xs).length = close p x xs + if lib then 2 else 20 := by
  induction xs generalizing p x with
  | nil =>
    simp only [ThorScalar.rows,List.length_append,close]
    cases lib <;> simp only [Nat.add_assoc] <;> rfl
  | cons a as ih =>
    rw [close,← ih]
    simp only [ThorScalar.rows,List.length_append,List.length_cons,List.length_nil,next,
      show (ThorScalar.ascii "    ").length = 4 by rfl,
      show (ThorScalar.assignText .thor).length = 4 by rfl]
    omega

theorem length (lib f) : (raw lib f).length =
    close (pivot lib f) f.param f.steps + if lib then 2 else 20 := by
  obtain ⟨a,_,b⟩ := ThorFamilyApply.cuts lib f
  rw [raw,ThorFamilyLex.length,a,List.length_append,b,width]

theorem locals {src xs x used lib p} (prev : ThorScalar.name x) (ok : well used xs)
    (h : Spells src (ThorFamilyLex.body lib p x xs)) (within : close p x xs ≤ src.length) (i up) :
    All src (body p x xs i up) := by
  induction xs generalizing used p x i with
  | nil =>
    rw [close] at within
    simp only [body,All,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨⟨rfl,?_,?_,by simp,rfl⟩,user h prev (by
      simp [ThorFamilyLex.body,ThorFamilyLex.finish,token]) _⟩ <;>
      simp only [extent,ThorFrontParse.finish,token,ThorFamilyLex.length] <;> omega
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    rw [ThorFamilyLex.body] at h
    rw [close] at within
    have ⟨head,more⟩ := split h
    rw [body]
    refine append ?_ (ih ok.1.1.1.1 ok.2 more within _)
    have le := Nat.le_trans (Nat.le_of_lt (distance _ _ _)) within
    unfold next at le
    simp only [binding,All,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨?_,user head ok.1.1.1.1 (by simp [ThorFamilyLex.one,token]) _,?_,?_,
      user head prev (by simp [ThorFamilyLex.one,token]) _⟩ <;>
      refine ⟨rfl,?_,?_,by simp,rfl⟩ <;>
      simp only [extent,ThorFrontParse.finish,token,ThorFamilyLex.length] <;> omega


theorem headRows {lib f} (ok : admissible lib f) :
    All (raw lib f) (header lib f).tail := by
  obtain ⟨a,b⟩ := (split (split (spelled ok)).1)
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have sym := ok.1.1.1.1.2
  have arg := ok.1.1.1.2
  have pos : symbolAt lib f + f.symbol.length + 7 + f.param.length + 16 <
      close (pivot lib f) f.param f.steps := distance (pivot lib f) f.param f.steps
  have bound : close (pivot lib f) f.param f.steps + 1 ≤ (raw lib f).length := by
    rw [length]; split <;> omega
  have result : All (raw lib f) ((header lib f).drop (if lib then 4 else 2)) := by
    have names (p i) (h : tok "int" p ∈ ThorFamilyTokens.grouped (symbolAt lib f) f.symbol f.param) :
        Good (raw lib f) (ident (tok "int" p) i) :=
      named b h (by exact fun e => nomatch e) rfl (by exact fun e => nomatch e) i
    cases lib <;> simp only [header,Bool.false_eq_true,ite_false,ite_true,
      List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero,All,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;>
      refine ⟨user b sym (by simp [ThorFamilyTokens.grouped]) _,?_,?_,?_,?_,
        user b arg (by simp [ThorFamilyTokens.grouped]) _,names _ _ (by simp [ThorFamilyTokens.grouped]),
        ?_,?_,names _ _ (by simp [ThorFamilyTokens.grouped]),?_⟩ <;>
      refine ⟨rfl,?_,?_,by simp,rfl⟩ <;>
      simp only [extent,ThorFrontParse.finish,tok,
        show (ThorInput.word "int").length = 3 by rfl] <;> omega
  cases lib
  · change All _ (_::_)
    refine fun r m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ ?_) (result r)
    exact ⟨rfl,by dsimp; omega,by dsimp; omega,by simp,rfl⟩
  · have exported := named a (t:=tok "export" (8+f.pkg.length+3))
      (by simp [ThorFamilyLex.opening,tok]) (by exact fun e => nomatch e)
      rfl (by exact fun e => nomatch e) 2
    change All _ (_::_::_::_)
    have z : symbolAt true f = 8+f.pkg.length+11 := rfl
    intro r m
    rcases List.mem_cons.mp m with e|m
    · subst r
      exact ⟨rfl,by dsimp; omega,by dsimp; omega,by simp,rfl⟩
    rcases List.mem_cons.mp m with e|m
    · subst r
      exact ⟨rfl,by dsimp; omega,by dsimp; omega,by simp,rfl⟩
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ exported
    exact result r m

theorem endToken (p x xs) :
    tok "main" (close p x xs+2) ∈ ThorFamilyLex.body false p x xs := by
  induction xs generalizing p x with
  | nil => simp [close,ThorFamilyLex.body,ThorFamilyLex.finish,tok]
  | cons a as ih => exact List.mem_append_right _ (ih _ _)

theorem mainRows (f : File) (h : admissible false f) (i) :
    All (raw false f) (entry (close (pivot false f) f.param f.steps) i) := by
  have within := length false f
  have main := named (split (spelled h)).2 (endToken _ _ _)
    (by exact fun e => nomatch e) rfl (by exact fun e => nomatch e) i
  simp only [entry,All,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,main,?_,?_,?_,?_⟩ <;>
    refine ⟨rfl,?_,?_,by simp,rfl⟩ <;> dsimp at * <;> omega


theorem children {lib f} (ok : admissible lib f) :
    All (raw lib f) (rows lib f).tail := by
  have more := (split (spelled ok)).2
  have top := headRows ok
  have last : All (raw lib f) (if lib then [] else
      entry (close (pivot lib f) f.param f.steps) (15+f.steps.length*5)) := by
    cases lib with
    | false => exact mainRows _ ok _
    | true => simp [All]
  simp only [admissible,Bool.and_eq_true_iff] at ok
  have le : close (pivot lib f) f.param f.steps ≤ (raw lib f).length := by rw [length]; omega
  exact append (append top (locals ok.1.1.1.2 ok.2 more le
    ((ThorFamilyPlan.derived lib f).owner+10) ((ThorFamilyPlan.derived lib f).owner+9))) last

theorem valid {lib f} (ok : admissible lib f) :
    ThorFrontResolve.valid (raw lib f) (rows lib f) := by
  have order := ThorFrontParse.packetOrdered (ThorFamilyWire.parsed ok)
  rw [ThorFamilyWire.resolved] at order
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by rfl,List.all_eq_true.mpr ?_⟩
  intro i m
  have atRow := List.getElem?_eq_getElem (List.mem_range.mp m)
  cases i with
  | zero =>
    change (true && decide (0 ≤ (raw lib f).length) && decide ((raw lib f).length ≤ (raw lib f).length)
      && true && true) = true
    simp
  | succ n =>
    have inRange := List.mem_range.mp m
    generalize (rows lib f)[n+1] = r at atRow
    have mem : r ∈ (rows lib f).tail := by
      apply List.mem_of_getElem? (i:=n)
      rwa [List.getElem?_tail]
    obtain ⟨tag,le,hi,name,parent⟩ := children ok r mem
    obtain ⟨p,par⟩ := Option.isSome_iff_exists.mp parent
    have earlier : p < n+1 := order (n+1) p (by unfold ThorFrontRoles.Parent; rw [atRow]; exact par)
    have spellingOK : (r.kind != "Ident" || ThorFrontResolve.synthetic (rows lib f) (n+1) r ||
        field (raw lib f) r.span == spelling r.name) = true := by
      by_cases h : r.kind = "Ident"
      · simp [name h]
      · simp [h]
    simp only [atRow,Option.any_some,tag,decide_eq_true le,decide_eq_true hi,
      Bool.and_self,spellingOK,par,decide_eq_true earlier]

end ThorFamilyValid
