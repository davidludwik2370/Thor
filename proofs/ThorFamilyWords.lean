import ThorFamilyLex
import ThorFrontGrammar

/- Relate arbitrary scalar identifiers and decimal literals to the actual
   general parser predicates. In particular an initial f is ordinary here,
   and the contextual word set can still be a variable. -/
namespace ThorFamilyWords
open ThorInput (word Token Tokens)
open ThorFamilyLex (enc)
open ThorFrontParse
open ThorFrontGrammar
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def token (s : ThorScalar.Bytes) (p : Nat) : Token := ⟨enc s,p⟩

theorem small {s} (h : ThorFamilyLex.Whole s) : ThorFrontLex.ascii (enc s) = true := by
  apply List.all_eq_true.mpr
  intro c m
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
  have a := List.all_eq_true.mp h.1 b mem
  simp [ThorScalar.atom,ThorScalar.digit,ThorScalar.letter,UInt8.le_iff_toNat_le,← UInt8.toNat_inj] at a
  simp only [decide_eq_true_eq]
  omega

theorem spelling {s} (h : ThorFamilyLex.Whole s) (p) :
    word (txt (token s p)) = enc s := by
  have back {n : Nat} (lt : n < 128) : (Char.ofNat n).toNat = n := by
    have v : n.isValidChar := Or.inl (by omega)
    rw [Char.ofNat,dite_eq_left v]
    rfl
  simp only [word,txt,token,ThorFrontLex.decode,small h,ite_true,Option.getD_some,
    String.toList_ofList,List.map_map]
  exact List.map_congr_left (g:=id) (fun x m => back (of_decide_eq_true
    (List.all_eq_true.mp (small h) x m))) |>.trans (List.map_id _)

def ordinary (bs : ThorScalar.Bytes) := ThorScalar.name bs || ThorScalar.number bs

theorem excluded {s} (h : ordinary s) (p) {x} (test : ordinary (ThorScalar.ascii x) = false) :
    txt (token s p) ≠ x := by
  intro e
  have good : ThorFamilyLex.Whole s := (Bool.or_eq_true_iff.mp h).elim
    ThorFamilyLex.whole ThorFamilyLex.integer
  have w := spelling good p
  rw [e] at w
  have a : ThorScalar.ascii x = s := by
    rw [show ThorScalar.ascii x = (word x).map Nat.toUInt8 by simp [word,ThorScalar.ascii,Function.comp_def]]
    rw [w,ThorFamilyLex.decode]
  rw [a,h] at test
  contradiction

theorem distinct {s} (h : ordinary s) {x} (test : ordinary (ThorScalar.ascii x) = false) :
    enc s ≠ word x := by
  intro e
  have a : ThorScalar.ascii x = s := by
    rw [show ThorScalar.ascii x = (word x).map Nat.toUInt8 by simp [word,ThorScalar.ascii,Function.comp_def]]
    rw [← e,ThorFamilyLex.decode]
  rw [a,h] at test
  contradiction

theorem avoids {s} (h : ordinary s) (p xs)
    (check : List.all xs (fun x => !ordinary (ThorScalar.ascii x)) = true) :
    xs.contains (txt (token s p)) = false := by
  apply Bool.eq_false_iff.mpr
  intro mem
  exact excluded h p (x:=txt (token s p)) (by simpa using List.all_eq_true.mp check _ (List.contains_iff_mem.mp mem)) rfl

theorem unquoted {s} (h : ThorFamilyLex.Whole s) (p) :
    ThorFrontLex.pieces (token s p) = none := by
  have valid : (enc s).all ThorInput.part := by
    apply List.all_eq_true.mpr
    intro c m
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    exact (ThorFamilyLex.atomPart (List.all_eq_true.mp h.1 b mem)).1
  unfold token
  generalize enc s = bs at *
  match bs with
  | [] => rfl
  | a::as =>
    by_cases first : a = 102
    · subst a
      cases as with
      | nil => rfl
      | cons c cs =>
        have x := List.all_eq_true.mp valid c (by simp)
        have ne : c ≠ 33 ∧ c ≠ 34 ∧ c ≠ 96 := by
          simp [ThorInput.part,ThorInput.letter,ThorInput.digit] at x
          omega
        simp [ThorFrontLex.pieces,ne.1,ne.2.1,ne.2.2,guard]
    · simp [ThorFrontLex.pieces,first]

theorem simple {s} (h : ordinary s) (p) : Simple (token s p) := by
  have good : ThorFamilyLex.Whole s := (Bool.or_eq_true_iff.mp h).elim
    ThorFamilyLex.whole ThorFamilyLex.integer
  refine ⟨?_,?_,avoids h p _ (by decide +kernel),?_,unquoted good p⟩
  · unfold token
    dsimp only
    repeat' first | apply And.intro | exact distinct h (by decide +kernel)
  all_goals repeat' first | apply And.intro | exact excluded h p (by decide +kernel)

theorem ident {s} (h : ThorScalar.name s) (p) : isName (token s p) := by
  have good := ThorFamilyLex.whole h
  have full : ordinary s := by simp [ordinary,h]
  have kw : ThorFrontParser.keywords.any (fun t => t.2 == txt (token s p)) = false := by
    have ok : ThorFrontParser.keywords.all (fun t => !ordinary (ThorScalar.ascii t.2)) := by decide +kernel
    apply List.any_eq_false.mpr
    intro a m e
    exact excluded full p (by simpa using List.all_eq_true.mp ok a m) (beq_iff_eq.mp e).symm
  have ok : ThorFrontLex.name (enc s) = true := by
    rw [ThorFrontLex.name,ite_eq_left (small good), Bool.and_eq_true_iff]
    constructor
    · cases s with
      | nil => contradiction
      | cons c cs =>
        have yes : ThorScalar.letter c := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
        change ThorInput.letter c.toNat = true
        simp [ThorScalar.letter,UInt8.le_iff_toNat_le] at yes
        simp [ThorInput.letter]
        omega
    · apply List.all_eq_true.mpr
      intro c m
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
      exact (ThorFamilyLex.atomPart (List.all_eq_true.mp good.1 b mem)).1
  unfold isName
  rw [kw,avoids full p _ (by decide +kernel)]
  simp [token,ok]

theorem tailWord {s} (h : ThorScalar.name s) (p) :
    TailWord (token s p) (nameTree (token s p)) := by
  have a : ordinary s := by simp [ordinary,h]
  exact ⟨⟨simple a p,.ref (ident h p),distinct a (by decide),distinct a (by decide)⟩,
    avoids a p _ (by decide +kernel)⟩

theorem binder {s} (h : ThorScalar.name s) (p) : BinderName (token s p) := by
  have a : ordinary s := by simp [ordinary,h]
  exact ⟨ident h p,⟨excluded a p (by decide),excluded a p (by decide),excluded a p (by decide)⟩,
    distinct a (by decide)⟩

theorem decimal {s} (h : ThorScalar.number s) (p) :
    Scalar (token s p) (build "Literal" (extent (token s p)) (op := "integer")) := by
  have good := ThorFamilyLex.integer h
  have full : ordinary s := by simp [ordinary,h]
  have dig : ∀ c ∈ enc s, ThorInput.digit c = true := by
    intro c m
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 b mem
    simpa [ThorScalar.digit,UInt8.le_iff_toNat_le,ThorInput.digit] using yes
  have hd : (enc s).head?.any ThorInput.digit = true := by
    cases s with
    | nil => contradiction
    | cons c cs => exact dig _ List.mem_cons_self
  have first : (enc s).head?.any ThorInput.letter = false := by
    cases s with
    | nil => contradiction
    | cons c cs =>
      change ThorInput.digit c.toNat = true at hd
      change ThorInput.letter c.toNat = false
      simp [ThorInput.digit] at hd
      simp [ThorInput.letter]
      omega
  have empty : (enc s).dropWhile ThorFrontLex.decimalDigit = [] := by
    simpa using ThorFrontLex.decimalTail (digits:=enc s) (fun c m => by
      simp [ThorFrontLex.decimalDigit,dig c m]) []
  have base : ThorFrontLex.based (enc s) = none := by
    generalize enc s = ds at *
    match ds with
    | [] | [_] => rfl
    | a::b::ds =>
      have d := dig b (by simp)
      simp [ThorInput.digit] at d
      simp [ThorFrontLex.based,show b ≠ 98 by omega,show b ≠ 111 by omega,show b ≠ 100 by omega,
        show b ≠ 122 by omega,show b ≠ 120 by omega,show b ≠ 104 by omega]
  refine .lit ?_ (excluded full p (by decide)) (excluded full p (by decide)) ?_
  · simp [isName,token,ThorFrontLex.name,small good,first]
  · simp [ThorFrontLex.number,token,base,empty,hd,guard,ThorFrontLex.exponent]

end ThorFamilyWords
