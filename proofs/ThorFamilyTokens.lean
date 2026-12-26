import ThorFamilyWords

/- The scanner emits individual punctuation tokens. Derive the exact
   stream seen by the declaration reader after both normalization passes. -/
namespace ThorFamilyTokens
open ThorInput (word Token Tokens)
open ThorScalar (Bytes File Step admissible text well)
open ThorFamilyLex (enc next body pivot opening symbolAt)
open ThorFamilyWords (token)
open ThorFrontParse
open ThorFrontGrammar (tok)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def grouped (p : Nat) (sym arg : Bytes) : Tokens :=
  let q := p+sym.length+1
  let r := q+6+arg.length
  [token sym p,tok ":" q,tok ":" (q+1),tok "fn" (q+3),tok "(" (q+5),token arg (q+6),
    tok ":" r,tok "int" (r+2),tok ")" (r+5),tok "->" (r+7),tok "int" (r+10),tok "{" (r+14)]

def stream (lib : Bool) (f : File) :=
  opening lib f.pkg ++ grouped (symbolAt lib f) f.symbol f.param ++ body lib (pivot lib f) f.param f.steps

theorem alone {a b : Token} {ts} (h : pairOK a b = false) :
    join (a::b::ts) = a :: join (b::ts) := by rw [join.eq_def]; simp [h]

theorem semi (i ts) : join ((Token.mk [59] i)::ts) = (Token.mk [59] i)::join ts := by
  cases ts with
  | nil => rfl
  | cons t ts => apply alone; simp [pairOK]

theorem beforeSemi (t : Token) (i ts) : join (t::(Token.mk [59] i)::ts) = t::join ((Token.mk [59] i)::ts) := by
  apply alone
  simp [pairOK]

theorem afterBrace (i lib p x xs) (gap : i+1 < p+4) :
    join (tok "{" i::body lib p x xs) = tok "{" i::join (body lib p x xs) := by
  cases xs <;> apply separated <;> exact Nat.ne_of_lt gap

theorem aroundName {arg} (good : ThorScalar.name arg) (a i j) :
    pairOK (tok "(" a) (token arg i) = false ∧ pairOK (token arg i) (tok ":" j) = false := by
  by_cases h : (enc arg).length = 1
  · obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp h
    have ascii := ThorFamilyWords.small (ThorFamilyLex.whole good)
    simp [ThorFrontLex.ascii,eq] at ascii
    have all : (List.range 128).all (fun k => !doubles.contains (txt ⟨[40,k],0⟩) &&
        !doubles.contains (txt ⟨[k,58],0⟩)) := by decide +kernel
    have nope := List.all_eq_true.mp all c (List.mem_range.mpr ascii)
    change (!doubles.contains (txt ⟨[40,c],0⟩) && !doubles.contains (txt ⟨[c,58],0⟩)) = true at nope
    have h1 : doubles.contains (txt (merge (tok "(" a) (token arg i))) = false := by
      simp only [merge,token,eq]
      exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp nope).1
    have h2 : doubles.contains (txt (merge (token arg i) (tok ":" j))) = false := by
      simp only [merge,token,eq]
      exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp nope).2
    simp only [pairOK,h1,h2,Bool.and_false,and_self]
  · simp [pairOK,token,h]

theorem plain {a b : Token} {ts} (ok : doubles.contains (txt (merge a b)) = false) :
    join (a::b::ts) = a::join (b::ts) := by
  apply alone
  simp only [pairOK,ok,Bool.and_false]

theorem joinsBody (lib p x xs) : join (body lib p x xs) = body lib p x xs := by
  induction xs generalizing p x with
  | nil =>
    unfold body
    simp only [ThorFamilyLex.finish,List.cons_append,List.nil_append]
    rw [beforeSemi,semi,beforeSemi,semi]
    cases lib <;> simp [join,pairOK,finish,txt,merge,ThorFrontLex.decode,ThorFrontLex.ascii,word] <;> try rfl
  | cons a as ih =>
    simp only [body,ThorFamilyLex.one,List.cons_append,List.nil_append]
    rw [separated _ _ _ (by simp [finish,ThorFamilyLex.length])]
    rw [plain (by rfl)]
    rw [separated _ _ _ (by simp [finish])]
    rw [separated _ _ _ (by simp [finish,ThorFamilyLex.length])]
    rw [separated _ _ _ (by simp [finish])]
    rw [beforeSemi,semi,ih]


theorem arrow (r ts) :
    join (⟨[45],r+7⟩::⟨[62],r+8⟩::⟨word "int",r+10⟩::ts) =
      tok "->" (r+7)::join (⟨word "int",r+10⟩::ts) := by
  have yes : pairOK ⟨[45],r+7⟩ ⟨[62],r+8⟩ = true := by
    simp only [pairOK,finish,List.length_cons,List.length_nil,show r+7+(0+1) = r+8 by omega,
      beq_self_eq_true]
    rfl
  have no : tripleOK ⟨[45],r+7⟩ ⟨[62],r+8⟩ ⟨word "int",r+10⟩ = false := by
    simp [tripleOK,finish]
  rw [join.eq_def]
  simp only [yes,ite_true,no,Bool.false_eq_true,ite_false]
  rfl

theorem joined (lib f) (h : ThorScalar.name f.param) :
    join (ThorFamilyLex.packet lib f) = stream lib f := by
  unfold ThorFamilyLex.packet stream
  simp only [opening,ThorFamilyLex.signature,grouped,List.append_assoc,List.cons_append,List.nil_append]
  rw [separated _ _ _ (by change 7 ≠ 8; decide),beforeSemi,semi]
  have head (lib p s x) :
      join (ThorFamilyLex.signature p s f.param ++ body lib (p+s.length+7+f.param.length+16) f.param x) =
         grouped p s f.param ++ body lib (p+s.length+7+f.param.length+16) f.param x := by
    let q := p+s.length+1
    let r := q+6+f.param.length
    have par := aroundName h (q+5) (q+6) r
    simp only [ThorFamilyLex.signature,List.cons_append,List.nil_append]
    rw [separated _ _ _ (by simp [finish,ThorFamilyLex.length]),plain (by rfl),
      plain (by rfl),plain (by rfl)]
    erw [alone par.1,alone par.2]
    rw [plain (by rfl),plain (by rfl),plain (by rfl),arrow,plain (by rfl)]
    erw [afterBrace _ _ _ _ _ (by omega)]
    rw [joinsBody]
    rfl
  cases lib
  · exact congrArg (fun ts => _ :: _ :: _ :: ts) (head false (symbolAt false f) f.symbol f.steps)
  · simp only [ite_true,List.cons_append,List.nil_append]
    rw [plain (by rfl),plain (by rfl),plain (by rfl),beforeSemi,semi]
    exact congrArg (fun ts => _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: ts)
      (head true (symbolAt true f) f.symbol f.steps)


theorem noSemi {s} (ok : ThorFamilyWords.ordinary s) : enc s ≠ [59] :=
  ThorFamilyWords.distinct (x:=";") ok (by decide)

theorem startsBody {xs used x} (arg : ThorScalar.name x) (ok : well used xs) (lib p) :
    starts ":" (body lib p x xs) = false := by
  have skip {s} (h : ThorScalar.name s) : enc s ≠ word ":" :=
    ThorFamilyWords.distinct (x:=":") (by simp [ThorFamilyWords.ordinary,h]) (by decide)
  cases xs with
  | nil => exact beq_eq_false_iff_ne.mpr (skip arg)
  | cons a as =>
    simp only [well,Bool.and_eq_true_iff] at ok
    exact beq_eq_false_iff_ne.mpr (skip ok.1.1.1.1)

theorem linesBody {xs used x} (arg : ThorScalar.name x) (ok : well used xs) (lib p raw) :
    continuationsAt raw 0 (body lib p x xs) = body lib p x xs := by
  have first := noSemi (s:=x) (by simp [ThorFamilyWords.ordinary,arg])
  induction xs generalizing p used x with
  | nil =>
    cases lib <;> simp [body,ThorFamilyLex.finish,continuationsAt,starts,word]
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at ok
    have v := noSemi (s:=a.localName) (by simp [ThorFamilyWords.ordinary,ok.1.1.1.1])
    have num := noSemi (s:=a.literal) (by simp [ThorFamilyWords.ordinary,ok.1.1.2])
    have op : a.op.toNat ≠ 59 := by
      have which := ok.1.2
      simp [ThorScalar.supported] at which
      rcases which with (h|h)|h <;> rw [h] <;> decide
    have tail := ih ok.1.1.1.1 ok.2 (next p x a) v
    have notColon := startsBody ok.1.1.1.1 ok.2 lib (next p x a)
    simp [body,ThorFamilyLex.one,continuationsAt,first,v,num,op,tail,notColon]

theorem normalized {lib f} (ok : admissible lib f) (raw) :
    continuations raw (join (ThorFamilyLex.packet lib f)) = stream lib f := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨pkg,sym⟩,arg⟩,_⟩,_⟩,steps⟩ := ok
  have s := noSemi (s:=f.symbol) (by simp [ThorFamilyWords.ordinary,sym])
  have a := noSemi (s:=f.param) (by simp [ThorFamilyWords.ordinary,arg])
  have l := linesBody arg steps lib (pivot lib f) raw
  have symbol : enc f.symbol ≠ word ":" :=
    ThorFamilyWords.distinct (by simp [ThorFamilyWords.ordinary,sym]) (by decide)
  rw [joined _ _ arg]
  cases lib <;> simp [stream,opening,grouped,token,tok,continuations,continuationsAt,starts,
    s,a,word,l,show enc f.symbol ≠ [58] from symbol]

end ThorFamilyTokens
