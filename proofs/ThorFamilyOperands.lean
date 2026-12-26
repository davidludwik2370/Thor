import ThorFamilyWorld
import ThorFamilyRegistry

/- Reconcile the expression reader's token decoding with the syntax
   reader. A variable must follow the lexical branch, not a literal,
   unary operation, conversion or invocation. -/
namespace ThorFamilyOperands
open ThorFamilyWords (token ordinary)
open ThorFamilyFormals (tk)
open ThorFamilyLex (enc)
open ThorScalar (Bytes name)
open ThorFrontRead (str tok nextTo)
open ThorFrontExpr ThorFrontBodies
open ThorInput (Tokens Token)
open ThorFrontConstant (operator)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def label (x : Bytes) := str (token x 0)

theorem decoded {x} (h : ordinary x) (p) :
    ThorFrontParse.txt (token x p) = str (token x p) := by
  have whole := (Bool.or_eq_true_iff.mp h).elim ThorFamilyLex.whole ThorFamilyLex.integer
  simp only [ThorFrontParse.txt,token,ThorFrontLex.decode,ThorFamilyWords.small whole,
    ite_true,Option.getD_some,str]

theorem inject {x y} (hx : name x) (hy : name y) (e : label x = label y) : x = y := by
  apply ThorFamilyRegistry.inj hx hy
  rw [ThorFamilyRegistry.label,ThorFamilyRegistry.label,decoded (by simp [ordinary,hx]),
    decoded (by simp [ordinary,hy])]
  exact e

theorem unary {x} (h : ordinary x) (p) :
    ["-","+","!","&","~"].contains (str (token x p)) = false := by
  rw [← decoded h]
  exact ThorFamilyWords.avoids h _ _ (by decide)

theorem notDigit {x} (h : name x) : (enc x).all ThorInput.digit = false := by
  cases x with
  | nil => contradiction
  | cons b bs =>
    have letter := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    simp [ThorScalar.letter,UInt8.le_iff_toNat_le] at letter
    have no : ThorInput.digit b.toNat = false := by simp [ThorInput.digit]; omega
    simp [enc,no]

def literal (x : Bytes) (p : Nat) : Value :=
  ⟨p,p+x.length,.atom "int" true,{},[],none⟩
def variableAt (x : Bytes) (p site : Nat) : Value :=
  ⟨p,p+x.length,.atom "int" false,{refs := [(p,(0,site))]},[],none⟩

theorem number {x} (h : ThorScalar.number x) (ctx env parse p t ts) :
    primary ctx env parse (token x p :: t :: ts) = some (literal x p,t::ts) := by
  have digits : (token x p).text.all ThorInput.digit = true := by
    apply List.all_eq_true.mpr
    intro c m
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 b mem
    simpa [ThorScalar.digit,UInt8.le_iff_toNat_le,ThorInput.digit] using yes
  have ord : ordinary x := by simp [ordinary,h]
  have no : tok (token x p) "(" = false :=
    beq_eq_false_iff_ne.mpr (ThorFamilyWords.distinct ord (by decide))
  rw [primary,no,unary ord,digits]
  simp only [Bool.false_eq_true,ite_false,ite_true,literal,stop,token,enc,List.length_map]
  rfl

def Points (env : Env) (x : Bytes) (site : Nat) :=
  ThorFrontScope.resolve env.scope (label x) = some (.atom "int" false) ∧
  env.sites.lookup (label x) = some site ∧ env.handlers = []

theorem readName {ctx : Context} (file : ctx.body.owner.site.1 = 0)
    {env x site} (h : name x) (valid : Points env x site) (parse p s ts) :
    primary ctx env parse (token x p :: tk ";" s :: ts) =
      some (variableAt x p site,tk ";" s :: ts) := by
  have no {k} (test : ordinary (ThorScalar.ascii k) = false) : tok (token x p) k = false :=
    ThorFamilyCatalog.different h p test
  have dig : (token x p).text.all ThorInput.digit = false := notDigit h
  have spell : str (token x p) = label x := rfl
  rw [primary,no (k:="(") (by decide),unary (by simp [ordinary,h]),dig]
  simp only [ThorFrontRead.boolean,no (k:="true") (by decide),no (k:="false") (by decide),
    no (k:="#") (by decide),no (k:="cast") (by decide),Bool.false_eq_true,ite_false,Option.isSome_none,
    spell,valid.1,valid.2.1,Option.bind_eq_bind,Option.bind_some,valid.2.2,file]
  simp only [stop,token,enc,List.length_map,variableAt]
  rfl

theorem endOp (s : Nat) (ts : Tokens) : operator (tk ";" s :: ts) = none := by
  cases ts with
  | nil => rfl
  | cons a ts =>
    rw [operator]
    by_cases h : nextTo (tk ";" s) a = true
    · have ne {k : String} (e : k.toList.head? ≠ some ';') : (str (tk ";" s) ++ str a == k) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro w
        apply e
        rw [← w,String.toList_append]
        rfl
      simp only [h,ite_true,List.contains_cons,ne (k:="<<") (by decide),ne (k:=">>") (by decide),
        ne (k:="&~") (by decide),ne (k:="%%") (by decide),ne (k:="||") (by decide),
        ne (k:="&&") (by decide),ne (k:="==") (by decide),ne (k:="!=") (by decide),
        ne (k:="<=") (by decide),ne (k:=">=") (by decide)]
      rfl
    · simp only [h]
      rfl
end ThorFamilyOperands
