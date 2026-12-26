import ThorFamilyTokens

/- Actual precedence parsing and statement consumption. The conclusion
   describes trees and source positions without referring to a parser run. -/
namespace ThorFamilyBody
open ThorInput (word Token Tokens)
open ThorFamilyWords (token simple ident tailWord decimal)
open ThorScalar (File Step Bytes well)
open ThorFamilyLex (body next)
open ThorFrontParse ThorFrontGrammar
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def exprTree (n op x : Token) :=
  binary (txt op) (build "Literal" (extent n) (op := "integer")) (nameTree x)

theorem right {t} (good : TailWord t (nameTree t)) (reader n i tail lo)
    (prec : 0 < lo) :
    exprUsing reader (n+1) {} lo (t::tok ";" i::tail) =
      some (nameTree t,tok ";" i::tail) := by
  obtain ⟨f,pr,sw,ha⟩ := good.simple.live
  rw [exprUsing.eq_2]
  simp only [starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,
    beq_eq_false_iff_ne.mpr pr, beq_eq_false_iff_ne.mpr sw, beq_eq_false_iff_ne.mpr ha,
    Bool.false_and,Bool.or_self,Bool.false_eq_true,ite_false,
    stopAtom reader.explicitType good.simple good.scalar _ _ (.semi i)]
  change tails _ {} lo (_+1) _ _ = _
  exact weaker prec

theorem left {t v} (h : Simple t) (a : Scalar t v) (r s : Read) (ty op tail)
    (mark : starts "[" (op::tail) = false) :
    atom ty r s (t::op::tail) = some (v,op::tail) := by
  obtain ⟨_,⟨hh,_,hl⟩,_,⟨a1,a2,a3,a4,a5,a6,a7⟩,plain⟩ := h
  rw [atom.eq_2]
  simp only [beq_eq_false_iff_ne.mpr a1, beq_eq_false_iff_ne.mpr a2, beq_eq_false_iff_ne.mpr a3,
    beq_eq_false_iff_ne.mpr a4,beq_eq_false_iff_ne.mpr a5,beq_eq_false_iff_ne.mpr a6,
    beq_eq_false_iff_ne.mpr a7,mark,Bool.and_false,Bool.or_self,Bool.false_eq_true,ite_false,plain]
  cases a with
  | ref yes => simp [yes]
  | lit no blank brace num => simp [no,blank,brace,hl,hh,num]
  | quoted no blank brace num which =>
    cases which with
    | inl q | inr q => simp [no,blank,brace,hl,hh,num,q]

theorem infixRead {t x op} (reader n j i rest)
    (h : Simple t) (lit : Scalar t (build "Literal" (extent t) (op := "integer")))
    (sym : ThorScalar.supported op) (good : TailWord x (nameTree x)) :
    exprUsing reader (n+2) {} 1 (t::⟨[op.toNat],j⟩::x::tok ";" i::rest) =
      some (exprTree t ⟨[op.toNat],j⟩ x,tok ";" i::rest) := by
  obtain ⟨f,pr,sw,ha⟩ := h.live
  have skip : starts "[" (⟨[op.toNat],j⟩::x::tok ";" i::rest) = false := by
    simp [ThorScalar.supported] at sym
    rcases sym with (rfl|rfl)|rfl <;> rfl
  rw [exprUsing.eq_2]
  simp only [starts,List.head?_cons,Option.any_some,beq_eq_false_iff_ne.mpr f,
    beq_eq_false_iff_ne.mpr pr, beq_eq_false_iff_ne.mpr sw, beq_eq_false_iff_ne.mpr ha,
    Bool.false_and,Bool.or_self,Bool.false_eq_true,ite_false,
    left h lit _ _ _ _ _ skip]
  let operand := build "Literal" (extent t) (op := "integer")
  let tail := tok ";" i::rest
  let args := x::tail
  suffices stepRead : ∀ (s : String) (prec : Nat), 0 < prec →
      ((exprUsing reader (n+1) {} prec args >>= fun (y,ts) => some (binary s operand y,ts)) >>=
       fun (z,ts) => tails (exprUsing reader (n+1)) {} 1 (args.length+1) z ts) =
      some (binary s operand (nameTree x),tail) by
    simp [ThorScalar.supported] at sym
    rcases sym with (rfl|rfl)|rfl
    · exact stepRead "*" 8 (by decide)
    · exact stepRead "+" 7 (by decide)
    · exact stepRead "-" 7 (by decide)
  intro s prec pos
  unfold args tail
  rw [right good reader n i rest prec pos]
  rfl

def line (p : Nat) (x : Bytes) (a : Step) : Item :=
  let q := p+4+a.localName.length+1
  let r := q+3+a.literal.length+1
  let value := exprTree (token a.literal (q+3)) ⟨[a.op.toNat],r⟩ (token x (r+2))
  variableItem (token a.localName (p+4)) [] none (some (tok ">" (q+1))) [value] value

theorem values {s x op} (n j i pos rest) (reader : Readers)
    (valid : ThorScalar.number s) (sym : ThorScalar.supported op) (read : ThorScalar.name x) :
    let t := token s n
    let ref := token x pos
    let ts := t::(Token.mk [op.toNat] j)::ref::tok ";" i::rest
    resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts =
      some ([exprTree t ⟨[op.toNat],j⟩ ref],tok ";" i::rest) := by
  dsimp only
  have bound := exprFuel (token s n::⟨[op.toNat],j⟩::token x pos::tok ";" i::rest)
  generalize expressionFuel _ = k at *
  obtain ⟨m,rfl⟩ : ∃ m, k = m + 2 := by simp only [List.length_cons] at bound; exact ⟨k-2,by omega⟩
  have a := simple (s:=s) (by simp [ThorFamilyWords.ordinary,valid]) n
  rw [List.length_cons,resultList.eq_2,infixRead reader m j i rest a (decimal valid n) sym (tailWord read pos)]
  rfl

theorem simpleRow {t} (good : TailWord t (nameTree t)) (named : isName t) (q ts v rest reader)
    (parsed : resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts = some ([v],rest)) :
    simpleWith reader true (t::tok ":" q::tok ">" (q+1)::ts) =
      some (variableItem t [] none (some (tok ">" (q+1))) [v] v,rest) := by
  have o := good.plain
  simp at o
  rcases o with ⟨_,_,_,_,_,_,_,_,a,b,c,d⟩
  have names := group (Names.one t q (by simp [named])) (tok ">" (q+1)::ts)
  rw [List.cons_append,List.cons_append,List.nil_append] at names
  simp only [simpleWith,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
    beq_eq_false_iff_ne.mpr c,beq_eq_false_iff_ne.mpr d,Bool.or_self,Bool.false_eq_true,
    ite_false,names]
  change (resultList (exprUsing reader (expressionFuel ts) {}) ts.length ts >>= _) = _
  rw [parsed]
  rfl

theorem row {x a} (p n rest) (arg : ThorScalar.name x) (binder : ThorScalar.name a.localName)
    (lit : ThorScalar.number a.literal) (sym : ThorScalar.supported a.op) :
    let q := p+4+a.localName.length+1
    let r := q+3+a.literal.length+1
    statement (n+1) true (ThorFamilyLex.one p x a ++ rest) =
      some (line p x a,tok ";" (r+2+x.length)::rest) := by
  let q := p+4+a.localName.length+1
  let r := q+3+a.literal.length+1
  let t := token a.localName (p+4)
  have h := tailWord binder (p+4)
  dsimp only [ThorFamilyLex.one,List.cons_append,List.nil_append]
  erw [plainStmt (x:=t) ⟨h.plain⟩]
  exact simpleRow h (ident binder _) q _ _ _ _ (values (q+3) r (r+2+x.length) (r+2) rest _ lit sym arg)

def exitItem (p : Nat) (x : Bytes) : Item :=
  let v := nameTree (token x (p+4))
  ⟨ret v.span.1 v.span.2 [v]⟩

def items : Nat → Bytes → List Step → List Item
  | p,x,[] => [exitItem p x]
  | p,x,a::as => line p x a::items (next p x a) a.localName as

def close : Nat → Bytes → List Step → Nat
  | p,x,[] => p+4+x.length+1
  | p,x,a::as => close (next p x a) a.localName as

def rest (lib : Bool) (b : Nat) : Tokens :=
  [tok ";" (b+1)] ++ if lib then [] else
    [tok "main" (b+2),tok ":" (b+7),tok ":" (b+8),tok "proc" (b+10),
     tok "(" (b+14),tok ")" (b+15),tok "{" (b+17),tok "}" (b+18),tok ";" (b+19)]

theorem list {x used xs} (arg : ThorScalar.name x) (valid : well used xs)
    (lib p n fuel) (room : xs.length+2 ≤ fuel) :
    statements (statement (n+1) true) fuel (body lib p x xs) =
      some (items p x xs,tok "}" (close p x xs),rest lib (close p x xs)) := by
  induction xs generalizing used x p fuel with
  | nil =>
    let i := p+4+x.length
    have h := tailWord arg (p+4)
    have read := implicitRead h (.separated i (i+1) (rest lib (i+1))) n
    have miss : expect "}" (body lib p x []) = none := by
      change expect "}" (token x (p+4)::_) = none
      simp [expect,h.value.2]
    obtain ⟨m,rfl⟩ : ∃ m, fuel = m+2 := ⟨fuel-2,by omega⟩
    rw [statements.eq_2,miss]
    erw [read]
    rfl
  | cons a as ih =>
    simp only [well,Bool.and_eq_true_iff] at valid
    obtain ⟨⟨⟨⟨binder,_⟩,lit⟩,sym⟩,tail⟩ := valid
    cases fuel with
    | zero => omega
    | succ fuel =>
      have read := row (a:=a) p n (body lib (next p x a) a.localName as) arg binder lit sym
      have miss : expect "}" (body lib p x (a::as)) = none := by
        have h := (tailWord binder (p+4)).value.2
        change expect "}" (token a.localName (p+4)::_) = none
        simp [expect,h]
      rw [statements.eq_2,miss]
      have later := ih binder tail (next p x a) fuel (by simpa using room)
      simp only [body,read]
      change (statements _ fuel (body lib (next p x a) a.localName as) >>= _) = _
      rw [later]
      rfl

theorem room (lib p x xs) : xs.length + 1 ≤ (body lib p x xs).length := by
  induction xs generalizing p x with
  | nil => cases lib <;> simp [body,ThorFamilyLex.finish]
  | cons a as ih =>
    have h := ih (next p x a) a.localName
    simp only [body,List.length_append,List.length_cons,ThorFamilyLex.one]
    omega

def blockTree (a p x xs) :=
  build "Block" (a,close p x xs+1) ((items p x xs).map Item.tree)

theorem blockRead {x used xs} (arg : ThorScalar.name x) (valid : well used xs) (lib p a n) :
    block (n+1) true (tok "{" a::body lib p x xs) =
      some (Item.mk (blockTree a p x xs),rest lib (close p x xs)) := by
  change (statements (statement (n+1) true) ((body lib p x xs).length+1) (body lib p x xs) >>= _) = _
  rw [list arg valid lib p n _ (Nat.succ_le_succ (room ..))]
  rfl

end ThorFamilyBody
