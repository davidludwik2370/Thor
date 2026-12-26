import ThorCompute

/- A read-only big number is checked through its complete backing table.
   Generated names are opaque links. Equality never relies on a name hash. -/
namespace ThorDigits
open ThorEval
open ThorProgram (number)

abbrev radix : Nat := 2^63
def decode (digits : List Nat) : Nat := digits.foldr (fun d n => d + radix*n) 0

theorem nextDigit (d : Nat) (ds : List Nat) (small : d < radix) :
    decode (d::ds) % radix = d ∧ decode (d::ds) / radix = decode ds := by
  simp only [decode,List.foldr_cons]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

structure Block where
  id : String
  digits : List Nat

def Block.valid (b : Block) :=
  b.id.startsWith "__big_data_" && b.digits.length ≥ 4 &&
  b.digits.all (· < radix) && decode b.digits != 0 &&
  (b.digits.length == 4 || b.digits.getLast? != some 0)

def Block.tokens (b : Block) : Words :=
  ["@","(","private","=","\"file\"",",","rodata",")",";",b.id,":=","[",toString b.digits.length,
    "]","__big",".","compiler_digit","{"] ++
    List.intercalate [","] (b.digits.map (fun d => [toString d])) ++
    [";","}",";","#","assert","(","__big",".","compiler_digit_bits","==","63",",",
     "\"Unsupported bigint limb layout for constant data\"",")",";"]

-- A nonzero view is signed separately from its little-endian magnitude.
structure Ref where
  name : String
  neg : Bool

def Ref.get (blocks : List Block) (r : Ref) : Option Int :=
  (blocks.find? (·.id == r.name)).map fun b =>
    let n := (decode b.digits : Int)
    if r.neg then -n else n

def Ref.tokens (r : Ref) : Words :=
  ["__big",".","compiler_static_integer","(",r.name,"[",":","]",",",toString r.neg,")"]

structure Fraction where
  num : Int
  den : Nat
  deriving DecidableEq

def Fraction.same (x y : Fraction) : Prop :=
  x.den > 0 ∧ y.den > 0 ∧ x.num*y.den = y.num*x.den

def Fraction.plus (x y : Fraction) : Fraction :=
  ⟨x.num*y.den+y.num*x.den,x.den*y.den⟩

-- A certificate gives a reduced answer, never an assumed gcd reduction.
def canonical (n d : Int) (x : Fraction) :=
  x.den > 0 && d > 0 && Nat.gcd n.natAbs d.natAbs == 1 && n*x.den == x.num*d

theorem exactFraction (n d : Int) (x : Fraction) (h : canonical n d x) :
    (Fraction.mk n d.toNat).same x ∧ Nat.gcd n.natAbs d.toNat = 1 := by
  simp [canonical] at h
  obtain ⟨⟨⟨hp,hd⟩,hg⟩,he⟩ := h
  have eq : d.natAbs = d.toNat := by omega
  rw [eq] at hg
  exact ⟨⟨by change d.toNat > 0; omega,hp,by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ d)] using he⟩,hg⟩

structure Ratio where
  num : Ref
  den : Ref

def Ratio.tokens (r : Ratio) : Words :=
  ["__big",".","compiler_static_rational","("] ++ r.num.tokens ++ [","] ++ r.den.tokens ++ [")"]

def Ratio.check (bs : List Block) (x : Fraction) (r : Ratio) :=
  match r.num.get bs, r.den.get bs with
  | some n, some d => canonical n d x
  | _,_ => false

theorem reduced (bs : List Block) (x : Fraction) (r : Ratio) (h : r.check bs x) :
    ∃ n d, r.num.get bs = some n ∧ r.den.get bs = some d ∧
      (Fraction.mk n d.toNat).same x ∧ Nat.gcd n.natAbs d.toNat = 1 := by
  unfold Ratio.check at h
  split at h
  · exact ⟨_,_,by assumption,by assumption,exactFraction _ _ _ h⟩
  · contradiction

structure Input where
  z : Int
  multiplier : Nat
  addend : Nat
  ratio : Fraction
  decimal : Nat

def Input.integer (x : Input) := x.z*x.multiplier+x.addend
def Input.rational (x : Input) :=
  x.ratio.plus ⟨x.decimal,10^(toString x.decimal).length⟩

def headWords : Words := ["package","main",";","import","\"core:fmt\"",";"]
def mainWords : Words := ["main","::","proc","(",")","{","fmt",".","println","("]
def Input.tokens (x : Input) : Words :=
  headWords ++ ["A","::","Integer","("] ++ number x.z ++ [")",";","B","::","A","*",
    toString x.multiplier,"+",toString x.addend,";","C","::","Rational","("] ++
    number x.ratio.num ++ [",",toString x.ratio.den,")",";","D","::","C","+",
    "0." ++ toString x.decimal,";"] ++ mainWords ++ ["B",",","D",")",";","}",";"]

structure Output where
  a : Ref
  b : Ref
  c : Ratio
  d : Ratio
  table : List Block

def Output.linked (o : Output) :=
  let names := o.table.map Block.id
  let refs := [o.a,o.b,o.c.num,o.c.den,o.d.num,o.d.den]
  names.Nodup && o.table.all Block.valid && names.all fun name => refs.any (·.name == name)

def Output.tokens (o : Output) : Words :=
  headWords ++ ["A",":="] ++ o.a.tokens ++ [";","B",":="] ++ o.b.tokens ++
    [";","C",":="] ++ o.c.tokens ++ [";","D",":="] ++ o.d.tokens ++ [";"] ++
    mainWords ++ o.b.tokens ++ [","] ++ o.d.tokens ++ [")",";","}",";"] ++
    o.table.flatMap Block.tokens ++ ["import","__meta","\"base:intrinsics\"",";",
      "import","__big","\"__thor_runtime:big\"",";"]

def accepts (s t : Words) (x : Input) (o : Output) :=
  s == x.tokens && t == o.tokens && o.linked && o.a.get o.table == some x.z &&
  o.b.get o.table == some x.integer && o.c.check o.table x.ratio && o.d.check o.table x.rational

theorem accepted (s t : Words) (x : Input) (o : Output) (h : accepts s t x o) :
    s = x.tokens ∧ t = o.tokens ∧ o.linked ∧ o.a.get o.table = some x.z ∧
    o.b.get o.table = some x.integer ∧ o.c.check o.table x.ratio ∧ o.d.check o.table x.rational := by
  simpa [accepts,and_assoc] using h

end ThorDigits
