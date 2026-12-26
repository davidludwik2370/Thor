import ThorParsedReadback

/- Operand packets for the five closed helper operations. The grammar
   is an Odin []string literal. String fields preserve exact unbounded
   integers and order. The consumer selects the operation from the
   packet, never from a separate opcode or the original source.
   This is a model representation, not a change to the native ABI. -/
namespace ThorParsedPayload
open ThorParsedLibrary (Job Piece Trace Resources invoke runtime)
open ThorParsedHelpers (parse resultOf)
open ThorHelperText (Align Flags)
open ThorInput (Bytes word)
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

deriving instance DecidableEq for Piece
deriving instance DecidableEq for Job

def integer : ThorHelperInteger.Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%"
  | .mod => "%%" | .pow => "**" | .shl => "<<" | .shr => ">>"

def ratio : ThorHelperRatio.Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%"
  | .mod => "%%" | .pow => "**"

theorem integerOp (k) : ThorParsedCompute.integers (integer k) = some k := by cases k <;> rfl
theorem ratioOp (k) : ThorParsedCompute.ratios (ratio k) = some k := by cases k <;> rfl

def side : Align → String
  | .right => "r" | .left => "l" | .center => "c"

def piece : Piece → String
  | .text cs => String.intercalate ":" ("t" :: cs.map (toString ∘ Char.toNat))
  | .decimal n w f => String.intercalate ":" ["d",toString n,toString w,side f.align,
      toString f.fill.toNat,toString f.numericZero,toString f.integerPrecision,toString f.grouping]

def fields : Job → List String
  | .integer op a b => ["integer",integer op,toString a,toString b]
  | .rational op a b => ["rational",ratio op,toString a.num,toString a.den,toString b.num,toString b.den]
  | .text xs => "text" :: xs.map piece
  | .build xs => "build" :: xs.map fun v => (v.map toString).getD "_"
  | .map n xs => "map" :: toString n :: xs.map toString

def emit (j : Job) : Bytes :=
  word ("[]string{\"" ++ String.intercalate "\",\"" (fields j) ++ "\"}")

def bit : String → Option Bool
  | "false" => some false | "true" => some true | _ => none

def character (x : String) : Option Char := do
  let n ← x.toNat?
  let c := Char.ofNat n
  guard (n == c.toNat)
  return c

def readPiece (s : String) : Option Piece := do
  match s.splitOn ":" with
  | "t" :: cs => return .text (← cs.mapM character)
  | ["d",v,w,k,c,z,p,g] =>
    let a ← match k with
      | "r" => some Align.right | "l" => some .left | "c" => some .center | _ => none
    return .decimal (← v.toInt?) (← w.toNat?) ⟨a,← character c,← bit z,← bit p,← bit g⟩
  | _ => none

def fraction (x y : String) : Option Rat := do
  let d ← y.toNat?
  guard (d > 0)
  return Rat.divInt (← x.toInt?) (Int.ofNat d)

def unpack : List String → Option Job
  | ["integer",op,x,y] => do return .integer (← ThorParsedCompute.integers op) (← x.toInt?) (← y.toInt?)
  | ["rational",op,x,y,z,w] => do
    return .rational (← ThorParsedCompute.ratios op) (← fraction x y) (← fraction z w)
  | "text" :: xs => return .text (← xs.mapM readPiece)
  | "build" :: xs => return .build (← xs.mapM fun v => if v == "_" then some none else v.toInt?.map some)
  | "map" :: n :: xs => return .map (← n.toInt?) (← xs.mapM String.toInt?)
  | _ => none

def decode (bs : Bytes) : Option Job := do
  let s ← ThorFrontLex.decode bs
  let j ← unpack (((s.drop 10).dropEnd 2).toString.splitOn "\",\"")
  guard (emit j == bs)
  return j

theorem exactBytes {bs j} (got : decode bs = some j) : emit j = bs := by
  simp only [decode,bind,Option.bind_eq_some_iff] at got
  obtain ⟨_,_,_,_,_,h,e⟩ := got
  cases e
  simpa [guard] using h

def publish (src : Bytes) (i : Nat) : Option Bytes := do
  let j ← parse src i
  let out := emit j
  guard (decide (decode out = some j))
  return out

theorem recovered {src i bs} (ok : publish src i = some bs) :
    ∃ j, parse src i = some j ∧ decode bs = some j ∧ emit j = bs := by
  simp only [publish,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨j,h,_,g,e⟩ := ok
  cases e
  exact ⟨j,h,by simpa [guard] using g,rfl⟩

def execute (r : Resources) (bs : Bytes) (xs : Trace) :=
  if r.word != 4 && r.word != 8 then none else
  (decode bs).map fun j => resultOf r (invoke true runtime r j xs)

theorem contexts {src i bs} (ok : publish src i = some bs) (r xs) :
    execute r bs xs =
      if r.word != 4 && r.word != 8 then none else
      (parse src i).map fun j => resultOf r (invoke false runtime r j xs) := by
  obtain ⟨j,a,b,_⟩ := recovered ok
  simp only [execute,a,b,ThorParsedLibrary.same]

theorem value {src i bs} (ok : publish src i = some bs) (r) :
    execute r bs [] = ThorParsedHelpers.run false r src i := contexts ok r []

end ThorParsedPayload
