import P3Meaning
import ThorJoinPlan

/- A vertical calibration for ordinary lowering outside the scalar fast
   grammar. The source object is a generated singleton grammar. The Odin
   reading uses mutable slots. Tests compare the two pinned files against
   the checked-out driver. These are examples, never language admission. -/
namespace Production.Pilot
open PartC Eval
open ThorInput (word Bytes)
set_option autoImplicit false

def source := include_str "fixtures/quad.thor"
def forbidden := include_str "fixtures/forbidden.thor"
def generated := include_str "fixtures/quad.odin"

theorem driver :
    (include_str "rust/driver_plan.rs") = ThorJoinPlan.rust ∧
    ThorJoinPlan.routes.lookup "check" = some .native ∧
    ThorJoinPlan.routes.lookup "transpile" = some .transpile := by decide +kernel

def prelude := "package main\n\nquad :: proc(x: int) -> int {\n    a :"
def arithmetic := " 2 * x\n    b : int = a + a\n    "
def tailCode := "return b\n}\n\nmain :: proc() {\n    if quad(3) != 12 { panic(\"quad\") }\n}\n"
def support (tag : String) := "\nimport __thor_" ++ tag ++ "_meta \"base:intrinsics\"\n"
def rewrite (tag : String) (xs : Bytes) :=
  xs.take 51 ++ [61] ++ xs.drop 52 ++ word (support tag)

theorem fullBytes :
    source = prelude ++ ">" ++ arithmetic ++ tailCode ∧
    forbidden = prelude ++ ">" ++ arithmetic ++ "a = b\n    " ++ tailCode ∧
    rewrite "71ed4b08d881" (word source) = word generated ∧
    generated = prelude ++ "=" ++ arithmetic ++ tailCode ++ support "71ed4b08d881" := by
  decide +kernel

def original (a b : Nat) : Site := ("quad.thor", a, b)
def writeError : Cause :=
  ⟨"check","binding-immutable",original 83 84,[original 48 49]⟩

def active (xs : Bytes) : Option (List Cause) :=
  if xs = word (prelude ++ ">" ++ arithmetic ++ tailCode) then some []
  else if xs = word (prelude ++ ">" ++ arithmetic ++ "a = b\n    " ++ tailCode)
  then some [writeError] else none

theorem bothJudgments :
    active (word source) = some [] ∧ active (word forbidden) = some [writeError] ∧
    (word forbidden)[83]? = some 97 ∧ (word forbidden)[48]? = some 97 := by decide +kernel

-- Each application, including overflow, uses the chosen target word size.
def expression {w : Nat} (x : BitVec w) :=
  let a := 2 * x
  let b : BitVec w := a + a
  b

def slots {w : Nat} (x : BitVec w) : Option (BitVec w) := do
  let locals := [("x",x)]
  let locals := ("a",2 * (← locals.lookup "x"))::locals
  let locals := ("b",(← locals.lookup "a") + (← locals.lookup "a"))::locals
  locals.lookup "b"

theorem lookupAgreement {w : Nat} (x : BitVec w) : slots x = some (expression x) := by
  simp [slots,expression]

def encode (x : BitVec 64) : Value :=
  ⟨"int",(List.range 8).map fun i => (x.toNat / 256^i) % 256,[]⟩

def decode (x : Value) : BitVec 64 :=
  BitVec.ofNat 64 (x.bits.foldr (fun b n => b + 256*n) 0)

def name : Callee := (original 14 18,[])
def method (compute : BitVec 64 → Option (BitVec 64)) : Body :=
  fun _ vs => match vs with
    | [x] => match compute (decode x) with
      | some y => .finish (.ret (original 83 91) [encode y])
      | none => trap (original 83 91) "missing local"
    | _ => trap (original 14 18) "arity"

def start : Code :=
  .bind (.dispatch name (original 119 126) [encode 3]) fun vs =>
    if vs = [encode 12] then nop else trap (original 135 148) "quad"

def setup (s : Shared) : Heap :=
  ⟨s,1 + s.objects.foldl (fun n p => max n p.1.generation) 0⟩

def application (compute : BitVec 64 → Option (BitVec 64)) : Program where
  abi := ⟨["main"],[],[("quad","proc",["int"],["int"]),("main","proc",[],[])],[]⟩
  procedures := fun k => if k = name then some (method compute) else none
  enter
    | .start _ s => some ⟨setup s,start⟩
    | .invoke "quad" [x] s =>
      if x.ty = "int" ∧ x.bits.length = 8 ∧ x.references = [] then
        some ⟨setup s,.dispatch name (original 14 18) [x]⟩ else none
    | _ => none
  requiredChoices _ _ := False
  hostEffects h := h = []

def readSource (xs : Bytes) : Reading :=
  match active xs with
  | some [] => .accepts (application (fun x => some (expression x)))
  | some (c::cs) => .rejects c cs
  | none => .outside

def readOutput (tag : String) (xs : Bytes) : Option Program :=
  if xs = word (prelude ++ "=" ++ arithmetic ++ tailCode ++ support tag)
    then some (application slots)
    else none

theorem applicationAgreement :
    readSource (word source) = .accepts (application slots) ∧
    readOutput "71ed4b08d881" (word generated) = some (application slots) := by
  have h : (fun x : BitVec 64 => some (expression x)) = slots :=
    funext fun x => (lookupAgreement x).symm
  simp [readSource,bothJudgments.1,h,readOutput,fullBytes.2.2.2]

theorem rejectsRewrite : readSource (word forbidden) = .rejects writeError [] := by
  simp [readSource,bothJudgments.2.1]

theorem mutation :
    readOutput "71ed4b08d881" ((word generated).set 75 45) = none := by
  unfold readOutput
  have bad : (word generated).set 75 45 ≠
      word (prelude ++ "=" ++ arithmetic ++ tailCode ++ support "71ed4b08d881") := by
    decide +kernel
  simp [bad]

end Production.Pilot
