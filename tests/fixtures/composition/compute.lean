import ThorPayload
open ThorEval ThorSemantics ThorCompute ThorPayload

-- Intermediate casts are operations. Delaying either until the end
-- changes the result. An out-of-range constant is illegal even at zero.
def byteTy : ThorCompute.Ty := ⟨.w8,false⟩
def shortTy : ThorCompute.Ty := ⟨.w16,true⟩
def narrowFirst := Term.add (.cast shortTy (.mul .arg 2)) 1
def widenFirst := Term.add (.mul (.cast shortTy .arg) 2) 1
example : narrowFirst.read byteTy 200 = 145 := by decide +kernel
example : widenFirst.read byteTy 200 = 401 := by decide +kernel
example : Term.read byteTy 255 (.cast shortTy (.cast ⟨.w8,true⟩ .arg)) = -1 := by decide +kernel
example : ¬ Term.valid byteTy (.mul .arg 256) := by decide +kernel
example : ¬ Code.valid 64 ⟨false,256⟩ (.scalar byteTy .arg) := by decide +kernel
example : unwind false (platform 32) 0 = 0 := by decide +kernel
example : unwind true (platform 32) 0 = 1 := by decide +kernel
example : unwind true (platform 32) 13 = 1932053504 := by decide +kernel
example : unwind true (platform 64) 13 = 6227020800 := by decide +kernel
example : ¬ Code.valid 64 ⟨true,1⟩ (.count true) := by decide +kernel
example : exactHalf false ⟨true,3⟩ 0xbfc00000 := by decide +kernel
example : exactHalf true ⟨false,3⟩ 0x3ff8000000000000 := by decide +kernel
example : ¬ exactHalf true ⟨true,0⟩ 0 := by decide +kernel
example : ¬ exactHalf false ⟨true,1⟩ 0xff800000 := by decide +kernel
example : ¬ exactHalf false ⟨true,1⟩ 0xffc00001 := by decide +kernel
example : ¬ Code.valid 64 ⟨false,16777217⟩ (.scale false) := by decide +kernel

def sq : Formula := ⟨"sq","n",.square,true,false,false⟩
def hidden : Expr := .call {sq with barrier := true} .optional false (.literal 0)
def ordinary : Expr := .call {sq with pure := false} .optional false (.literal 2)
example : phase .normal sq .optional false ordinary = .runtime := by decide +kernel
example : phase .normal sq .explicitRun false ordinary = .execute := by decide +kernel
example : phase .aggressive sq .optional false hidden = .runtime := by decide +kernel
example : phase .aggressive sq .constant false hidden = .reject := by decide +kernel
example : phase .override sq .constant false hidden = .execute := by decide +kernel
example : ¬ Expr.valid .normal (.call {sq with op := .mul (2^31)} .optional false (.literal 0)) := by decide +kernel
example : ¬ Expr.valid .normal (.choice ⟨"C",1,1,1,0,2^31⟩) := by decide +kernel

def k : ThorPayload.Key :=
  ⟨⟨[0,1],[("in",some [2]),("absent",none)],"rev","arm64",["checked"],
    ⟨.normal,.explicitRun,false,true,false,false⟩⟩,"arm64",1,["int"],[none,some []],
    ⟨64,1,[(.pair,⟨false,1⟩),(.count true,⟨false,3⟩)]⟩⟩
def hit : Hit := ⟨k,some [.record 1 1,.integer 6]⟩
example := checked k hit (by decide +kernel)
example := identical k hit (by decide +kernel)
def miss (other : ThorPayload.Key) := !reusable other hit
example : miss {k with schema := 2} := by decide +kernel
example : miss {k with host := "x64"} := by decide +kernel
example : miss {k with args := [some [],none]} := by decide +kernel
example : miss {k with specialization := ["u64"]} := by decide +kernel
example : miss {k with plan := {k.plan with width := 32}} := by decide +kernel
example : miss {k with base := {k.base with dependencies := [("in",some [2]),("absent",some [])]}} := by decide +kernel
example : miss {k with base := {k.base with dependencies := [("in",some [3]),("absent",none)]}} := by decide +kernel
example : miss {k with base := {k.base with sourceBytes := [0]}} := by decide +kernel
example : miss {k with base := {k.base with flags := ["unchecked"]}} := by decide +kernel
example : miss {k with base := {k.base with machine := "x64"}} := by decide +kernel
example : miss {k with base := {k.base with toolchain := "other"}} := by decide +kernel
example : miss {k with base := {k.base with request := {k.base.request with mode := .required}}} := by decide +kernel
example : ¬ reusable k ⟨k,none⟩ := by decide +kernel
example : ¬ reusable k ⟨k,some [.record 1 1]⟩ := by decide +kernel
example : ¬ reusable k ⟨k,some [.record 1 1,.integer 5]⟩ := by decide +kernel
example : ¬ reusable k ⟨k,some [.array [1,1],.integer 6]⟩ := by decide +kernel
