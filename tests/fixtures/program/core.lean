import ThorProgram
open ThorSemantics ThorCore

-- Signed wrapping for later comparisons. A bit pattern alone is insufficient.
example : reprInt ⟨7,true⟩ 128 = -128 := by decide +kernel
example : reprInt ⟨7,true⟩ (-129) = 127 := by decide +kernel
example : reprInt ⟨7,false⟩ (-1) = 255 := by decide +kernel
example : reprInt ⟨63,true⟩ (2^63) = -(2^63) := by decide +kernel
def probeBool (n : Nat) (v : Bool) : Action Bool :=
  ThorSemantics.bind (mark n) fun _ => done v
def zero : World := {}
example : (both (probeBool 1 false) (probeBool 2 true) zero).2.trace = [1] := rfl
example : (either (probeBool 1 false) (probeBool 2 true) zero).2.trace = [1,2] := rfl
example : (check false (probeBool 1 false) zero).2.trace = [] := rfl
example : (check true (probeBool 1 false) zero).1 = .error .trap := rfl
example : (whileLoop 1 (done true) (done ()) (done ()) 4 zero).1 = .error .limit := rfl
example : (whileLoop 1 (done true) (stop (.brk 2)) (mark 1) 4 zero).1 = .error (.brk 2) := rfl
example : (whileLoop 1 (done true) (stop (.cont 1)) (mark 1) 2 zero).2.trace = [1,1] := rfl
example : update [.num 2,.bit true] 1 (.num 0) = none := rfl
example : update [.num 2,.bit true] 1 (.bit false) = some [.num 2,.bit false] := rfl
def live := (allocate 1 [11,22,33,44] zero).2
def borrowed : View := ⟨⟨0,false⟩,1,2,false⟩
example : (nativeRead borrowed (-1) live).1 = .error .trap := rfl
example : (readAt borrowed (-1) live).1 = .ok 33 := rfl
example : (ThorStorage.payload borrowed live).1 = .ok [22,33] := rfl
example : (ThorStorage.payload borrowed (release 1 live).2).1 = .error .invalid := rfl
example : (ThorExpr.applyOp true 64 (.extreme true true) [[0]] zero).1 = .ok [0,1] := rfl
example : (ThorExpr.applyOp false 64 (.extreme true true) [[]] zero).1 = .ok [0,0] := rfl
example : (ThorExpr.applyOp true 64 (.extreme false false) [[]] zero).1 = .error .rejected := rfl
example : (ThorExpr.applyOp true 64 (.extreme false false) [[7]] zero).1 = .ok [7] := rfl
example : (ThorExpr.applyOp true 64 (.pow) [[3],[-1]] zero).1 = .error .trap := rfl

def arg : Action Int := ThorSemantics.bind (mark 2) fun _ => done 3
def body := seq (mark 3) (ret (integer 0))
example : (call 0 arg body zero).2.trace = [2,3] := rfl
example : (call 0 arg body zero).1 = .ok 3 := rfl
example : (call 0 arg body zero).2.vars = [] := rfl
example : (call 0 (stop .trap) body zero).2.trace = [] := rfl
example : (call 0 (done 5) (done ()) zero).1 = .error .rejected := rfl

-- A caller can already have slots 2 and 3. Neither main nor an imported
-- print action can see or delete that frame. Other effects are preserved.
def caller : World := {vars := [(2,.num 99),(3,.num 88)], trace := [5]}
example : (frame (ret (integer 2)) caller).1 = .error .rejected := rfl
example : frame (seq (letInt 2 (done 17)) (seq (mark 7) (stop .trap))) caller =
    (.error .trap, {caller with trace := [5,7]}) := rfl
def classifier : ThorProgram.UnitPlan :=
  ⟨"f", "x", ⟨[⟨.lt,10,1⟩,⟨.lt,20,2⟩],3⟩, 15, some "n", .print⟩
def observe : Int → Cmd := fun n s =>
  if s.vars.isEmpty then mark n.toNat s else stop .rejected s
example : ThorProgram.target classifier .normal true observe caller =
    (.ok (), {caller with trace := [5,2]}) := rfl
example : ThorProgram.source {classifier with out := .assertion "r" 1} true observe caller =
    (.error .trap, caller) := rfl
example : ThorProgram.source {classifier with out := .assertion "r" 1} false observe caller =
    (.ok (), caller) := rfl
