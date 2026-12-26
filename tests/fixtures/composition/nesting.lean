import ThorCompose

/- Independent observations, including plausible but incorrect translations.
   Do not use the preservation theorem to compute the expected answers. -/
namespace StageEleven
open ThorSemantics ThorCompose

def value (x : α) : Plan α := .shared (done x)
def event (i : Nat) (x : α) : Plan α :=
  .shared (ThorSemantics.bind (mark i) fun _ => done x)

def observe (p : Plan α) (dst := true) :=
  let (result,w) := p.run dst {}
  (result,w.trace)

-- The operands of a range are eager. The nonselected expression is lazy.
def arithmetic (n : Int) : Plan Int :=
  .branch (.range false false (event 0 n) (event 1 2) (event 2 4))
    (.power ⟨7,true⟩ (event 3 3) (event 4 5)) (.shared (stop .trap))
example : observe (arithmetic 3) false = (.ok (-13),[0,1,2,3,4]) := by rfl
example : observe (arithmetic 1) = (.error .trap,[0,1,2]) := by rfl
example : observe (arithmetic 4) false = (.error .trap,[0,1,2]) := by rfl
example : observe (.power ⟨7,true⟩ (value 4) (value (-1))) = (.error .trap,[]) := by rfl

def layout : ThorFields.Layout := [("x",⟨7,true⟩),("y",⟨7,false⟩)]
example : observe (.fields .plus layout (event 1 [127,255]) (event 2 [1,1])) =
    (.ok [-128,0],[1,2]) := by rfl
example : observe (.fields .times layout (value [2]) (value [4,9])) = (.error .rejected,[]) := by rfl
example : ThorExpr.applyOp true 32 (.record false) [[1],[2,3]] {} = (.error .rejected,{}) := by rfl

-- A saved base has both a captured length and an identity. The bound
-- can write an element, rebind the variable, or retire the old allocation.
def during (rebind retire : Bool) : Plan Int :=
  .letIn (.shared (allocate 0 [1,2,3])) fun _ =>
  .letIn (.shared (capture 0 true)) fun v =>
  .index (.slice (.shared (capture 0 false)) (event 1 0)
    (.shared (ThorSemantics.bind (writeAt v 1 42) fun _ =>
      ThorSemantics.bind (if retire then release 0 else done ()) fun _ =>
      ThorSemantics.bind (if rebind then allocate 0 [9] else done ()) fun _ => done (-1))))
    (event 2 (-1))
example : observe (during false false) = (.ok 42,[1,2]) := by rfl
example : observe (during true false) = (.ok 42,[1,2]) := by rfl
example : observe (during true true) = (.error .invalid,[1,2]) := by rfl

def selected (skip : Bool) :=
  switchStore (event 1 10)
    (.chooseArm (event 2 5) (fun i => event i (if i == 3 then 4 else 5))
      [(.lt,3,1),(.ge,4,2),(.eq,5,3)] 4)
    (fun k => if skip then none else some (event (10+k) [8,9]))
    (fun j xs => if j == 10 && xs == [8,9] then event 20 () else .shared (stop .rejected))
example : observe (selected true) = (.ok (),[1,2,3,4]) := by rfl
example : observe (selected false) = (.ok (),[1,2,3,4,12,20]) := by rfl

def pair (s : Status) := event 1 (([10,20,30] : Values),s)
def lazyList (s : Status) :=
  fallback (pair s) [true,false,true] (fun i => event (10+i) i)
example : observe (lazyList (.ok true)) = (.ok [10,30],[1]) := by rfl
example : observe (lazyList (.err none)) = (.ok [10,30],[1]) := by rfl
example : observe (lazyList (.err (some 0))) = (.ok [0,2],[1,10,12]) := by rfl
example : observe (lazyList (.ok false)) = (.ok [0,2],[1,10,12]) := by rfl
def exitPath (panic : Bool) : Plan Unit :=
  .deferDo (.deferDo (.tail (if panic then orPanic (pair (.ok false)) (fun _ => event 2 ())
    else propagate (pair (.ok false)) (fun _ => [.num 0,.bit false]))) (event 3 ())) (event 4 ())
example : observe (exitPath false) = (.error (.returned [.num 0,.bit false]),[1,3,4]) := by rfl
example : observe (exitPath true) = (.error .trap,[1,2]) := by rfl

def named (m : Delivery) : Plan Scalar :=
  .named m 0 .integer (.letIn (.shared (assign 0 .integer (.num 2))) fun _ =>
    .deferDo (.shared (returnSlot m 0 .integer)) (.shared (assign 0 .integer (.num 8))))
example : observe (named .native) = (.ok (.num 2),[]) := by rfl
example : observe (named .promoted) = (.ok (.num 8),[]) := by rfl

-- Narrowing is per visit. A break before the first bad index is legal.
def iterations (early : Bool) : Plan Unit :=
  .each 1 1 (event 1 3) fun i =>
    .deferDo (.repeatWhile 2 2 (event 2 true)
      (.deferDo (.shared (stop (if early && i == 1 then .brk 1 else .cont 1))) (event 3 ()))
      (event 9 ())) (event 4 ())
example : observe (iterations true) = (.ok (),[1,2,3,4,2,3,4]) := by rfl
example : observe (iterations false) = (.error .trap,[1,2,3,4,2,3,4]) := by rfl
example : observe (.repeatWhile 1 1 (event 1 true) (.shared (stop (.cont 1))) (event 2 ())) =
    (.error .limit,[1,2]) := by rfl

deriving instance DecidableEq for Except
def build (ids : List Nat) : Plan Values :=
  .collect (.ordered (fun i => event i i) ids)
    (fun i => event (i.toNat+10) (i != 2)) (fun i => event (i.toNat+20) (i*i))
example : observe (.unpacked 2 (build [1,2,3])) =
    (.ok [1,9],[1,2,3,11,21,12,13,23]) := by decide +kernel
example : observe (.unpacked 1 (build [1,2,3])) =
    (.error .rejected,[1,2,3,11,21,12,13,23]) := by decide +kernel
def testSet (op : ThorSets.Algebra) (ids : List Nat) :=
  Plan.letIn (.combine op (.literal (build ids)) (.literal (value [9,16])))
    (fun ks => value [ks 1,ks 9,ks 16])
-- Compare the success payload and trace by kernel reduction. This avoids
-- repeatedly normalizing the whole World for equality of Except values.
def answer (op : ThorSets.Algebra) (ids : List Nat) :=
  let (r,events) := observe (testSet op ids)
  (r.toOption,events)
example : answer .symmetric [1,1,3] =
    (some [true,false,true],[1,1,3,11,21,11,21,13,23]) := by decide +kernel
example : answer .union [1,1,3] ≠ answer .union [1,3] := by decide +kernel
example : observe (testSet .difference [1,3]) ≠ observe (testSet .intersection [1,3]) := by intro h; cases h
example : ThorSets.lower (.literal [1,1,3]) ≠ .fromValues [1,3] := by decide +kernel
example : ThorControl.lower (.propagate 1) ≠ .guard 1 none := by decide +kernel

-- The admission witness needs the whole closure, even when two formals
-- forward each other. An unrelated mutable binding remains writable.
def access (dst : String) : ThorAccess.Graph :=
  ⟨["arg"],[("a","b"),("b","a"),("arg","a")],[dst]⟩
example : ThorAccess.check (access "other") ["arg","a","b"] = true := by rfl
example : ThorAccess.check (access "b") ["arg"] = false := by rfl
example : ThorAccess.check (access "b") ["arg","a","b"] = false := by rfl

-- A malformed result must never be shortened to the requested columns.
example : observe (fallback (pair (.ok true)) [true,false] (fun i => event i i)) =
    (.error .rejected,[1]) := by rfl
example : observe (propagate (pair (.err none)) (fun _ => [.num 77])) =
    (.ok [10,20,30],[1]) := by rfl

-- A failure after an observable step suppresses later operands. A trap
-- in the innermost cleanup supersedes an already computed return.
def failAfter (n : Nat) : Plan α :=
  .letIn (event n ()) (fun _ => .shared (stop .trap))
example : observe (.ordered (fun i => if i == 2 then failAfter i else event i i) [1,2,3]) =
    (.error .trap,[1,2]) := by rfl
example : observe (.deferDo (.deferDo (.tail (event 1 [7])) (failAfter 2)) (event 3 ())) =
    (.error .trap,[1,2]) := by rfl
example : observe (switchStore (event 1 0) (failAfter 2)
    (fun _ => some (event 3 [8])) (fun _ _ => event 4 ())) =
    (.error .trap,[1,2]) := by rfl
end StageEleven
