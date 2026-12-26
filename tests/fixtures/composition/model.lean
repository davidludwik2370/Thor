import ThorSafety
import ThorNested
import ThorLink
open ThorSemantics ThorFlow ThorLink ThorEval
namespace CompositionTests

def event (n : Nat) (a : α) : Action α := ThorSemantics.bind (mark n) fun _ => done a

def ctx (ready : Bool) : Context where
  heap := ⟨fun _ => 1, fun _ _ => false, fun _ => done (), fun _ _ _ => done ()⟩
  effect := fun _ => mark 5
  int := fun xs => match xs.head? with
    | some "next" => event 2 3
    | some "low" => event 3 1
    | some "high" => event 4 7
    | _ => event 6 9
  test := fun _ => event 1 ready
  init := fun _ => stop .rejected
  post := fun _ => stop .rejected
  label := fun _ => 0
  callback := fun _ => none

def path : Body := .branch (.both (.atom ["ready"]) (.interval 1 2 false "next" "low" "high"))
  (.scoped (.atom ["cleanup"]) (.ret false ["calculate"])) .empty false

-- Independent observations. Equality between two wrong answers is insufficient.
example : path.run (ctx true) 0 true {} =
    (.error (.returned [.num 9]), {trace := [1,2,3,4,6,5]}) := by rfl
example : path.run (ctx false) 0 false {} = (.ok (), {trace := [1]}) := by rfl
example : (Body.scoped (.atom ["cleanup"]) (.panic "stop")).run (ctx true) 0 true {} =
    (.error .trap, {}) := by rfl
example : ((Body.loop "" [] .empty).run (ctx true) 7 true {}).1 = .error .limit := by rfl
example : (dispatch (ctx true) true "missing" "x" {}).1 = .error .trap := by rfl

def testView (moveIt : Bool) : Action Int :=
  ThorSemantics.bind (allocate 1 [3]) fun _ =>
  ThorSemantics.bind (ThorHeap.loan 1 2) fun _ =>
  ThorSemantics.bind (ThorHeap.handoff 1 3) fun _ =>
  ThorSemantics.bind (ThorHeap.grow 3 4 (fun _ => moveIt)) fun _ =>
  ThorSemantics.bind (ThorHeap.view 2) fun v => readAt v (-1)

example : (testView false {}).1 = .ok 3 := by rfl
example : (testView true {}).1 = .error .invalid := by rfl

def moved := (ThorHeap.handoff 1 2 (allocate 1 [3] {}).2).2
example : ThorHeap.cleanupSlot 1 moved = (.ok (),moved) := by rfl
example : (ThorHeap.cleanupSlot 2 (release 2 moved).2).1 = .error .invalid := by rfl

def square : Formula := ⟨"sq","x",.square,true,false,true⟩
def computation : Expr := .call square .explicitRun false (.literal 4)
def cached : Entry := ⟨.normal,computation,64,16⟩
example : reuse .normal computation 64 cached = true := by rfl
example : reuse .normal computation 32 cached = false := by rfl
example : reuse .required computation 64 cached = false := by rfl
example : reuse .normal computation 64 {cached with value := 15} = false := by rfl
example : reuse .normal computation 64 {cached with input := .literal 16} = false := by rfl
example : (Expr.call square .explicitRun false (.literal 46341)).valid .normal = false := by decide +kernel
def site : CallSite :=
  ⟨[⟨4,.alias 3 (.base 1),.param,true⟩,⟨5,.base 2,.base 1,true⟩],
   1,true,fun n => ("test",toString n),none,fun _ => mark 7⟩
def table : Table := fun k ty => if k.2 == "4" && ty == [1,1] then mark 8 else stop .rejected
example : (applySite site table true {}).2.trace = [7,8] := by rfl
example : (applySite {site with argument := some (fun _ => mark 1)} table true {}).2.trace = [1,8] := by rfl
example : (applySite {site with types := site.types ++ site.types} table true {}).1 =
  .error .rejected := by rfl
end CompositionTests

namespace NestedTests
open ThorNested ThorSemantics
def events (yes : Bool) : Env where
  scalar := ⟨32, fun i => CompositionTests.event i [Int.ofNat i],
    fun i => CompositionTests.event i yes, id, fun _ => stop .rejected⟩
  visit := fun _ x => CompositionTests.event (x.toNat+10) (some (x+1))
  base := fun _ => stop .invalid
def body : ThorNested.Expr := .branch 7
  (.collect 0 (.two .array (.leaf 1) (.one (.repeatBytes 2) (.leaf 2))))
  (.atIndex 1 (.leaf 9))
example : target (events true) body {} = (.ok [2,3,3],{trace := [7,1,2,11,12,12]}) := by rw [ThorNested.compose]; rfl
example : target (events false) body {} = (.error .invalid,{trace := [7]}) := by rw [ThorNested.compose]; rfl
example : (target (events true) (.two .pow (.leaf 2) (.leaf 3)) {}).1 = .ok [8] := by rw [ThorNested.compose]; rfl
example : (target (events true) (.two .pow (.leaf 3) (.leaf 2)) {}).1 = .ok [9] := by rw [ThorNested.compose]; rfl
def savedBase (reloc : Bool) : Action Value :=
  ThorSemantics.bind (allocate 0 [2]) fun _ =>
    fetch (capture 0 false) (ThorSemantics.bind (ThorHeap.grow 0 6 (fun _ => reloc)) fun _ => done [-1])
example : (savedBase false {}).1 = .ok [2] := by rfl
example : (savedBase true {}).1 = .error .invalid := by rfl
end NestedTests

namespace ClosedHeapTests
open ThorFlow ThorSafety
def path (src : String) (dispose : Bool) : Body :=
  .owner 0 "a" (.fresh "a" 0 true)
    (.seq (.memory (.append "a" 7))
      (.seq (.memory (.borrow "a" "view"))
        (.seq (.memory (.give "a" "b"))
          (.seq (.memory (.append "b" 8))
            (.seq (.memory (.read src 0)) (if dispose then .memory (.drop "b") else .empty))))))
example : certificate (path "b" true) = true := by decide +kernel
-- One possible growth policy invalidates the borrowed view.
example : certificate (path "view" true) = false := by decide +kernel
example : certificate (path "a" true) = false := by decide +kernel
example : certificate (path "b" false) = false := by decide +kernel
example : certificate (.owner 1 "a" (.fresh "a" 2 false)
  (.memory (.drop "a"))) = false := by decide +kernel
example : certificate (.owner 1 "a" (.fresh "a" 2 false)
  (.memory (.write "a" 2 0))) = false := by decide +kernel
example : certificate (.owner 1 "a" (.fresh "a" 2 false)
  (.memory (.write "a" 1 0))) = true := by decide +kernel
example : certificate (.seq (.memory (.fresh "a" 3 false))
  (.scoped (.memory (.drop "a")) (.memory (.read "a" 2)))) = true := by decide +kernel
example : certificate (.owner 1 "a" (.fresh "a" 5000 false) .empty) = false := by decide +kernel
example : certificate (.atom ["unmodeled"]) = false := by decide +kernel
def cloned (dropFirst releaseCopy : Bool) : Body :=
  .seq (.memory (.fresh "a" 2 false))
    (.seq (.memory (.borrow "a" "view"))
      (.seq (if dropFirst then .memory (.drop "a") else .empty)
        (.seq (.memory (.clone "view" "clone" "copy"))
          (.seq (if dropFirst then .empty else .memory (.drop "a"))
            (.seq (.memory (.read "copy" 1))
                  (if releaseCopy then .memory (.drop "copy") else .empty))))))
example : certificate (cloned false true) = true := by decide +kernel
example : certificate (cloned true true) = false := by decide +kernel
example : certificate (cloned false false) = false := by decide +kernel
example : certificate (.owner 0 "a" (.fresh "a" 2050 false)
  (.owner 1 "copy" (.clone "a" "clone" "copy") .empty)) = false := by decide +kernel
end ClosedHeapTests

namespace ForwardTests
open ThorEval
def twice : Formula := ⟨"twice","n",.leftMul 2,true,false,true⟩
def child := Expr.call twice .optional false (.literal 3)
def parent := Expr.call twice .explicitRun false child
def actual := parent.demanded false true
example : actual.valid .required = true := by decide +kernel
example : actual.emitted .required = 12 := by decide +kernel
example : actual.render true .required ≠ parent.render true .required := by decide +kernel
example : actual.render false .required = parent.render false .required := by decide +kernel
example : (Body.phase "x" false .required parent).linked parent.deps .required [] [] = false := by decide +kernel
example : (Body.phase "x" false .required actual).linked parent.deps .required [] [] = true := by decide +kernel
example : (child.demanded false true).render true .required = ["twice","(","3",")"] := by decide +kernel
example : ((Expr.call {twice with pure:=false} .optional false child).demanded true false).render true .required =
    ["twice","("] ++ ThorEval.witness ["twice","(","3",")"] ++ ["(","6",")",")"] := by decide +kernel
example : ((Expr.call twice .optional true child).demanded true false).valid .required = false := by decide +kernel
def apply : Forward := ⟨"apply","value","Element","callback",true⟩
def input := Expr.forward apply twice 7
example : input.valid .required = true := by decide +kernel
example : input.emitted .required = 14 := by decide +kernel
example : input.deps = [apply.decl,twice.decl] := by rfl
example : (Expr.forward apply twice (2^30)).valid .normal = false := by decide +kernel
example : (Expr.forward apply {twice with barrier := true} 7).valid .normal = false := by decide +kernel
example : reuse .normal input 64 ⟨.normal, input, 64, 14⟩ = true := by decide +kernel
example : reuse .normal input 64 ⟨.normal, input, 64, 13⟩ = false := by decide +kernel
example : reuse .normal input 64 ⟨.normal, .forward apply {twice with fn := "other"} 7, 64, 14⟩
  = false := by decide +kernel
end ForwardTests

namespace RepeatChecks
open ThorText
def env : Environment := ⟨fun _ => [195,169], fun _ => 5⟩
def site : Site := ⟨"a",["text"],["n"],false,128,0,none⟩
example : site.eval env true = some [195,169,195,169,195,169,195,169,195,169] := by decide +kernel
example : site.eval {env with number := fun _ => -1} true = none := by decide +kernel
example : site.eval {env with number := fun _ => 8388609} true = none := by decide +kernel
example : site.eval {env with text := fun _ => [], number := fun _ => 2^127} true = some [] := by decide +kernel
example : {site with digits:=2,literal:=some 4,count:=["4"]}.valid = false := by decide +kernel
example : {site with digits:=3,literal:=some 4,count:=["4"]}.valid = true := by decide +kernel
example : {site with digits:=2}.valid = false := by decide +kernel
def inner : Constant := .repeatOf {site with digits := 2, literal := some 3, count:=["3"]} (.leaf "utf8")
def grouped : Constant := .repeatOf {site with digits := 1,literal := some 1,count := ["1"]}
  (.group (.join inner (.leaf "suffix")))
example : grouped.eval env true = some [195,169,195,169,195,169,195,169] := by decide +kernel
example : (Constant.join inner (.repeatOf site (.leaf "bad"))).eval {env with number:=fun _ => -1} true = none := by decide +kernel
end RepeatChecks
