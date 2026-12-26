import ThorAccounting
import ThorCore

/- Two whole-file grammars with shared lexical bindings. The certificate
   proposes one typed derivation. Lean checks *both* observed token streams
   against its productions. This is translation validation for a closed
   language, not an inference from agreement on individual sites. -/
namespace ThorProgram
open ThorSemantics ThorAccounting ThorCore
open ThorTranslation (Rel holds compareInt comparison)

structure Arm where
  test : Rel
  bound : Int
  value : Int

structure Function where
  arms : List Arm
  fallback : Int

-- The source selects the first matching case, with a mandatory default.
def selectValue (x d : Int) : List Arm → Int
  | [] => d
  | a::as => if holds a.test x a.bound then a.value else selectValue x d as

-- The tagless target uses the saved selector in a private frame. Each
-- successful guard returns immediately. No hidden scratch state escapes.
def dispatch (d : Int) : List Arm → Cmd
  | [] => ret (done d)
  | a::as => choose (compare a.test (integer 1) (done a.bound))
      (ret (done a.value)) (dispatch d as)

theorem dispatch_result (d x : Int) (arms : List Arm) (s : World)
    (saved : integer 1 s = (.ok x,s)) :
    dispatch d arms s = (.error (.returned [.num (selectValue x d arms)]),s) := by
  induction arms with
  | nil => rfl
  | cons a arms ih =>
    simp only [dispatch,choose,ThorCore.compare,ThorSemantics.bind,saved,done,comparison,selectValue]
    split <;> first | rfl | exact ih

def spec (f : Function) : Cmd :=
  ret (ThorSemantics.bind (integer 0) fun x => done (selectValue x f.fallback f.arms))

def emitted (f : Function) : Cmd :=
  scope (seq (letInt 1 (integer 0)) (dispatch f.fallback f.arms)) (done ())

-- Scratch init/context setup/destruction for a scalar-only callee are
-- trusted private effects. They are syntactically mandatory in the grammar.
theorem function_call (f : Function) (arg : Action Int) :
    call 0 arg (emitted f) = call 0 arg (spec f) := by
  funext s
  unfold call
  simp only [ThorSemantics.bind]
  rcases h : arg s with ⟨result,t⟩
  cases result with
  | error => rfl
  | ok x =>
    let entered : World := {t with vars := [(0,.num x)]}
    let saved : World := {t with vars := [(1,.num x),(0,.num x)]}
    have h1 : emitted f entered =
        (.error (.returned [.num (selectValue x f.fallback f.arms)]),saved) := by
      change scope (dispatch f.fallback f.arms) (done ()) saved = _
      rw [scope,dispatch_result _ x _ saved (by rfl)]
      rfl
    dsimp only [entered] at h1
    dsimp only
    rw [h1]
    rfl

inductive Output where
  | assertion (var : String) (expect : Int)
  | print

structure UnitPlan where
  name : String
  param : String
  fn : Function
  argument : Int
  localName : Option String
  out : Output

def folded (p : UnitPlan) (m : Mode) : Bool :=
  p.localName.isNone && selectPhase ⟨m,.optional,true,true,false,false⟩ == .execute

def invoke (p : UnitPlan) (arg : Action Int) := call 0 arg (spec p.fn)

def targetCall (p : UnitPlan) (m : Mode) (arg : Action Int) :=
  if folded p m then done (selectValue p.argument p.fn.fallback p.fn.arms)
  else call 0 arg (emitted p.fn)

def argument (p : UnitPlan) : Action Int :=
  match p.localName with
  | none => done p.argument
  | some _ => integer 2

theorem call_agrees (p : UnitPlan) (m : Mode) :
    targetCall p m (argument p) = invoke p (argument p) := by
  unfold targetCall invoke
  split
  · rename_i fold
    cases h : p.localName with
    | none =>
      simp only [argument,h]
      funext s
      rfl
    | some a => simp [folded,h] at fold
  · exact function_call _ _

-- A print is a trusted observable call, universally quantified below. The
-- assertion condition is read-only and is skipped in an assertion-free build.
def entry (p : UnitPlan) (enabled : Bool) (print : Int → Cmd) (op : Action Int) : Cmd :=
  let start := if p.localName.isSome then letInt 2 (done p.argument) else done ()
  frame (seq start (match p.out with
    | .print => ThorSemantics.bind op (fun n => frame (print n))
    | .assertion _ n => seq (letInt 3 op) (check enabled (compare .eq (integer 3) (done n)))))

def source (p : UnitPlan) (enabled : Bool) (print : Int → Cmd) :=
  entry p enabled print (invoke p (argument p))

def target (p : UnitPlan) (m : Mode) (enabled : Bool) (print : Int → Cmd) :=
  entry p enabled print (targetCall p m (argument p))

theorem program (p : UnitPlan) (m : Mode) (enabled : Bool) (print : Int → Cmd) :
    target p m enabled print = source p enabled print := by
  rw [target,source,call_agrees]

-- Non-vacuity. Even identical failed lookups must not prove this program.
theorem assertion_result (p : UnitPlan) (name : String) (expected : Int)
    (form : p.out = .assertion name expected) (enabled : Bool) (print : Int → Cmd)
    (s : World) :
    source p enabled print s =
      ((if enabled && selectValue p.argument p.fn.fallback p.fn.arms != expected
      then .error .trap else .ok ()),s) := by
  unfold source entry
  rw [form]
  simp only [argument]
  cases p.localName <;> cases enabled <;>
    simp [frame,seq,letInt,invoke,call,spec,ret,check,choose,ThorCore.compare,compareInt,integer,
      ThorSemantics.bind,load,assign,Scalar.ty,done,stop] <;> split <;> constructor <;> rfl

theorem printed (p : UnitPlan) (form : p.out = .print) (enabled : Bool) (print : Int → Cmd)
    (s : World) :
    source p enabled print s =
      frame (print (selectValue p.argument p.fn.fallback p.fn.arms)) s := by
  unfold source entry
  rw [form]
  simp only [argument]
  cases p.localName <;> rfl

/- Concrete syntax. Only lexical normalization and the closed validator
   library are outside Lean. The witness cannot insert arbitrary tokens.
   In particular all the occurrences of a binder share one spelling. -/

def idOk (s : String) :=
  let first := fun c : Char => c.isAlpha || c == '_'
  match s.toList with
  | [] => false
  | c::cs => first c && cs.all (fun ch => first ch || ch.isDigit) &&
      !(s.startsWith "__") &&
      !["_","main","fmt","assert","int","type_of","context","fn","proc","return",
        "true","false","case","switch","defer","import","package","typeid"].contains s

def names (p : UnitPlan) : List String :=
  [p.name,p.param] ++ p.localName.toList ++
    match p.out with | .assertion x _ => [x] | .print => []

-- All constants here fit even a 32-bit signed int. Test typing, target
-- legality and the reserved-word check are also required by thor check.
def small (x : Int) : Bool := x.natAbs < 2147483648

def Valid (p : UnitPlan) : Prop :=
  (names p).Nodup ∧ (names p).all idOk ∧ p.fn.arms ≠ [] ∧
  small p.argument ∧ small p.fn.fallback ∧
  p.fn.arms.all (fun a => decide (a.test ≠ .eq ∧ small a.bound ∧ small a.value)) ∧
  (match p.out with | .print => True | .assertion _ n => small n)

deriving instance DecidableEq for Arm
instance (p : UnitPlan) : Decidable (Valid p) := by
  unfold Valid; cases p.out <;> infer_instance

def number (x : Int) : List String :=
  if x < 0 then ["-",toString x.natAbs] else [toString x.natAbs]

def symbol : Rel → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .ne => "!=" | .eq => "=="

def prefixParts (p : UnitPlan) : Ledger :=
  [⟨.inherited,"package",["package","main",";"]⟩] ++
  match p.out with
  | .print => [⟨.trusted,"fmt-import",["import","\"core:fmt\"",";"]⟩]
  | _ => []

def signature (p : UnitPlan) (native : Bool) : Part :=
  ⟨.rewrite,"function",[p.name,"::",if native then "proc" else "fn","(",p.param,":","int",")","->","int","{"]⟩

def actual (p : UnitPlan) : List String :=
  [p.name,"("] ++ (match p.localName with
    | none => number p.argument | some x => [x]) ++ [")"]

def mainParts (p : UnitPlan) (fold : Bool) : Ledger :=
  let op := if fold then
      [Part.mk .generated "type-witness" (["__meta",".","type_proc_return_type","(","type_of","(",
        "__meta",".","procedure_of","("] ++ actual p ++ [")",")",",","0",")"]),
       ⟨.rewrite,"folded-call", ["("] ++ number (selectValue p.argument p.fn.fallback p.fn.arms) ++ [")"]⟩]
    else [Part.mk .inherited "call" (actual p)]
  [⟨.inherited,"entry",["main","::","proc","(",")","{"]⟩] ++
  (match p.localName with
   | some x => [⟨.inherited,"bind-input",[x,":="] ++ number p.argument ++ [";"]⟩]
   | none => []) ++
  (match p.out with
   | .print => [⟨.trusted,"print",["fmt",".","println","("]⟩] ++ op ++ [⟨.inherited,"argument-end",[")",";"]⟩]
   | .assertion x n => [⟨.inherited,"bind-result",[x,":="]⟩] ++ op ++
      [⟨.inherited,"assert",[";","assert","(",x,"=="] ++ number n ++ [")",";"]⟩]) ++
  [⟨.inherited,"entry-end",["}",";"]⟩]

def thor (p : UnitPlan) : Ledger :=
  prefixParts p ++ [signature p false, ⟨.rewrite,"selector",["switch",p.param,"{"]⟩] ++
  p.fn.arms.map (fun a => ⟨.rewrite,"case",["case",symbol a.test] ++ number a.bound ++
    [":"] ++ number a.value ++ [";"]⟩) ++
  [⟨.rewrite,"default",["case",":"] ++ number p.fn.fallback ++ [";"]⟩,
   ⟨.rewrite,"implicit-return",["}",";","}",";"]⟩] ++ mainParts p false

structure Locations where
  procStart : Nat
  switchStart : Nat
  switchEnd : Nat

def validator := "__pure_validate_4f53cda18c2baa0c"

def checks (p : UnitPlan) : Ledger :=
  let i := match p.out with | .print => 4 | _ => 3
  let label := fun (j : Nat) =>
    "\" [__pure_type_site_" ++ toString i ++ "_" ++ toString (i+j) ++ "]\""
  [⟨.generated,"check-param",[validator,"(","type_of","(",p.param,")",",","false",",","true",",",
    "false",",","0",",",label 5,")",";"]⟩,
   ⟨.generated,"check-result",[validator,"(","int",",","true",",","true",",","false",",",
    "0",",",label 8,")",";"]⟩]

def scratch (loc : Locations) : Ledger :=
  let x := "__pure_scratch_" ++ toString loc.procStart
  [⟨.generated,"scratch",[x,":","__pure",".","Scratch",";"]⟩,
   ⟨.trusted,"initialize",["__pure",".","scratch_init","(","&",x,")",";"]⟩,
   ⟨.trusted,"cleanup",["defer","__pure",".","scratch_destroy","(","&",x,")",";"]⟩,
   ⟨.trusted,"allocator",["context",".","allocator","=","__pure",".","scratch_allocator","(","&",x,")",";"]⟩,
   ⟨.generated,"temporary-allocator",["context",".","temp_allocator","=","context",".","allocator",";"]⟩]

def odin (p : UnitPlan) (m : Mode) (loc : Locations) : Ledger :=
  let name := "__switch_" ++ toString loc.switchStart ++ "_" ++ toString loc.switchEnd
  let saved := "__owned_switch_selector_1"
  prefixParts p ++ [signature p true] ++ checks p ++ scratch loc ++
  [⟨.generated,"helper",[name,"::","proc","\"odin\"","(","__capture_0",":","$","__Capture_0",",",
     "$","__Result_0",":","typeid",")","->","(","__Result_0",")","{"]⟩,
   ⟨.rewrite,"selector",[saved,":=","(","__capture_0",")",";"]⟩,
   ⟨.generated,"unreachable-check",["if","false","{","switch",saved,"{","case",":","}","}",";"]⟩,
   ⟨.rewrite,"dispatch",["switch","{"]⟩] ++
  p.fn.arms.map (fun a => ⟨.rewrite,"case",["case","(","(",saved,")",symbol a.test,"("] ++
    number a.bound ++ [")",")",":","return"] ++ number a.value ++ [";"]⟩) ++
  [⟨.rewrite,"default",["case",":","return"] ++ number p.fn.fallback ++ [";"]⟩,
   ⟨.generated,"helper-end",["}",";","}",";"]⟩,
   ⟨.rewrite,"implicit-return",["return",name,"(",p.param,",","int",")",";","}",";"]⟩] ++
   mainParts p (folded p m) ++
  [⟨.trusted,"type-library",["<pure-library>",";"]⟩,
   ⟨.trusted,"metadata",["import","__meta","\"base:intrinsics\"",";"]⟩,
   ⟨.trusted,"builtin",["import","__builtin","\"base:builtin\"",";"]⟩,
   ⟨.trusted,"pure",["import","__pure","\"__thor_runtime:pure\"",";"]⟩]

def Accepted (src out : List String) (p : UnitPlan) (m : Mode) (loc : Locations) :=
  Valid p ∧ Covers src (thor p) ∧ Covers out (odin p m loc)

instance (s t p m l) : Decidable (Accepted s t p m l) := by unfold Accepted; infer_instance

-- Existential witnesses are typed derivations for these two concrete files,
-- not two independent guesses about which operations are observable.
def Verified (src out : List String) (m : Mode) : Prop :=
  ∃ p loc, Accepted src out p m loc ∧
    (∀ arg, call 0 arg (emitted p.fn) = call 0 arg (spec p.fn)) ∧
    (∀ enabled print s, target p m enabled print s = source p enabled print s) ∧
    (∀ enabled print s, (target p m enabled print s).2.vars = s.vars) ∧
    (∀ enabled print s, target p m enabled print s =
      match p.out with
      | .assertion _ n =>
        ((if enabled && selectValue p.argument p.fn.fallback p.fn.arms != n
          then .error .trap else .ok ()), s)
      | .print => frame (print (selectValue p.argument p.fn.fallback p.fn.arms)) s)

theorem certify {src out : List String} {m : Mode} (p : UnitPlan) (loc : Locations)
    (h : Accepted src out p m loc) : Verified src out m := by
  refine ⟨p,loc,h,function_call p.fn,fun on pr s => congrFun (program p m on pr) s,
    fun _ _ s => frame_preserves _ s,?_⟩
  intro enabled print s
  rw [program]
  cases form : p.out with
  | assertion x n => exact assertion_result p x n form enabled print s
  | print => exact printed p form enabled print s

end ThorProgram
