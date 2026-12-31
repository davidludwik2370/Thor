import ThorHeap

/- Closed evaluation plans. Each dependency is a complete source declaration
   which must be present verbatim in the checked lexical unit. No result is
   accepted from a cache, compiler description or helper by itself. -/
namespace ThorEval
open ThorAccounting ThorSemantics
abbrev Words := List String

inductive Calc where
  | add (n : Nat) | mul (n : Nat) | leftAdd (n : Nat) | leftMul (n : Nat) | square | genericSquare (binder : String)
  deriving DecidableEq

structure Formula where
  fn : String
  x : String
  op : Calc
  pure : Bool
  barrier : Bool
  implicitRet : Bool
  deriving DecidableEq

def Formula.expr (f : Formula) (dst : Bool) : Words :=
  let rhs := match f.op with
    | .add n => [f.x,"+",toString n]
    | .mul n => [f.x,"*",toString n]
    | .leftAdd n => [toString n,"+",f.x]
    | .leftMul n => [toString n,"*",f.x]
    | .square | .genericSquare _ => [f.x,"*",f.x]
  (if f.implicitRet && !dst then [] else ["return"]) ++
  (if f.barrier then (if dst then [] else ["#","runtime"]) ++ ["("] ++ rhs ++ [")"] else rhs) ++ [";"]

def Formula.decl (f : Formula) : Words :=
  let signature := match f.op with
    | .genericSquare ty => ["$",ty,")","->",ty]
    | _ => ["int",")","->","int"]
  [f.fn,"::",if f.pure then "fn" else "proc","(",f.x,":"] ++ signature ++ ["{"] ++
    f.expr false ++ ["}",";"]

def Formula.eval (f : Formula) (x : Nat) := match f.op with
  | .add n => x + n
  | .mul n => x * n
  | .leftAdd n => n + x
  | .leftMul n => n * x
  | .square | .genericSquare _ => x * x

structure Choice where
  name : String
  site : Nat
  value : Nat
  pattern : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq

def Choice.input (c : Choice) : ThorPhase.Input := .branch c.value c.pattern c.yes c.no
def Choice.helper (c : Choice) := "__validate_switch_" ++ toString c.site
def Choice.render (c : Choice) (dst : Bool) : Words :=
  let x := toString c.value
  let p := toString c.pattern
  let y := toString c.yes
  let n := toString c.no
  [c.name,"::"] ++
  if dst then ["(","(",y,"when","(","true","when","(","(","(",x,")","==","(",p,")",")",")","else",
      "false",")","else",n,")","when","(","type_of","(",c.helper,"(",x,")",")","==","bool",")","else",
      "__expression_error_"++toString c.site++"_0_end",")",";"]
  else ["#","switch",x,"{","case",p,":",y,";","case",":",n,";","}",";"]

def Choice.support (c : Choice) : Ledger :=
  [⟨.generated,"choice-validator",["@","(","private","=","\"file\"",")",";",c.helper,"::","proc",
   "\"contextless\"","(","$","__selector",":","$","__Selector",")","->","bool","{",
   "switch","__selector","{","case",toString c.pattern,":","case",":","}",";",
   "return","true",";","}",";"]⟩]

def witness (call : Words) : Words :=
  ["__meta",".","type_proc_return_type","(","type_of","(","__meta",".","procedure_of","("] ++
    call ++ [")",")",",","0",")"]

-- A checked generic forwarding definition. The generated instance guard
-- admits exactly int. Source dependency matching includes both binders and
-- the actual callback, not just its result or display name.
structure Forward where
  name : String
  arg : String
  ty : String
  cb : String
  implicitRet : Bool
  deriving DecidableEq

def Forward.args (f : Forward) (dst : Bool) : Words :=
  [f.arg,":","$",f.ty,",",f.cb,":",if dst then "proc" else "fn","(",f.ty,")","->",f.ty]

def Forward.body (f : Forward) : Words :=
  (if f.implicitRet then [] else ["return"]) ++ [f.cb,"(",f.arg,")",";"]

def Forward.decl (f : Forward) : Words :=
  [f.name,"::","fn","("] ++ f.args false ++ [")","->",f.ty,"{"] ++ f.body ++ ["}",";"]


-- Multiple interactions with one generic can generate the same guard
-- several times. Each disjunct must name the same type and comparison.
def guardCases (ty : String) (extra : Nat) : Words :=
  let entry := ["(","(",ty,"==","int",")",")"]
  entry ++ (List.replicate extra ("||" :: entry)).flatten

def guardWords (ty : String) (site off extra : Nat) (head : Words) : Words :=
  ["__pure_" ++ toString off ++ "_allocator",":=","context",".","allocator",";",
    "when","!","("] ++ head ++ guardCases ty extra ++ [")","{","#","panic","(",
   "\"__fn_safety_instance_" ++ toString site ++ "_end\"",")",";","}",";"]

theorem repeated_test (v : Bool) (n : Nat) :
    (v :: List.replicate n v).any id = v := by
  induction n <;> cases v <;> simp_all [List.replicate_succ]

structure GenericScalar where
  squares : Bool
  fn : String
  arg : String
  ty : String
  implicitRet : Bool
  label : String
  off : Nat
  site : Nat
  extra : Nat

def scalarTest (ty : Words) : Words :=
  let test := fun k => ["__meta",".",k,"("] ++ ty ++ [")"]
  ["("] ++ test "type_is_numeric" ++ ["||"] ++ test "type_is_boolean" ++
  ["||"] ++ test "type_is_enum" ++ ["||"] ++ test "type_is_bit_set" ++ [")"]

def GenericScalar.guard (f : GenericScalar) : Words :=
  guardWords f.ty f.site f.off f.extra (if !f.squares then
    ["("] ++ scalarTest [f.ty] ++ [")","||"] else ["("] ++ scalarTest [f.ty] ++ ["&&"] ++
    scalarTest ["type_of","(",f.arg,")"] ++ [")","||"])

def GenericScalar.emitted (f : GenericScalar) : Words :=
  let stem := "__pure_" ++ toString f.off ++ "_"
  let body := stem ++ "body"
  let slot := stem ++ "slot_0"
  let result := stem ++ "result_0"
  let alloc := stem ++ "allocator"
  let v := slot ++ "_value"
  let ty := ["type_of","(","__default_value","(",f.arg,")",")"]
  [body,"::","proc","(",slot,":","^","$",slot++"_T",",",stem++"procedure",":",
    "string",",",alloc,":","$",alloc++"_T",",",f.arg,":","$",f.ty,")","->","(",result,":",f.ty,")",
    "{","defer","{",slot,"^","=","__pure",".","promote","(",result,",",alloc,")",";","}",";",
    "{",result,"="] ++ (if !f.squares then [f.arg] else ["(","__struct_generic_mul","(",f.arg,",",f.arg,",",f.label,")","when",
    "__meta",".","type_is_struct","("] ++ ty ++ [")","&&","!","(","__meta",".","type_is_map","(",
    "__meta",".","type_field_type","("] ++ ty ++ [",","\"table\"",")",")","when","__meta",".",
    "type_has_field","("] ++ ty ++ [",","\"table\"",")","else","false",")","else",f.arg,"*",f.arg,
    ")"]) ++ [";","return","transmute","(","type_of","(",result,")",")",result,";","}",";","}",";",
    v,":",f.ty,";",body,"(","&",v,",","#","procedure",",",alloc,",",f.arg,")",";","return",v,";"]

def GenericScalar.body (f : GenericScalar) :=
  (if f.implicitRet then [] else ["return"]) ++ (if f.squares then [f.arg,"*",f.arg,";"] else [f.arg,";"])

-- This projection is permitted only for the scalar path. No step of
-- the unevaluated aggregate branch contributes an effect or a result.
def mulPath (isStruct isSet : Bool) (aggregate scalar : α) : α :=
  if isStruct && !isSet then aggregate else scalar

theorem int_path (isSet : Bool) (aggregate scalar : α) :
    mulPath false isSet aggregate scalar = scalar := by simp [mulPath]

def Forward.emitted (f : Forward) (off : Nat) : Words :=
  let stem := "__pure_" ++ toString off ++ "_"
  let body := stem ++ "body"
  let slot := stem ++ "slot_0"
  let result := stem ++ "result_0"
  let alloc := stem ++ "allocator"
  let v := slot ++ "_value"
  [body,"::","proc","(",slot,":","^","$",slot++"_T",",",stem++"procedure",":",
    "string",",",alloc,":","$",alloc++"_T",","] ++ f.args true ++
    [")","->","(",result,":",f.ty,")","{","defer","{",slot,"^","=","__pure",".","promote",
     "(",result,",",alloc,")",";","}",";","{",result,"=","__pure",".","checked_callback",
     "(",f.cb,")","(",f.arg,")",";","return","transmute","(","type_of","(",result,")",")",
     result,";","}",";","}",";",v,":",f.ty,";",body,"(","&",v,",","#","procedure",",",
     alloc,",",f.arg,",",f.cb,")",";","return",v,";"]

-- Recompute the output with the specialization, independently of any
-- reported literal. No wrap is permitted at the input or result boundary.
def nativeCalc (f : Formula) (n : Nat) := match f.op with
  | .add k | .leftAdd k => k + n
  | .mul k | .leftMul k => k * n
  | .square | .genericSquare _ => n ^ 2

theorem specialize (f : Formula) (x : Nat) : nativeCalc f x = f.eval x := by
  unfold nativeCalc Formula.eval
  cases f.op <;> simp [Nat.mul_comm,Nat.add_comm,Nat.pow_two]

inductive Expr where
  | forward (a : Forward) (f : Formula) (x : Nat)
  | literal (x : Nat)
  | choice (c : Choice)
  | call (f : Formula) (d : Demand) (barrier : Bool) (arg : Expr)
  deriving DecidableEq

def Expr.value : Expr → Nat
  | .forward _ f x => f.eval x
  | .literal n => n
  | .choice c => ThorPhase.eval c.input
  | .call f _ _ x => f.eval x.value

def request (m : Mode) (f : Formula) (d : Demand) (blocked : Bool) : Request :=
  ⟨m,d,f.pure,true,blocked || f.barrier,false⟩

-- A known input is stronger than a syntactically closed expression.
-- In normal mode an ordinary proc is available inside explicit #run,
-- but its residual call cannot supply an optional surrounding fn.
def Expr.available (m : Mode) (forced : Bool) : Expr → Bool
  | .call f d b a =>
    let force := forced || d == .explicitRun
    (!(b || f.barrier) || m == .override) &&
    (force || f.pure || m == .aggressive || m == .override) && a.available m force
  | .forward _ f _ => !f.barrier
  | _ => true

def phase (m : Mode) (f : Formula) (d : Demand) (b : Bool) (x : Expr) (forced : Bool := false) : Phase :=
  selectPhase { request m f d b with eligible := x.available m (forced || d == .explicitRun) }

theorem supplied (m : Mode) (f : Formula) (d : Demand) (b : Bool) (x : Expr)
    (h : phase m f d b x = .execute) :
    x.available m (d == .explicitRun) ∧ ((b || f.barrier) → m = .override) :=
  phase_guard _ h

theorem blocked_optional (m : Mode) (f : Formula) (b : Bool) (x : Expr)
    (h : x.available m false = false) : phase m f .optional b x = .runtime := by
  simp [phase,selectPhase,request,show (Demand.optional == Demand.explicitRun) = false from rfl,h]

def Formula.portable : Formula → Bool
  | ⟨_,_,.add n,_,_,_⟩ | ⟨_,_,.mul n,_,_,_⟩
  | ⟨_,_,.leftAdd n,_,_,_⟩ | ⟨_,_,.leftMul n,_,_,_⟩ => n < 2^31
  | _ => true

def Expr.validIn (m : Mode) (forced : Bool) : Expr → Bool
  | .forward _ f x => f.portable && f.pure && !f.barrier && x < 2^31 && f.eval x < 2^31 &&
      selectPhase (request m f .explicitRun false) == .execute
  | .literal n => n < 2^31
  | .choice c => [c.value,c.pattern,c.yes,c.no].all (· < 2^31) && ThorPhase.eval c.input < 2^31
  | .call f d b x => x.validIn m (forced || d == .explicitRun) && f.eval x.value < 2^31 &&
      (f.portable && !(b && d == .explicitRun) && phase m f d b x forced != .reject)

def Expr.valid (m : Mode) (x : Expr) := x.validIn m false

def Expr.deps : Expr → List Words
  | .forward a f _ => [a.decl,f.decl]
  | .literal _ => []
  | .choice c => [c.render false]
  | .call f _ _ a => f.decl :: a.deps

def Expr.emittedIn (m : Mode) (forced : Bool) : Expr → Nat
  | .forward _ f x => nativeCalc f x
  | .literal x => x
  | .choice c => ThorPhase.emitted c.input
  | .call f d b a =>
    match phase m f d b a forced with
    | .runtime => f.eval (a.emittedIn m (forced || d == .explicitRun))
    | .execute => f.eval a.value
    | .reject => 0

def Expr.emitted (m : Mode) (x : Expr) := x.emittedIn m false

theorem evaluateIn (m : Mode) (x : Expr) (forced : Bool) (ok : x.validIn m forced) :
    x.emittedIn m forced = x.value := by
  induction x generalizing forced with
  | forward a f x => exact specialize f x
  | literal => rfl
  | choice => exact ThorPhase.choice _
  | call f d b a ih =>
    simp only [Expr.validIn,Bool.and_eq_true] at ok
    simp only [Expr.emittedIn,Expr.value,ih _ ok.1.1]
    split <;> simp_all

theorem evaluate (m : Mode) (x : Expr) (ok : x.valid m) : x.emitted m = x.value :=
  evaluateIn m x false ok

-- Closed integer work is admitted only inside the common signed range.
-- Check each intermediate, including hidden calls folded into its parent.
def Expr.fitsMachine (hi : Nat) : Expr → Prop
  | .forward _ f x => ThorCore.reprInt ⟨hi,true⟩ x = (x:Int) ∧
    ThorCore.reprInt ⟨hi,true⟩ (f.eval x) = (f.eval x : Int)
  | .call f _ _ x =>
    ThorCore.reprInt ⟨hi,true⟩ (f.eval x.value) = (f.eval x.value : Int) ∧ x.fitsMachine hi
  | e => ThorCore.reprInt ⟨hi,true⟩ e.value = (e.value : Int)

theorem portableIn (m : Mode) (x : Expr) (forced : Bool) (ok : x.validIn m forced) (hi : Nat) (width : 31 ≤ hi) :
    x.fitsMachine hi := by
  have repr (n : Nat) (small : n < 2^31) : ThorCore.reprInt ⟨hi,true⟩ n = (n : Int) := by
    have bound : (n:Int) < 2^hi := by
      exact_mod_cast Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) width)
    have upper : (n:Int) < 2^(hi+1) := by rw [Int.pow_succ]; omega
    simp [ThorCore.reprInt,ThorExpr.bits,Int.emod_eq_of_lt (Int.natCast_nonneg _) upper,
      show ¬(n:Int) ≥ 2^hi by omega]
  induction x generalizing forced with
  | forward a f x =>
    simp only [Expr.validIn, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨repr _ ok.1.1.2,repr _ ok.1.2⟩
  | literal n => exact repr n (of_decide_eq_true ok)
  | choice c =>
    simp only [Expr.validIn, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact repr _ ok.2
  | call f d b x ih =>
    simp only [Expr.validIn, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨repr _ ok.1.2, ih _ ok.1.1⟩

theorem portable (m : Mode) (x : Expr) (ok : x.valid m) (hi : Nat) (width : 31 ≤ hi) :
    x.fitsMachine hi := portableIn m x false ok hi width

def Expr.renderIn (dst : Bool) (m : Mode) (forced : Bool) : Expr → Words
  | .forward a f x =>
    let call := [a.name,"(",toString x,",",f.fn,")"]
    if dst then witness call ++ ["(",toString (nativeCalc f x),")"] else ["#","run"] ++ call
  | .literal n => [toString n]
  | .choice c => [c.name]
  | .call f d b a =>
    -- A prefix suppresses optional folds throughout its operand. A
    -- barrier in the callee body leaves independent arguments alone.
    let sub := if dst && b && m != .override then Mode.required else m
    let call := [f.fn,"("] ++ a.renderIn dst sub (forced || d == .explicitRun) ++ [")"]
    if dst then
      if phase m f d b a forced == .execute then
        witness call ++ ["(",toString (f.eval a.value),")"]
      else call
    else (if d == .explicitRun then ["#","run"] else if b then ["#","runtime"] else []) ++ call

def Expr.render (dst : Bool) (m : Mode) (x : Expr) := x.renderIn dst m false

-- Demand is determined by the enclosing expression. In a required
-- computation a nested fn needs a constant witness, even in required-only
-- mode. An ordinary proc argument can remain inside the unevaluated type
-- expression. Its own fn arguments are still in the required computation.
def Expr.demanded (required top : Bool) : Expr → Expr
  | .call f d b a =>
    let explicit := d == .explicitRun
    let demand := if explicit then Demand.explicitRun
                  else if required && (top || f.pure) then .constant else .optional
    .call f demand b (a.demanded (required || explicit) false)
  | x => x

theorem demandIn (forced : Bool) (x : Expr) (m : Mode) (required top : Bool) :
    let y := x.demanded required top
    y.value = x.value ∧ y.deps = x.deps ∧ y.renderIn false m forced = x.renderIn false m forced := by
  induction x generalizing forced required top with
  | call f d b a ih =>
    have ⟨hv,hd,hr⟩ := ih (forced || d == .explicitRun) (required || d == .explicitRun) false
    simp only [Expr.demanded,Expr.value,Expr.deps,Expr.renderIn,hv,hd,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    cases d <;> cases required <;> cases top <;> cases f.pure <;> simp at hr ⊢ <;> exact hr
  | _ => exact ⟨rfl,rfl,rfl⟩

theorem demand_identity (x : Expr) (m : Mode) (required top : Bool) :
    let y := x.demanded required top
    y.value = x.value ∧ y.deps = x.deps ∧ y.render false m = x.render false m :=
  demandIn false x m required top

-- A warm result must agree with the independent derivation even on a key
-- hit. This is a validation policy, not a proof of the host cache code.
structure Entry where
  mode : Mode
  input : Expr
  width : Nat
  value : Nat

def reuse (m : Mode) (x : Expr) (width : Nat) (hit : Entry) :=
  width ≥ 32 && hit.mode == m && hit.width == width && hit.input == x && x.valid m && hit.value == x.value

theorem warm (m : Mode) (x : Expr) (width : Nat) (hit : Entry)
    (ok : reuse m x width hit) : hit.value = x.emitted m ∧ hit.input = x ∧ hit.width = width := by
  simp [reuse] at ok
  rw [evaluate m x ok.1.2]
  exact ⟨ok.2,ok.1.1.2,ok.1.1.1.2⟩

-- A row constructor is admitted only with all consecutive stores in order.
structure Row where
  fn : String
  x : String
  y : String
  offsets : List Nat
  deriving DecidableEq

def Row.decl (r : Row) : Words :=
  [r.fn,"::","proc","(",r.x,":","int",")","->","[","]","int","{",r.y,":=",
   "make","(","[","]","int",",",toString r.offsets.length,")",";"] ++
   r.offsets.zipIdx.flatMap (fun (v,i) => [r.y,"[",toString i,"]","=",r.x] ++
     (if v = 0 then [] else ["+",toString v]) ++ [";"]) ++ ["return",r.y,";","}",";"]

structure Reconstruction where
  row : Row
  n : Nat
  dst : String
  start : Nat
  finish : Nat
  suffix : String

def Reconstruction.helper (c : Reconstruction) :=
  "__run_value_" ++ c.suffix ++ "_" ++ toString c.start ++ "_" ++ toString c.finish

def Reconstruction.support (c : Reconstruction) : Ledger :=
  let block := "__materialized_" ++ toString c.start ++ "_1"
  [⟨.generated,"materialize", [c.helper,"::","proc","\"odin\"","(","$","__Result",":","typeid",")",
    "->","__Result","{",block,":=","__pure",".","allocate_slice","(","__Result",",",
    toString c.row.offsets.length,",","true",")",";"] ++
    c.row.offsets.zipIdx.flatMap (fun (v,i) => [block,"[",toString i,"]","=","__meta",".",
      "type_elem_type","(","__Result",")","(",toString (c.n+v),")",";"]) ++
    ["return",block,";","}",";"]⟩]

def Reconstruction.tokens (c : Reconstruction) (dst : Bool) : Words :=
  let call := [c.row.fn,"(",toString c.n,")"]
  [c.dst,":="] ++ (if dst then [c.helper,"("] ++ witness call ++ [")"]
    else ["#","run"] ++ call) ++ [";"]

def Reconstruction.run (c : Reconstruction) (dst : Bool) (y : Nat) : Cmd :=
  if dst then allocate y (c.row.offsets.map (c.n+·) |>.map Int.ofNat)
  else allocate y (c.row.offsets.map (fun k : Nat => (c.n:Int)+k))

theorem fresh (c : Reconstruction) (y : Nat) (s : World) :
    let t := (c.run true y s).2
    t.heap.get y = some ⟨s.heap.live.length,true⟩ ∧
    s.heap.alive s.heap.live.length = false ∧ t.heap.alive s.heap.live.length = true ∧
    c.run true y = c.run false y := by
  simp [Reconstruction.run,Function.comp_def]
  exact ⟨(VetGenerations.allocated s.heap y).2.2.1,(VetGenerations.allocated s.heap y).1,
    (VetGenerations.allocated s.heap y).2.1⟩

end ThorEval
