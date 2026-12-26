import ThorInvokeFrame

/- The recursive call engine is constructed from statement bodies.
   Evaluating an argument or loop does not spend a call level. Only
   crossing a procedure boundary does. Each invocation can choose a
   different specialization or runtime callback. -/
namespace ThorInvokeProgram
open ThorInvokePlan ThorInvokeFrame
open ThorExpressions (Engine Link Value Out Pack Has extend combine)
open ThorCompositionPilot (World)
open ThorTyped (Key Site Config)
open ThorRegionExit (finish signal)
open ThorRegionCode (Stmt Code)
open ThorPlaceMemory (fault)
variable {I J : Type}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

abbrev Term (I : Type) := ThorPlaceOps.Term (Sum I Call)

structure Invoke where
  site : Site
  dest : Callee
  profile : Profile
  signature : ThorExpressions.Sig
  moves : Option Plan

def prepare (c : Call) : Invoke := ⟨c.site,c.dest,c.profile,sig c,plan c⟩

abbrev Op (I : Type) := Sum (Sum I Call) ThorPlaceOps.At
abbrev Opcode (J : Type) := Sum (Sum J Invoke) ThorPlaceOps.At
abbrev Instr (J : Type) := ThorExpressions.Target (Opcode J)

structure Procedure (I : Type) where
  header : Header
  body : Layout → Stmt (Term I)

structure Routine (J : Type) where
  header : Header
  code : Layout → Code (Instr J)

abbrev Program (I : Type) := List (Key × Procedure I)
abbrev Image (J : Type) := List (Key × Routine J)
abbrev Calls := Engine World Call
abbrev Invokes := Engine World Invoke

def translate (g : Config → I → J) (c : Config) : Op I → Opcode J :=
  Sum.map (Sum.map (g c) prepare) id

def emit (g : Config → I → J) (d : Procedure I) : Routine J :=
  ⟨d.header,fun l =>
    ThorRegionCode.lower (ThorExpressions.lower (translate g d.header.cfg)) (d.body l)⟩

def compile (g : Config → I → J) (program : Program I) : Image J :=
  program.map fun (k,d) => (k,emit g d)

def resolve (k : Key) : Program I → Option (Procedure I)
  | [] => none
  | (x,d)::more => if x == k then some d else resolve k more

def findCode (k : Key) (image : Image J) := image.lookup k

theorem dispatch (g : Config → I → J) (k) (ds : Program I) :
    findCode k (compile g ds) = (resolve k ds).map (emit g) := by
  unfold findCode compile
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    rcases x with ⟨i,d⟩
    by_cases h : i = k
    · subst i; simp [resolve]
    · simp [resolve,List.lookup,h,beq_eq_false_iff_ne.mpr (Ne.symm h),ih]

def src (a : Config → Engine World I) (prev : Calls) (cfg : Config) : Engine World (Op I) :=
  extend (extend (a cfg) prev) (ThorPlaceOps.engine false cfg)
def dst (b : Config → Engine World J) (prev : Invokes) (cfg : Config) : Engine World (Opcode J) :=
  extend (extend (b cfg) prev) (ThorPlaceOps.engine true cfg)

abbrev Support (a : Config → Engine World I) (b : Config → Engine World J)
    (g : Config → I → J) := ∀ c, Link (a c) (b c) (g c)

variable {a : Config → Engine World I} {b : Config → Engine World J}
  {g : Config → I → J} {prev : Calls} {next : Invokes}

theorem inside (ops : Support a b g) (h : Link prev next prepare) (cfg) :
    Link (src a prev cfg) (dst b next cfg) (translate g cfg) :=
  ThorPlaceOps.addPlaces (combine (ops cfg) h) cfg

def body (a : Config → Engine World I) (lib : ThorValues.MathPow) (prev : Calls)
    (n : Nat) (d : Procedure I) (k : Key) (p : Site) (xs : Pack) (w : World) :=
  let l := layout (fresh w) d.header xs
  let env := environment lib d.header l p
  let ev := ThorExpressions.evaluate (src a prev d.header.cfg) signal
  finish env.results (ThorRegionCode.source env ev n (d.body l) (start false k p d.header xs w))

def execute (b : Config → Engine World J) (lib : ThorValues.MathPow) (prev : Invokes)
    (n : Nat) (d : Routine J) (k : Key) (p : Site) (xs : Pack) (w : World) :=
  let l := layout (fresh w) d.header xs
  let env := environment lib d.header l p
  let run := ThorExpressions.execute (dst b prev d.header.cfg) signal
  finish env.results
    (ThorRegionCode.execute env run n (d.code l) [] (start true k p d.header xs w))

theorem activation (ops : Support a b g) (h : Link prev next prepare)
    (lib n d k p xs w) :
    execute b lib next n (emit g d) k p xs w = body a lib prev n d k p xs w := by
  simp only [execute,body,emit,initialized]
  exact ThorRegionCode.full (ThorRegionCode.expressions (inside ops h _) signal) _ _ _ _

-- Input and output shape checks surround the actual region. No hypothesis
-- is needed that it returns, uses a callback only once, or preserves memory.
def enterCall (a : Config → Engine World I) (lib : ThorValues.MathPow)
    (ds : Program I) (n : Nat) (prev : Calls) (c : Call) (xs : Pack) (w : World) :=
  match select c.dest xs with
  | none => fault c.site .panic w
  | some (k,args) =>
    match resolve k ds with
    | none => fault c.site .malformed w
    | some d =>
      if d.header.profile != c.profile then fault c.site .malformed w else
      match bind d.header.cfg.word c args with
      | none => fault c.site .malformed w
      | some vs =>
        if d.header.valid vs then
          deliver (fresh w) k c.site c.profile (body a lib prev n d k c.site vs w)
        else fault c.site .malformed w

def invoke (b : Config → Engine World J) (lib : ThorValues.MathPow)
    (ds : Image J) (n : Nat) (prev : Invokes) (c : Invoke) (xs : Pack) (w : World) :=
  match select c.dest xs with
  | none => fault c.site .panic w
  | some (k,args) =>
    match findCode k ds with
    | none => fault c.site .malformed w
    | some d =>
      if d.header.profile != c.profile then fault c.site .malformed w else
      match marshal d.header.cfg.word c.moves args with
      | none => fault c.site .malformed w
      | some vs =>
        if d.header.valid vs then
          deliver (fresh w) k c.site c.profile (execute b lib prev n d k c.site vs w)
        else fault c.site .malformed w

theorem arity (lib ds n prev c xs w) :
    Has (sig c).results (enterCall a lib ds n prev c xs w) := by
  show Has c.profile.results _
  unfold enterCall
  repeat' first | exact ThorInvokeFrame.typed _ _ _ _ _ | split | (intro u vs bad; contradiction)

theorem crossing (ops : Support a b g) (h : Link prev next prepare) (lib ds n c xs w) :
    invoke b lib (compile g ds) n next (prepare c) xs w = enterCall a lib ds n prev c xs w := by
  simp only [invoke,enterCall,prepare,dispatch]
  cases select c.dest xs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨k,args⟩
    simp only
    cases resolve k ds with
    | none => rfl
    | some d =>
      simp only [Option.map_some,parameters,show (emit g d).header = d.header from rfl,
        activation ops h]

def source (a : Config → Engine World I) (lib : ThorValues.MathPow) (ds : Program I)
    (loops : Nat) : Nat → Calls
  | 0 => ⟨sig,fun _ _ w => suspend w⟩
  | depth+1 => ⟨sig,enterCall a lib ds loops (source a lib ds loops depth)⟩

def target (b : Config → Engine World J) (lib : ThorValues.MathPow) (ds : Image J)
    (loops : Nat) : Nat → Invokes
  | 0 => ⟨Invoke.signature,fun _ _ w => suspend w⟩
  | depth+1 => ⟨Invoke.signature,invoke b lib ds loops (target b lib ds loops depth)⟩

theorem recursion (ops : Support a b g) (lib ds loops depth) :
    Link (source a lib ds loops depth) (target b lib (compile g ds) loops depth) prepare := by
  induction depth with
  | zero => exact ⟨fun _ => rfl,(fun _ _ _ _ _ _ h => nomatch h),fun _ _ _ => rfl⟩
  | succ n ih =>
    exact ⟨fun _ => rfl,fun c xs w _ => arity lib ds loops _ c xs w,crossing ops ih lib ds loops⟩

end ThorInvokeProgram
