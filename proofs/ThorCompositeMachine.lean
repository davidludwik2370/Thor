import ThorCompositeProject
import ThorCompositeStorage
import ThorCompositePrint

/- An operation may run another complete program. Unlike a constant ABI
   response, its result and state vary with BOTH observation indices.
   An enclosing program must not finalize a partial inner observation. -/
namespace ThorCompositeMachine
open ThorInvokeProgram (Program Image Support Calls prepare compile src enterCall body source target)
open ThorInvokeHistory (History Stable observe run Completes Diverges)
open ThorInvokeFrame (environment layout fresh start)
open ThorInvokeOrder (EngineStep Grow Ext)
open ThorCompositionPilot (World)
open ThorExpressions (Engine Pack Link Out Has extend combine)
open ThorCompositeProject (Port live)
open ThorCompositeStorage (Batch perform)
open ThorTyped (Config)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {I J : Type}
abbrev Engines (I : Type) := Nat → Nat → Config → Engine World I
def Growing (a : Engines I) :=
  ∀ l n i j cfg, EngineStep (a l n cfg) (a (l+i) (n+j) cfg)

-- Prove monotonicity even when every non-call instruction may itself
-- be suspended. The old recursion theorem held those instructions fixed.
theorem entries {a b : Config → Engine World I} {f g : Calls}
    (le : ∀ cfg, EngineStep (a cfg) (b cfg)) (next : EngineStep f g) (cfg) :
    EngineStep (src a f cfg) (src b g cfg) := by
  rintro ((x|c)|p) xs w
  · exact le cfg x xs w
  · exact next c xs w
  · exact .inl rfl

theorem activation {a b : Config → Engine World I} {f g : Calls}
    (le : ∀ cfg, EngineStep (a cfg) (b cfg)) (next : EngineStep f g)
    (lib n extra d k p xs w) :
    Ext (body a lib f n d k p xs w) (body b lib g (n+extra) d k p xs w) := by
  unfold body
  exact ThorInvokeHistory.finalized (ThorInvokeControl.regions
    (ThorInvokeOrder.expressions (entries le next d.header.cfg) ThorRegionExit.signal)
    (environment lib d.header (layout (fresh w) d.header xs) p)
    (d.body (layout (fresh w) d.header xs)) n extra (start false k p d.header xs w)) _

theorem advance {a b : Config → Engine World I} {f g : Calls}
    (le : ∀ cfg, EngineStep (a cfg) (b cfg)) (next : EngineStep f g)
    (lib ds n extra c xs w) :
    Grow (enterCall a lib ds n f c xs w) (enterCall b lib ds (n+extra) g c xs w) := by
  unfold enterCall
  repeat' first | exact .inl rfl | exact ThorInvokeHistory.delivered (activation le next ..) _ _ _ _ | split

theorem deeper {a b : Config → Engine World I}
    (le : ∀ cfg, EngineStep (a cfg) (b cfg)) (lib ds l n i j) :
    EngineStep (source a lib ds l n) (source b lib ds (l+i) (n+j)) := by
  induction n with
  | zero => exact fun _ _ w => .inr ⟨w,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add]
    exact advance le ih lib ds l i

structure Pair (I J : Type) where
  read : Engines I
  step : Engines J
  emit : Config → I → J

def Correct (p : Pair I J) :=
  (∀ l n, Support (p.read l n) (p.step l n) p.emit) ∧ Growing p.read

def original (a : Engines I) (lib : ThorValues.MathPow) (ds : Program I) (c : ThorInvokePlan.Call) (xs : Pack) (w : World) : History :=
  fun l n => (source (a l n) lib ds l n).run c xs w

def machine (b : Engines J) (lib : ThorValues.MathPow) (ds : Image J) (c : ThorInvokeProgram.Invoke) (xs : Pack) (w : World) : History :=
  fun l n => (target (b l n) lib ds l n).run c xs w

theorem nested {p : Pair I J} (ok : Correct p) (lib ds c xs w) :
    let s := original p.read lib ds c xs w
    let t := machine p.step lib (compile p.emit ds) (prepare c) xs w
    t = s ∧ Stable s := by
  dsimp only
  constructor
  · exact funext fun l => funext fun n =>
      (ThorInvokeProgram.recursion (ok.1 l n) lib ds l n).agrees c xs w
  · exact fun l n i j => deeper (ok.2 l n i j) lib ds l n i j c xs w

def write (b : Bool) : Engine World Batch :=
  ⟨fun _ => ⟨[],[]⟩,fun batch xs w =>
    if xs.isEmpty then match perform b batch w with
      | some u => .ok u []
      | none => .leave 1 w
    else .leave 1 w⟩

theorem writes : Link (write false) (write true) id := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro b xs w _ u vs ok
    simp only [write] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    rfl
  · intro b xs w
    simp only [write,id_eq,(ThorCompositeStorage.stores b w).1]

def imported (native : Bool) (w : ThorProjectProgram.Workspace) (l n : Nat) :
    Engine World Port := ⟨Port.sig,fun p args u => live native w p args u l n⟩

theorem calls (w l n) : Link (imported false w l n) (imported true w l n) id :=
  ⟨fun _ => rfl,fun p xs u _ => ThorCompositeProject.shaped w p xs u l n,
    fun p xs u => congrFun (congrFun (ThorCompositeProject.call w p xs u).1 l) n⟩

open ThorCompositePrint (Fragment)
abbrev Op := Sum ThorHelperProgram.Op (Sum Batch (Sum Port (Fragment ThorPrintSyntax.Form)))
abbrev Code := Sum ThorHelperProgram.Native (Sum Batch (Sum Port (Fragment (List ThorPrintSyntax.Tok))))
structure Context where
  workspace : ThorProjectProgram.Workspace
  runtime : ThorHelperCode.Runtime
  math : ThorValues.MathPow

def base (ctx : Context) : Pair Op Code :=
  ⟨fun l n c => extend (ThorHelperProgram.source ctx.runtime ctx.math c)
      (extend (write false) (extend (imported false ctx.workspace l n)
        (ThorCompositePrint.engine (ThorCompositePrint.original ctx.runtime)))),
    fun l n c => extend (ThorHelperProgram.target ctx.runtime ctx.math c)
      (extend (write true) (extend (imported true ctx.workspace l n)
        (ThorCompositePrint.engine (ThorCompositePrint.printed ctx.runtime)))),
    fun c => Sum.map (ThorHelperProgram.emit c) (Sum.map id (Sum.map id ThorCompositePrint.render))⟩

theorem foundation (ctx) : Correct (base ctx) := by
  refine ⟨fun l n c => combine (ThorHelperProgram.supported ctx.runtime ctx.math c)
    (combine writes (combine (calls ctx.workspace l n) (ThorCompositePrint.linked ctx.runtime))),?_⟩
  rintro l n i j cfg (x|b|p|_) xs w
  · exact .inl rfl
  · exact .inl rfl
  · exact (ThorCompositeProject.call ctx.workspace p xs w).2 l n i j
  · exact .inl rfl

abbrev Entry (I : Type) := Program I × ThorInvokePlan.Call
abbrev Installed (J : Type) := Image J × ThorInvokeProgram.Invoke

-- The enclosing expression evaluates the actual arguments exactly once
-- before entry. A nested image sees the world left by the last operand.
def embed (a : Engines I) (lib : ThorValues.MathPow) (l n : Nat) : Engine World (Entry I) :=
  ⟨fun e => ThorInvokePlan.sig e.2,fun e xs w => original a lib e.1 e.2 xs w l n⟩

def enter (b : Engines J) (lib : ThorValues.MathPow) (l n : Nat) : Engine World (Installed J) :=
  ⟨fun e => e.2.signature,fun e xs w => machine b lib e.1 e.2 xs w l n⟩

def layer (lib : ThorValues.MathPow) (p : Pair I J) :
    Pair (Sum I (Entry I)) (Sum J (Installed J)) :=
  ⟨fun l n c => extend (p.read l n c) (embed p.read lib l n),
   fun l n c => extend (p.step l n c) (enter p.step lib l n),
   fun c => Sum.map (p.emit c) (fun e => (compile p.emit e.1,prepare e.2))⟩

theorem enclosed {p : Pair I J} (ok : Correct p) (lib) : Correct (layer lib p) := by
  constructor
  · intro l n c
    refine combine (ok.1 l n c) ⟨fun _ => rfl,?_,?_⟩
    · rintro ⟨ds,f⟩ xs w _
      cases n with
      | zero => exact fun _ _ o => nomatch o
      | succ n =>
        exact ThorInvokeProgram.arity (a := p.read l (n+1)) lib ds l
          (source (p.read l (n+1)) lib ds l n) f xs w
    · rintro ⟨ds,f⟩ xs w
      exact congrFun (congrFun (nested ok lib ds f xs w).1 l) n
  · rintro l n i j cfg (x|⟨ds,f⟩) xs w
    · exact ok.2 l n i j cfg x xs w
    · exact (nested ok lib ds f xs w).2 l n i j

def Inputs : Nat → Type
  | 0 => Op
  | n+1 => Sum (Inputs n) (Entry (Inputs n))

def Outputs : Nat → Type
  | 0 => Code
  | n+1 => Sum (Outputs n) (Installed (Outputs n))

def engines (ctx : Context) : (n : Nat) → Pair (Inputs n) (Outputs n)
  | 0 => base ctx
  | n+1 => layer ctx.math (engines ctx n)

theorem allLevels (ctx n) : Correct (engines ctx n) := by
  induction n with
  | zero => exact foundation _
  | succ n ih => exact enclosed ih _

end ThorCompositeMachine
