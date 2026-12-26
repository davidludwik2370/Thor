import ThorRegionProof

/- Connection to earlier declarations and to the existing lexical
   semantics. An initializer which escapes has registered no cleanup.
   The allocator is captured on registration. Each release reads the
   binding in the world at the time the release actually runs. -/
namespace ThorRegionLocal
open ThorRegionExit ThorRegionCode
open ThorRegionSwitch (Eval)
open ThorLocalEmission (Effect Writes Pending)
open ThorCompositionPilot (World)
open ThorExpressions (Value)
variable {A E F C : Type}

structure Bindings (A : Type) where
  install : Writes Value → World → World
  release : ThorLocalTyping.Id → A → Run

def lexical (rt : Bindings A) (r : Result) : Pending A → Result
  | [] => r
  | (id,a)::ps => lexical rt (protect r (rt.release id a)) ps

def actions (rt : Bindings A) (ps : Pending A) : List Run :=
  ps.map fun (id,a) => rt.release id a

theorem collected (rt : Bindings A) (ps r fs) :
    drain (actions rt ps ++ fs) r = drain fs (lexical rt r ps) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [actions,List.map_cons,List.cons_append,unwind,lexical]
    exact ih _

def before (env : Env) (ev : Eval E) (n : Nat) (s : Stmt E) (rt : Bindings A) :
    Effect World Value A → Result
  | .bind w rows ps => lexical rt (source env ev n s (rt.install rows w)) ps
  | .leave k u => escape false env k u
  | .diverge u => ⟨.diverged,u⟩

def after (env : Env) (run : Eval F) (n : Nat) (code : Code F)
    (rt : Bindings A) (fs : List Run) : Effect World Value A → Result
  | .bind w rows ps => execute env run n code (actions rt ps ++ fs) (rt.install rows w)
  | .leave k u => drain fs (escape true env k u)
  | .diverge u => drain fs ⟨.diverged,u⟩

variable {ev : Eval E} {run : Eval F} {g : E → F}

theorem binds (h : Linked ev run g) (env n s) (rt : Bindings A) (fs effect) :
    after env run n (lower g s) rt fs effect = drain fs (before env ev n s rt effect) := by
  cases effect <;> simp only [after,before,scheduled h,collected,escapeSame]

theorem declaration {dom i family it o out cleanup cs}
    (decl : ThorComposition.Composed (W := World) (V := Value) (C := C)
      dom i family it o out cleanup cs)
    (h : Linked ev run g) (env n s) (rt : Bindings A) (fs zero ambient capture w) :
    let part := ThorLocalTyping.parts it.tree
    let word := env.cfg.word
    let srcCheck := ThorExpressionSlots.prepare false word part.initializers.isEmpty o.slots
      (ThorLocalEmission.evaluate family.source part.initializers w)
    let dstCheck := ThorExpressionSlots.prepare true word cs.isEmpty o.slots
      (ThorComposition.stack family cs w [])
    let values := fun b => ThorExpressionSlots.runtime (A := A) b word zero ambient capture
    let src := ThorLocalEmission.sourceRun (values false) part o.slots cleanup family.source w []
    let dst := ThorComposition.run (values true) out o family cs w []
    dstCheck = srcCheck ∧
    (dstCheck >>= fun _ => dst.map (after env run n (lower g s) rt fs)) =
    (srcCheck >>= fun _ => src.map (fun e => drain fs (before env ev n s rt e))) := by
  obtain ⟨effect,srcEq,outEq⟩ :=
    ThorExpressionSlots.effects decl env.cfg.word zero ambient capture w ([] : Pending A)
  dsimp only
  rw [ThorExpressionSlots.prepared decl,srcEq,outEq]
  simp only [Option.map_some,binds h,and_self]

-- Preserve all the outcomes of the older scope semantics. The old
-- limit is a suspension, never an observed runtime failure.
def scalar : ThorSemantics.Scalar → Value
  | .num n => ⟨ThorLocalTyping.atom "int",[n]⟩
  | .bit b => ThorExpressions.bit b

def tag (p : ThorTyped.Site) : Except ThorSemantics.Stop Unit → Exit
  | .ok _ => .normal
  | .error (.returned vs) => .send p (vs.map scalar)
  | .error (.brk i) => .jump .stop i p
  | .error (.cont i) => .jump .again i p
  | .error .limit => .pending p
  | .error .trap => .abort 1
  | .error .invalid => .abort 2
  | .error .rejected => .abort 0

def lift (p : ThorTyped.Site) (a : ThorSemantics.Cmd) : Run := fun w =>
  let (e,s) := a w.state.memory
  ⟨tag p e, {w with state := {w.state with memory := s}}⟩

theorem eligible (p e) : clean (tag p e) = ThorSemantics.unwind e := by
  cases e with
  | ok => rfl
  | error e => cases e <;> rfl

theorem scope (p a b w) :
    protect (lift p a w) (lift p b) = lift p (ThorSemantics.scope a b) w := by
  cases ha : a w.state.memory with
  | mk e u =>
    cases hb : b u with
    | mk k v =>
      simp only [protect,lift,ThorSemantics.scope,ThorSemantics.bind,ha,eligible,hb]
      cases h : ThorSemantics.unwind e with
      | false => rfl
      | true =>
        cases k with
        | ok => rfl
        | error t => cases t <;> rfl

-- There are genuinely infinite histories. Each additional observation
-- re-enters the guard. Even an arbitrary outer cleanup stays pending.
theorem forever {env : Env} {x : E} (p label)
    (yes : ∀ w, ev x w = .ok w [ThorExpressions.bit true]) (i n w) :
    ThorRegionLoops.loop env ⟨p,label,none⟩
      (ThorRegionLoops.guardAt env p ev (fun _ => x)) pass pass n i w =
      ⟨.pending p,w⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ThorRegionLoops.loop]
    simp only [ThorRegionLoops.guardAt,yes]
    exact ih (i+1)

theorem infinite (h : Linked ev run g) (env p label) {x}
    (yes : ∀ w, ev x w = .ok w [ThorExpressions.bit true]) (cleanup w) :
    ThorRegionProof.Infinite (ThorRegionProof.delivered env run
      (lower g (.deferred cleanup (.loop ⟨p,label,none⟩ (fun _ => x) .skip .skip))) w) := by
  rw [ThorRegionProof.allDepths h]
  intro n
  simp only [ThorRegionProof.observe,source,forever p label yes]
  rfl

end ThorRegionLocal
