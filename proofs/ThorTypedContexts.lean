import ThorTypedResults

/- Arbitrarily nested rewrites on either side. A local rewrite can inspect
   the entire subtree. The only syntax-sensitive use of a target child is
   whether an endpoint has a register. -/
namespace ThorTyped
namespace Contexts

-- Paths list child positions in reverse, so two identical subterms can be
-- rewritten independently, without modifying declaration or site identity.
def thor (f : List Nat → Source.Expr → Source.Expr) (atPos : List Nat) : Source.Expr → Source.Expr
  | .neg x => f atPos (.neg (thor f (0::atPos) x))
  | .interval a b x l r => f atPos (.interval a b (thor f (0::atPos) x) (thor f (1::atPos) l) (thor f (2::atPos) r))
  | .selection x ts d => f atPos (.selection (thor f (0::atPos) x) ts d)
  | .choose x y z => f atPos (.choose (thor f (0::atPos) x) (thor f (1::atPos) y) (thor f (2::atPos) z))
  | .call p k x => f atPos (.call p k (thor f (0::atPos) x))
  | .index p w v x => f atPos (.index p w (thor f (0::atPos) v) (thor f (1::atPos) x))
  | .slice p x l r => f atPos (.slice p (thor f (0::atPos) x) (thor f (1::atPos) l) (thor f (2::atPos) r))
  | .set p d x => f atPos (.set p (thor f (0::atPos) d) (thor f (1::atPos) x))
  | .check p x => f atPos (.check p (thor f (0::atPos) x))
  | .seq a b => f atPos (.seq (thor f (0::atPos) a) (thor f (1::atPos) b))
  | .early x => f atPos (.early (thor f (0::atPos) x))
  | x => f atPos x

def odin (f : List Nat → Odin.Term → Odin.Term) (atPos : List Nat) : Odin.Term → Odin.Term
  | .minus x => f atPos (.minus (odin f (0::atPos) x))
  | .between op b x l r => f atPos (.between op b (odin f (0::atPos) x) (odin f (1::atPos) l) (odin f (2::atPos) r))
  | .dispatch x ts d => f atPos (.dispatch (odin f (0::atPos) x) ts d)
  | .branch x y z => f atPos (.branch (odin f (0::atPos) x) (odin f (1::atPos) y) (odin f (2::atPos) z))
  | .apply p k x => f atPos (.apply p k (odin f (0::atPos) x))
  | .subscript p c n w v x => f atPos (.subscript p c n w (odin f (0::atPos) v) (odin f (1::atPos) x))
  | .section p c n ts x l r => f atPos (.section p c n ts (odin f (0::atPos) x) (odin f (1::atPos) l) (odin f (2::atPos) r))
  | .move p d x => f atPos (.move p (odin f (0::atPos) d) (odin f (1::atPos) x))
  | .verify p b x => f atPos (.verify p b (odin f (0::atPos) x))
  | .block a b => f atPos (.block (odin f (0::atPos) a) (odin f (1::atPos) b))
  | .leave x => f atPos (.leave (odin f (0::atPos) x))
  | x => f atPos x

-- Deferred code and post statements cannot return from their containing
-- procedure. This check includes all children even under disabled checks.
def localS : Source.Expr → Bool
  | .early _ => false
  | .neg x | .selection x .. | .call _ _ x | .check _ x => localS x
  | .interval _ _ a b d | .choose a b d | .slice _ a b d => localS a && localS b && localS d
  | .index _ _ a b | .set _ a b | .seq a b => localS a && localS b
  | _ => true

def localT : Odin.Term → Bool
  | .leave _ => false
  | .minus x | .dispatch x .. | .apply _ _ x | .verify _ _ x => localT x
  | .between _ _ a b d | .branch a b d | .section _ _ _ _ a b d =>
    localT a && localT b && localT d
  | .subscript _ _ _ _ a b | .move _ a b | .block a b => localT a && localT b
  | _ => true

structure Linked (c : Config) (f : Source.Expr → Odin.Term) : Prop where
  types : ∀ h e, Odin.infer c h (f e) = Source.infer c h e
  exits : ∀ e, localT (f e) = localS e
  actions : ∀ i e, Odin.eval c i (f e) = Source.eval c i e

theorem canonical (c : Config) : Linked c (lower c) where
  types := typing c
  exits e := by induction e <;> simp only [lower,localT,localS, *]
  actions := execution c

structure SourceLaw (c : Config) (f : Source.Expr → Source.Expr) : Prop where
  types : ∀ h e, Source.infer c h (f e) = Source.infer c h e
  exits : ∀ e, localS (f e) = localS e
  actions : ∀ i e, Source.eval c i (f e) = Source.eval c i e

structure TargetLaw (c : Config) (f : Odin.Term → Odin.Term) : Prop where
  types : ∀ h e, Odin.infer c h (f e) = Odin.infer c h e
  exits : ∀ e, localT (f e) = localT e
  registers : ∀ e, Odin.present (f e) = Odin.present e
  actions : ∀ i e, Odin.eval c i (f e) = Odin.eval c i e

variable {c : Config} {f : List Nat → Source.Expr → Source.Expr}
  {g : List Nat → Odin.Term → Odin.Term}

theorem nestedSource (law : ∀ pos, SourceLaw c (f pos)) (pos : List Nat) :
    SourceLaw c (thor f pos) where
  types h e := by
    induction e generalizing pos <;> simp only [thor,fun p => (law p).types,Source.infer, *]
  exits e := by
    induction e generalizing pos <;> simp only [thor,fun p => (law p).exits,localS, *]
  actions i e := by
    induction e generalizing pos <;> simp only [thor,fun p => (law p).actions,Source.eval, *]

theorem registers (law : ∀ pos, TargetLaw c (g pos)) (pos : List Nat) (e : Odin.Term) :
    Odin.present (odin g pos e) = Odin.present e := by
  cases e <;> simp only [odin,fun p => (law p).registers] <;> rfl

theorem nestedTarget (law : ∀ pos, TargetLaw c (g pos)) (pos : List Nat) :
    TargetLaw c (odin g pos) where
  types h e := by
    induction e generalizing pos <;>
      simp only [odin,fun p => (law p).types,Odin.infer,Odin.initialized,registers law, *] <;> rfl
  exits e := by
    induction e generalizing pos <;> simp only [odin,fun p => (law p).exits,localT, *]
  registers := registers law pos
  actions i e := by
    induction e generalizing pos <;> simp only [odin,fun p => (law p).actions,Odin.eval, *]

theorem replace {emit : Source.Expr → Odin.Term} (left : ∀ pos, SourceLaw c (f pos))
    (bridge : Linked c emit) (right : ∀ pos, TargetLaw c (g pos)) :
    Linked c (fun x => odin g [] (emit (thor f [] x))) where
  types h e := by rw [(nestedTarget right []).types,bridge.types,(nestedSource left []).types]
  exits e := by rw [(nestedTarget right []).exits,bridge.exits,(nestedSource left []).exits]
  actions i e := by rw [(nestedTarget right []).actions,bridge.actions,(nestedSource left []).actions]

end Contexts
end ThorTyped
