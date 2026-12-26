import ThorExprEmission
import ThorIndexExpressions

namespace ThorExprComposition
open ThorExprCapture ThorInput ThorSemantics ThorEvaluation
open ThorIndexExpressions (Expr source target)
open ThorIndex (lift after)

-- Independently chosen rewrites on subtrees. The two sides can have
-- different leaves, or even a different continuation for each value.
inductive Pair : {α : Type} → Expr α → Expr α → Prop
  | unchanged {α} (w : ThorIndex.Work α) : Pair (.leaf w) (.leaf w)
  | value (m : Bounds) (f : Calls) (t : Term) :
      Pair (.leaf (lift (evaluate m f t))) (.leaf (lift (execute m f (compiled t))))
  | place (m : Bounds) (f : Calls) (t : Term) :
      Pair (.leaf (lift (destination m f t))) (.leaf (lift (pointer m f (compiled t))))
  | next {α β} {a b : Expr α} {k h : α → Expr β}
      (first : Pair a b) (rest : ∀ x, Pair (k x) (h x)) :
      Pair (.next a k) (.next b h)
  | read {a b i j} (m : Bounds) (base : Pair a b) (key : Pair i j) :
      Pair (.read m a i) (.read m b j)
  | addr {a b i j} (m : Bounds) (base : Pair a b) (key : Pair i j) :
      Pair (.address m a i) (.address m b j)
  | range {a b i j x y} (m : Bounds) (lo hi : Bool) (base : Pair a b)
      (left : Pair i j) (right : Pair x y) :
      Pair (.range m a lo hi i x) (.range m b lo hi j y)

theorem children {α} {a b : Expr α} (h : Pair a b) : source b = source a := by
  induction h with
  | unchanged => rfl
  | value => simp only [source,ThorExprCapture.value]
  | place => simp only [source,ThorExprCapture.address]
  | next _ _ first rest => simp only [source,first,rest]
  | read _ _ _ base key | addr _ _ _ base key => simp only [source,base,key]
  | range _ _ _ _ _ _ base left right => simp only [source,base,left,right]

theorem context {α} {a b : Expr α} (h : Pair a b) : target b = source a :=
  (ThorIndexExpressions.preserves b).trans (children h)

theorem gathered {α} (es : List (Expr α × Expr α))
    (ok : ∀ x ∈ es, Pair x.1 x.2) :
    ThorIndexExpressions.gather source (es.map Prod.snd) =
      ThorIndexExpressions.gather source (es.map Prod.fst) := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    rw [List.map_cons,List.map_cons,ThorIndexExpressions.gather,ThorIndexExpressions.gather,
      children (ok x (by simp)),ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]

theorem storesInOrder (left : List (Expr Place × Expr Place)) (right : List (Expr Int × Expr Int))
    (dest : ∀ x ∈ left, Pair x.1 x.2) (vals : ∀ x ∈ right, Pair x.1 x.2) :
    (ThorIndexExpressions.saveAll (left.map Prod.snd) fun ps =>
      ThorIndexExpressions.saveAll (right.map Prod.snd) fun xs => lift (writeList ps xs)) =
    ThorIndexExpressions.assignment (left.map Prod.fst) (right.map Prod.fst) := by
  rw [ThorIndexExpressions.writes]
  simp only [ThorIndexExpressions.assignment,gathered left dest,gathered right vals]

def branch (m : Bounds) (f : Calls) : Test → Cmd → Cmd → Cmd
  | .equal a b, yes, no => ThorSemantics.bind (execute m f (compiled a)) fun x =>
    ThorSemantics.bind (execute m f (compiled b)) fun y => if x = y then yes else no
  | .both a b, yes, no => branch m f a (branch m f b yes no) no
  | .either a b, yes, no => branch m f a yes (branch m f b yes no)

theorem branches (m : Bounds) (f : Calls) (g : Test) (yes no : Cmd) :
    branch m f g yes no = jump m f g yes no := by
  induction g generalizing yes no <;> simp_all only [branch,jump,exactCode]

def engine (m : Bounds) (f : Calls) : Operation → Cmd
  | .init _ x e => ThorSemantics.bind (execute m f (compiled e)) (commit (.localVar x))
  | .assign left right => emit m f (left.map compiled) (right.map compiled)
  | .result e => finish (execute m f (compiled e))
  | .early g val => branch m f g (finish (execute m f (compiled val))) (done ())
  | o => instruction m f o

theorem machine : engine = statement := by
  funext m f o
  rw [← operation]
  cases o <;> simp only [engine,instruction,branches,show compiled = lower from funext exactCode]

theorem bodies (m : Bounds) (modules : List ThorEvaluation.Module)
    (depth : Nat) (u : ThorEvaluation.Module) (name : Bytes) :
    bodyOf engine m modules depth u name = bodyOf statement m modules depth u name := by
  rw [machine]

end ThorExprComposition
