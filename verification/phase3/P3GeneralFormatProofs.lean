import P3GeneralFormatCalls

namespace Production.Standard.General.Reference.Surface.FormatCall
open PartC Control Resolved Resolved.Core
set_option autoImplicit false

variable {prog : Control.Project Item} {o : Operations Item Operation} {env : Env Item}

-- The layout and the allocation each run after both source expressions.
-- Their traces and heaps can be arbitrary. Nothing assumes purity of
-- the argument computations or an empty continuation.
theorem assembled {site p q spec value width h n xs v k i ys w t j zs field u m rs r a l}
    (arg : Runs prog (eval o env value) h n xs (.normal [v]) k i)
    (size : Runs prog (eval o env width) k i ys (.normal [w]) t j)
    (render : Runs prog (o.prim p (.renderField q spec) [v,w]) t j zs (.normal [field]) u m)
    (own : Runs prog (o.prim site .buildText [field]) u m rs r a l) :
    Runs prog (eval o env (build site p q spec value width))
      h n (xs ++ ys ++ zs ++ rs) r a l := by
  have orderedArgs := (Arguments.next arg (.next size (.empty _ _))).done
  rw [List.append_nil] at orderedArgs
  have laid := Control.bind (b := o.prim p (.renderField q spec)) orderedArgs render
  have one := (Arguments.next laid (.empty _ _)).done
  rw [List.append_nil] at one
  exact Control.bind (b := o.prim site .buildText) one own

-- Named width first. Save both results under different source identities
-- and use them in parameter order, without repeating either expression.
theorem widthBeforeValue {site p q spec value width h n xs w k i ys v t j zs field u m rs r a l}
    (identity : o.bindLocal = fun _ x => x)
    (different : p ≠ q)
    (size : Runs prog (eval o env width) h n xs (.normal [w]) k i)
    (arg : Runs prog (eval o env value) k i ys (.normal [v]) t j)
    (render : Runs prog (o.prim p (.renderField q spec) [v,w]) t (j+1) zs (.normal [field]) u m)
    (own : Runs prog (o.prim site .buildText [field]) u m rs r a l) :
    Runs prog (eval o env (capture site p q spec true false value width))
      h n (xs ++ ys ++ (zs ++ rs)) r a l := by
  let saved : Env Item := (slot (q,[]) false j,w)::(slot (p,[]) false j,v)::env
  have init := (Arguments.next size (.next arg (.empty _ _))).done
  rw [List.append_nil] at init
  have x : Runs prog (eval o saved (.name (p,[]))) t (j+1) [] (.normal [v]) t (j+1) := by
    simp [eval,Resolved.read,saved,slot,Ne.symm different]
    exact finish _ _ _
  have y : Runs prog (eval o saved (.name (q,[]))) t (j+1) [] (.normal [w]) t (j+1) := by
    simp [eval,Resolved.read,saved,slot]
    exact finish _ _ _
  have call := assembled x y render own
  simp only [List.nil_append] at call
  unfold capture
  exact declareIn (init := .list [width,value]) (keys := [(q,[]),(p,[])])
    init (show extend env _ _ j o.bindLocal = some saved by rw [identity]; rfl) call

-- Width-first with an allocated argument uses both rules together.
theorem widthBeforeTemporary {site p q spec value width h n xs w k i ys v t j zs field u m rs r a l ds b z}
    (identity : o.bindLocal = fun _ x => x)
    (different : p ≠ q)
    (size : Runs prog (eval o env width) h n xs (.normal [w]) k i)
    (arg : Runs prog (eval o env (.primitive p .scopedOwner [value])) k i ys (.normal [v]) t j)
    (render : Runs prog (o.prim p (.renderField q spec) [v,w]) t (j+1) zs (.normal [field]) u m)
    (own : Runs prog (o.prim site .buildText [field]) u m rs r a l)
    (drop : Runs prog (o.prim p .release [v]) a l ds (.normal []) b z) :
    Runs prog (eval o env (capture site p q spec true true value width))
      h n (xs ++ ys ++ (zs ++ rs ++ ds)) r b z := by
  let saved : Env Item := (slot (q,[]) false j,w)::(slot (p,[]) false j,v)::env
  have init := (Arguments.next size (.next arg (.empty _ _))).done
  rw [List.append_nil] at init
  have x : Runs prog (eval o saved (.name (p,[]))) t (j+1) [] (.normal [v]) t (j+1) := by
    simp [eval,Resolved.read,saved,slot,Ne.symm different]
    exact finish _ _ _
  have y : Runs prog (eval o saved (.name (q,[]))) t (j+1) [] (.normal [w]) t (j+1) := by
    simp [eval,Resolved.read,saved,slot]
    exact finish _ _ _
  have call := assembled x y render own
  have held : Runs prog (eval o saved (.name (p,[]))) a l [] (.normal [v]) a l := by
    simp [eval,Resolved.read,saved,slot,Ne.symm different]
    exact finish _ _ _
  have clean := Control.bind (b := o.prim p .release)
    (Arguments.next held (.empty _ _)).done drop
  simp only [List.nil_append] at call clean
  unfold capture
  apply declareIn (init := .list [width,.primitive p .scopedOwner [value]])
    (keys := [(q,[]),(p,[])]) init (show extend env _ _ j o.bindLocal = some saved by rw [identity]; rfl)
  exact unwind (d := fun _ => eval o saved (.primitive p .release [.name (p,[])])) call clean

-- A direct interpolation is a temporary. The returned text is already
-- owned before cleanup runs, and its result passes through unchanged.
theorem releaseAfterBuild {site p q spec value width h n xs v k i ys w t j zs field u m rs r a l ds b z}
    (identity : o.bindLocal = fun _ x => x)
    (arg : Runs prog (eval o env (.primitive p .scopedOwner [value])) h n xs (.normal [v]) k i)
    (size : Runs prog (eval o ((slot (p,[]) false i,v)::env) width) k (i+1) ys (.normal [w]) t j)
    (render : Runs prog (o.prim p (.renderField q spec) [v,w]) t j zs (.normal [field]) u m)
    (own : Runs prog (o.prim site .buildText [field]) u m rs r a l)
    (drop : Runs prog (o.prim p .release [v]) a l ds (.normal []) b z) :
    Runs prog (eval o env (capture site p q spec false true value width))
      h n (xs ++ (ys ++ zs ++ rs ++ ds)) r b z := by
  let saved : Env Item := (slot (p,[]) false i,v)::env
  have held (h n) : Runs prog (eval o saved (.name (p,[]))) h n [] (.normal [v]) h n := by
    simp [eval,Resolved.read,saved,slot]
    exact finish _ _ _
  have call := assembled (held _ _) size render own
  have clean := Control.bind (b := o.prim p .release)
    (Arguments.next (held a l) (.empty _ _)).done drop
  simp only [List.nil_append] at call clean
  unfold capture
  apply declareIn (keys := [(p,[])]) arg (show extend env _ _ i o.bindLocal = some saved by rw [identity]; rfl)
  exact unwind (d := fun _ => eval o saved (.primitive p .release [.name (p,[])])) call clean

theorem widthAtSource {w : Item} {i : Int} (p q spec v)
    (known : Text.widthValue w = some i) (bad : i < 0 ∨ 2^63 ≤ i) :
    Text.withWidth p q spec v w = trap q "width" := by
  have out : Formatting.width (2^63-1) i = none := by
    unfold Formatting.width
    split <;> first | rfl | omega
  simp [Text.withWidth,known,out]

end Production.Standard.General.Reference.Surface.FormatCall
