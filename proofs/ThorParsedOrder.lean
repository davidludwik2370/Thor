import ThorParsedEval

/- Source laws stated without the recipe vocabulary. They pin the guard
   position and the branch that runs, including abrupt guard completion.
   In an arrow call it is the Call child that owns receiver execution. -/
namespace ThorParsedOrder
open ThorParsedTree ThorParsedEval ThorParsedPlan ThorOccurrenceProject
open ThorExpressions (truth next bit Signal Engine evaluate)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {W : Type} (a : Engine W Task) {n : Node}

theorem ternary (enabled : n.state = .enabled) (direct : n.method = false)
    (kind : n.row.kind = "Ternary") (l g r w) :
    observe a (.node n [l,g,r]) w =
      next (observe a g w) fun u vs => if truth vs then observe a l u else observe a r u := by
  rw [observe]
  simp [plan,enabled,direct,eager,kind,ordinary,visit]
  cases observe a g w with
  | ok _ vs => simp only [next]; split <;> rfl
  | leave | diverge => rfl

theorem short (enabled : n.state = .enabled) (direct : n.method = false)
    (kind : n.row.kind = "Binary") (b : Bool) (op : n.row.op = if b then "||" else "&&")
    (l r w) :
    observe a (.node n [l,r]) w = next (observe a l w) fun u vs =>
      if truth vs == b then .ok u [bit b] else observe a r u := by
  rw [observe]
  cases b <;> simp [plan,enabled,direct,eager,kind,ordinary,visit,op]

theorem methodCall (enabled : n.state = .enabled) (arrow : n.method = true) (extra call) :
    observe a (.node n [extra,call]) = observe a call := by
  rw [observe]
  simp [plan,enabled,arrow,visit]

theorem cast (enabled : n.state = .enabled) (direct : n.method = false)
    (kind : n.row.kind = "Cast") (ty x w) :
    observe a (.node n [ty,x]) w = next (observe a x w) fun u vs => a.run (.run n) vs u := by
  rw [observe]
  simp [plan,enabled,direct,eager,kind,ordinary,visit,supply]

theorem subscript (enabled : n.state = .enabled) (direct : n.method = false)
    (kind : n.row.kind = "Index") (x y w) :
    observe a (.node n [x,y]) w = next (observe a x w) fun u xs =>
      next (observe a y u) fun v ys => a.run (.run n) (xs ++ ys) v := by
  rw [observe]
  simp [plan,enabled,direct,eager,kind,ordinary,visit,supply]

-- No suffix of a strict pack can undo an earlier failure or termination.
theorem exit (code trace xs prior w call) (x : Eval W) (h : x w = .leave code trace) :
    supply call (x::xs) prior w = .leave code trace := by simp [supply,h,next]

theorem infinite (trace xs prior w call) (x : Eval W) (h : x w = .diverge trace) :
    supply call (x::xs) prior w = .diverge trace := by simp [supply,h,next]

-- Lowering a parsed node can't change where a nonlocal exit occurred.
theorem transport {J : Type} {b : Engine W J} {emit} (sig : Signal W)
    (l : ThorExpressions.Link a b emit) {t w code trace}
    (h : observe a t w = .leave code trace) :
    ThorExpressions.execute b sig (ThorExpressions.lower emit (compile t)) w =
      .leave code trace := by rw [lowered a sig l,h]

end ThorParsedOrder
