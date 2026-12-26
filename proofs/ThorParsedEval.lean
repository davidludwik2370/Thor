import ThorParsedPlan

/- A free expression over source-site operations. The next consumer must
   implement each remaining operation, including every postponed form.
   No fallback value is assigned to an unresolved form. Identifiers,
   operations and error sites are kept distinct even at equal spans. -/
namespace ThorParsedEval
open ThorParsedTree ThorParsedPlan ThorOccurrenceProject
open ThorExpressions (Source Engine Signal Pack Out Value evaluate next truth bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

inductive Task where
  | absent (id : Nat)
  | run (origin : Node)
  | postponed (phase : Phase) (origin : Node)
  deriving DecidableEq

abbrev Term := Source Task
def gather : List Term → Term
  | [] => .values []
  | x::xs => .pair x (gather xs)

def instruction (n : Node) : Recipe Term → Term
  | .strict _ xs _ => .apply (.run n) (gather xs)
  | .replace _ x => x
  | .choose g l r => .choose g l r
  | .gate b g x => .short b g x
  | .deferTo k _ => .apply (.postponed k n) (.values [])

def compile : Tree → Term
  | .missing i => .apply (.absent i) (.values [])
  | .node n cs => instruction n (plan n (cs.map compile))

variable {W : Type}
abbrev Eval (W : Type) := W → Out W

-- Independent source scheduling. Traverse inputs left-to-right using a
-- running argument accumulator. Do not visit either suppressed operand.
def supply (call : Pack → Eval W) : List (Eval W) → Pack → Eval W
  | [],vs,w => call vs w
  | x::xs,vs,w => next (x w) fun u more => supply call xs (vs ++ more) u

def visit (a : Engine W Task) (n : Node) : Recipe (Eval W) → Eval W
  | .strict _ inputs _ => supply (a.run (.run n)) inputs []
  | .replace _ x => x
  | .choose g l r => fun w => next (g w) fun u vs => (if truth vs then l else r) u
  | .gate b g x => fun w => next (g w) fun u vs =>
      if truth vs == b then .ok u [bit b] else x u
  | .deferTo k _ => a.run (.postponed k n) []

def observe (a : Engine W Task) : Tree → Eval W
  | .missing i => a.run (.absent i) []
  | .node n cs => visit a n (plan n (cs.map (observe a)))

variable (a : Engine W Task) (s : Signal W)

theorem collect (call : Pack → Eval W) (xs : List Term) (vs : Pack) (w : W) :
    next (evaluate a s (gather xs) w) (fun u more => call (vs ++ more) u) =
      supply call (xs.map (evaluate a s)) vs w := by
  induction xs generalizing vs w with
  | nil => simp [gather,evaluate,next,supply]
  | cons x xs ih =>
    simp only [gather,evaluate,List.map_cons,supply]
    cases evaluate a s x w with
    | leave | diverge => rfl
    | ok u more =>
      simp only [next]
      rw [← ih]
      cases evaluate a s (gather xs) u <;> simp [next,List.append_assoc]

theorem one (n p) :
    evaluate a s (instruction n p) = visit a n (ThorParsedPlan.map (evaluate a s) p) := by
  funext w
  cases p with
  | strict pre xs post =>
    simpa [instruction,evaluate,visit,ThorParsedPlan.map] using (collect a s (a.run (.run n)) xs [] w)
  | replace | gate | deferTo => rfl
  | choose g l r =>
    simp only [instruction,evaluate,visit,ThorParsedPlan.map]
    cases evaluate a s g w with
    | leave | diverge => rfl
    | ok _ vs => simp only [next]; split <;> rfl

theorem result (t) : evaluate a s (compile t) = observe a t := by
  induction t using Tree.rec (motive_2 := fun ts =>
      ts.map (evaluate a s ∘ compile) = ts.map (observe a)) with
  | missing i => rw [compile,observe]; rfl
  | node n xs ih => rw [compile,one,← natural,List.map_map,ih,observe]
  | nil => rfl
  | cons x xs ih more => simp only [List.map_cons,more,Function.comp_apply,ih]

theorem lowered {J : Type} {b : Engine W J} {emit}
    (l : ThorExpressions.Link a b emit) (t) :
    ThorExpressions.execute b s (ThorExpressions.lower emit (compile t)) = observe a t :=
  (ThorExpressions.preserved l s _).trans (result a s t)

theorem source {c : ThorFrontCatalog.Catalog} {f i : Nat} {h file}
    (pos : c.hs[f]? = some h) (seen : (project c)[f]? = some (f,h.source,.parsed file))
    {t} (m : Matches file (ThorFrontResolve.rows file.packet.1.input) i t)
    {J : Type} {b : Engine W J} {emit}
    (l : ThorExpressions.Link a b emit) :
    ThorExpressions.execute b s (ThorExpressions.lower emit (compile (readTree file i))) =
    observe a t := by
  have hi : i < (ThorFrontResolve.rows file.packet.1.input).length := by
    cases m with
    | here _ _ row _ _ => exact (List.getElem?_eq_some_iff.mp row).choose
  rw [unique (parsed pos seen hi) m]
  exact lowered a s l t

end ThorParsedEval
