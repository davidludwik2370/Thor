import ThorParsedLocal

/- Keep all operands, including non-executable ones. Evaluation projects
   the executable part, whereas resolution and specialization use the
   full form. Neither projection needs a second parse or a supplied AST. -/
namespace ThorParsedProgram
open ThorParsedTree ThorParsedPlan ThorParsedEval ThorParsedBodies ThorOccurrenceProject
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Form where
  | missing (i : Nat)
  | node (n : Node) (operands : Recipe Form)

def encode : Tree → Form
  | .missing i => .missing i
  | .node n cs => .node n (plan n (cs.map encode))

def fold {α : Type} (missing : Nat → α) (atNode : Node → Recipe α → α) : Form → α
  | .missing i => missing i
  | .node n (.strict pre xs post) => atNode n (.strict (pre.map (fold missing atNode))
      (xs.map (fold missing atNode)) (post.map (fold missing atNode)))
  | .node n (.replace pre x) => atNode n (.replace (pre.map (fold missing atNode)) (fold missing atNode x))
  | .node n (.gate b l r) => atNode n (.gate b (fold missing atNode l) (fold missing atNode r))
  | .node n (.choose g l r) => atNode n (.choose (fold missing atNode g) (fold missing atNode l)
      (fold missing atNode r))
  | .node n (.deferTo k xs) => atNode n (.deferTo k (xs.map (fold missing atNode)))

theorem fusion {α : Type} (miss : Nat → α) (atNode : Node → Recipe α → α) (n cs) :
    fold miss atNode (.node n cs) = atNode n (map (fold miss atNode) cs) := by
  cases cs <;> rw [fold] <;> rfl

def decode := fold Tree.missing (fun n xs => Tree.node n (original xs))
def code := fold (fun i => compile (.missing i)) instruction

theorem recovers (t : Tree) : decode (encode t) = t := by
  induction t using Tree.rec (motive_2 := fun cs => cs.map (decode ∘ encode) = cs) with
  | missing => rw [encode,decode,fold]
  | node n cs ih => rw [encode,decode,fusion,← natural,recovered,List.map_map]; rw [← decode,ih]
  | nil => rfl
  | cons x xs ih more => simp only [List.map_cons,Function.comp_apply,ih,more]

theorem evaluates (t : Tree) : code (encode t) = compile t := by
  induction t using Tree.rec (motive_2 := fun cs => cs.map (code ∘ encode) = cs.map compile) with
  | missing => rw [encode,code,fold]
  | node n cs ih => rw [encode,code,fusion,← natural,List.map_map,← code,ih,compile]
  | nil => rfl
  | cons x xs ih more => simp only [List.map_cons,Function.comp_apply,ih,more]

def atSite (a : File) (i : Nat) := encode (readTree a i)

variable {W : Type}
theorem expression {c : ThorFrontCatalog.Catalog} {f i : Nat} {h a}
    (pos : c.hs[f]? = some h) (seen : (project c)[f]? = some (f,h.source,.parsed a))
    (hi : i < (ThorFrontResolve.rows a.packet.1.input).length)
    (e : ThorExpressions.Engine W Task) (s : ThorExpressions.Signal W) :
    Matches a (ThorFrontResolve.rows a.packet.1.input) i (decode (atSite a i)) ∧
    ∀ t, Matches a (ThorFrontResolve.rows a.packet.1.input) i t →
      decode (atSite a i) = t ∧ ThorExpressions.evaluate e s (code (atSite a i)) = observe e t := by
  have m := parsed pos seen hi
  rw [atSite,recovers,evaluates,result]
  exact ⟨m,fun _ k => ⟨unique m k,congrArg (observe e) (unique m k)⟩⟩

theorem procedure {c : ThorFrontCatalog.Catalog} {f : Nat} {h a}
    (pos : c.hs[f]? = some h) (seen : (project c)[f]? = some (f,h.source,.parsed a))
    {site state d} (found : (site,state,some d) ∈ program a) :
    split (decode (atSite a site.2)) = some d ∧
    ∀ body, d.implementation = some body → decode (atSite a body.id) = body := by
  obtain ⟨_,_,_,_,_,all⟩ := declaration pos seen found
  obtain ⟨n,_,h⟩ := List.mem_map.mp found
  simp only [ThorParsedBodies.build,Prod.mk.injEq] at h
  constructor
  · rw [atSite,recovers,← h.1]; exact h.2.2
  · intro body b
    have m := all body b
    have hi : body.id < (ThorFrontResolve.rows a.packet.1.input).length := by
      cases m with
      | here _ _ row _ _ => exact (List.getElem?_eq_some_iff.mp row).choose
    rw [atSite,recovers]
    exact unique (parsed pos seen hi) m

end ThorParsedProgram
