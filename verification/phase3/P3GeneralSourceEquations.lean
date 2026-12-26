import P3GeneralMixedRule
import P3GeneralSourceTypeEquality

/- The source equations take typed operands in source order. A candidate
   dictionary is checked separately, so agreeing with its own choices
   supplies no evidence about a prescribed operation. -/
namespace Production.Standard.General.Source.Equations
open PartC Control
set_option autoImplicit false

variable {α : Type}

-- Fixed by the resolved constructor, target and binding environment.
-- A missing equation propagates even for an unexecuted child.
abbrev Rule (α : Type) :=
  Mixed.Owner → Occurrence → List Wiring.Pack → Wiring.Pack →
    List (Term α) → Option (Term α)

def component (cmd : Argv.Command) (rule : Rule α) : Wiring.Form → Option (Term α)
  | .atUse o ins out children =>
    if ins = children.map Wiring.output then do
      let owner ← Mixed.route cmd o
      rule owner o ins out (← children.mapM (component cmd rule))
    else none

-- Check positions once at the root. A child keeps its original
-- position during substitution and does not become a new root.
def meaning (cmd : Argv.Command) (rule : Rule α) (tree : Wiring.Form) :=
  if Mixed.positioned tree then component cmd rule tree else none

-- No quantifier over other declarations, other overloads, or operand
-- counts outside this occurrence. The same equation must work inside a
-- larger term, so it is a local law on terms, not on their final values.
def agrees (cmd : Argv.Command) (rule : Rule α) : NameRules.Clause α :=
  fun o ins out f => ∀ args, args.length = ins.length →
    ((Mixed.route cmd o).bind fun k => rule k o ins out args) =
      some (f.operation args)

variable {cmd : Argv.Command} {rule : Rule α} {basis : Mixed.Basis α}
  {files : List Frontend.Unit} {form : Wiring.Form} {tree : Node α}

def Specified (files : List Frontend.Unit) (cmd : Argv.Command)
    (rule : Rule α) (basis : Mixed.Basis α) (form : Wiring.Form) (tree : Node α) :=
  Mixed.Formed files cmd basis form tree ∧
    ∀ o d, Uses o tree → Mixed.atUse cmd basis o = some d →
      agrees cmd rule o d.inputs d.output d.fragment

private theorem orderedChildren (es : List (Wiring.Form × Node α))
    (ih : ∀ e ∈ es, component cmd rule e.1 = some (evaluate e.2)) :
    (es.map Prod.fst).mapM (component cmd rule) = some ((es.map Prod.snd).map evaluate) := by
  induction es with
  | nil => rfl
  | cons e es rest =>
    rw [List.map_cons,List.mapM_cons,ih e (by simp),rest (fun a ha => ih a (by simp [ha]))]
    rfl

theorem prescribed (h : Specified files cmd rule basis form tree) :
    meaning cmd rule form = some (evaluate tree) := by
  obtain ⟨⟨placed,typed⟩,valid⟩ := h
  rw [meaning,ite_eq_left placed]
  clear placed
  induction typed with
  | @node o f out es actual _ _ _ ih =>
    obtain ⟨d,pick,inEq,outEq,same⟩ := actual
    have atRoot : agrees cmd rule o (es.map (fun e => Wiring.output e.1)) out f := by
      intro args count
      rw [inEq,outEq,← same.2]
      exact valid o d .here pick args (count.trans (congrArg List.length inEq))
    have localEq := atRoot ((es.map Prod.snd).map evaluate) (by simp)
    have children := orderedChildren es (rule := rule) (cmd := cmd)
      (fun e h => ih e h fun _ _ used =>
        valid _ _ (.child (List.mem_map_of_mem h) used))
    rw [component,evaluate]
    rw [ite_eq_left (by simp [Function.comp_def])]
    cases found : Mixed.route cmd o with
    | none => simp [found] at localEq
    | some k =>
      rw [found] at localEq
      rw [children]
      simp [Function.comp_def] at localEq ⊢
      exact localEq

theorem replace {otherBasis : Mixed.Basis α} {other : Node α}
    (x : Specified files cmd rule basis form tree)
    (y : Specified files cmd rule otherBasis form other) : evaluate tree = evaluate other :=
  Option.some.inj ((prescribed x).symm.trans (prescribed y))

-- Instantiate lookup from the selected declaration and activation.
-- The enclosing substitutions select the binding. Reading the location
-- uses the declaration's own key, including its owning substitution.
def storage (cells : Occurrence → Option NameRules.Cell) (env : Resolved.Env α) : Rule α
  | .inherited .lookup,o,[],[(ty,.place addr write)],[] => do
    let cell ← cells o
    guard (ty = cell.type ∧ addr = cell.addressable ∧ write = cell.writable)
    return values [← Resolved.read env cell.key]
  | _,_,_,_,_ => none

theorem stored {o : Occurrence} {p answers names x cell slots ins out} {f : Fragment α}
    {cells : Occurrence → Option NameRules.Cell}
    (owner : Mixed.route cmd o = some (.inherited .lookup))
    (atDecl : cells o = some cell)
    (binds : NameRules.stored p answers names o.atSource x cell slots ins out f) :
    agrees cmd (storage cells slots) o ins out f := by
  obtain ⟨_,rfl,rfl,v,hit,equiv⟩ := binds
  intro args count
  obtain rfl := List.length_eq_zero_iff.mp count
  rw [owner,←equiv.2]
  simp [storage,atDecl,hit,NameRules.access,guard]

-- No caller can substitute a body just for a particular activation.
-- Apply this at every matched environment, including recursive calls.
theorem call {defs : Package.Declarations α} {bases : Package.Activation α → Mixed.Basis α}
    (ok : Package.Covered defs (fun a => Mixed.dictionary files cmd (bases a)))
    {a : Package.Activation α} {d} (found : defs a.key = some d)
    (use : Package.matched d a = some tree)
    (h : Specified files cmd rule (bases a) form tree) :
    ∃ body, Package.byRule ok a.key = some body ∧
      meaning cmd rule form = some (body a.atCall a.arguments a.serial) := by
  obtain ⟨xs,entered,rfl⟩ := Option.map_eq_some_iff.mp use
  rw [Package.sameTable,Package.canonical,found]
  refine ⟨_,rfl,?_⟩
  simpa only [Linking.Definition.activate,entered] using prescribed h

theorem start (p : Project α) {dom b}
    (ok : Prepared (Mixed.dictionary files cmd basis) dom b)
    {c} (atEntry : b c = some tree)
    (h : Specified files cmd rule basis form tree) :
    (selectAll p (Mixed.dictionary files cmd basis) b).entry c = meaning cmd rule form := by
  rw [agreeAll ok, prescribed h]
  simp [evaluateAll,atEntry]

end Production.Standard.General.Source.Equations
