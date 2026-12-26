import ThorPrintBoundary

/- A resolved expression fragment can be a leaf of any larger program.
   Run the instruction recovered by the independent target reader, even
   when surrounded by calls or when the operand escapes before cleanup. -/
namespace ThorCompositePrint
open ThorCompositionPilot (World)
open ThorPrintExecution (Atom Apply Skip Cleanup intended lower parse recover)
open ThorPrintSyntax (Form Tok read tree)
open ThorHelperEffects (Act bind)
open ThorHelperCode (Runtime finish)
open ThorRenderExecution (Register evaluate execute)
open ThorExpressions (Pack Engine Sig Link Value)
set_option maxRecDepth 8192

structure Context where
  atom : Atom
  op : Apply
  skip : Skip
  release : Cleanup
  store : Register → Act World Pack

structure Fragment (A : Type) where
  sig : Sig
  env : Pack → Context
  order : List String
  expr : A

def render (f : Fragment Form) : Fragment (List Tok) :=
  ⟨f.sig,f.env,f.order,ThorPrintSyntax.print f.expr⟩

def original (rt : Runtime) (c : Context) (order : List String) (x : Form) :=
  evaluate rt (.scope (order.map c.release) (intended c.atom c.op c.skip x))

def decoded (c : Context) (order : List String) (ts : List Tok) := do
  let x ← read [] none [] ts
  return ThorRenderExecution.Code.unwind (order.reverse.map c.release) (← lower c.atom c.op c.skip x)

def printed (rt : Runtime) (c : Context) (order : List String) (ts : List Tok) :
    Act World Register :=
  match decoded c order ts with
  | none => fun w => .leave 1 w
  | some code => execute rt code

theorem parsed (rt c order x) :
    printed rt c order (ThorPrintSyntax.print x) = original rt c order x := by
  rw [original,← ThorRenderExecution.preserved]
  simp [printed,decoded,ThorPrintSyntax.roundtrip,ThorPrintExecution.decoded,ThorRenderExecution.emit]

-- The same semantics apply to independently delivered bytes when the
-- actual expression tree and cleanup order have survived serialization.
theorem bytes {raw order x} (ok : parse raw = some (order,tree x)) (rt c) :
    (recover c.atom c.op c.skip c.release raw).map (execute rt) =
      some (printed rt c order (ThorPrintSyntax.print x)) := by
  rw [parsed]
  exact ThorPrintExecution.execution ok _ _ _ _ _

def engine {A : Type} (action : Context → List String → A → Act World Register) :
    Engine World (Fragment A) :=
  ⟨Fragment.sig,fun f xs w =>
    if xs.map Value.ty == f.sig.args then
      let c := f.env xs
      finish f.sig.results 1 (bind (action c f.order f.expr w) c.store)
    else .leave 1 w⟩

theorem linked (rt) : Link (engine (original rt)) (engine (printed rt)) render := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro f xs w _ u ys h
    simp only [engine] at h
    split at h <;> try contradiction
    unfold finish at h
    split at h <;> try contradiction
    split at h <;> cases h
    exact beq_iff_eq.mp (by assumption)
  · intro f xs w
    simp only [engine,render,parsed]

end ThorCompositePrint
