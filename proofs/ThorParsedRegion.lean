import ThorParsedControl

/- Assemble a procedure from the parsed occurrence, including the
   specialization's formal and result areas and all block locals. -/
namespace ThorParsedRegion
open ThorParsedOperand
open ThorParsedGraph (Entry)
open ThorParsedChecks (sheet)
open ThorInvokeFrame (Header)
open ThorElabLayout (ABI Position)
open ThorExpressions (Pack Value)
open ThorFrontCatalog (World)
open ThorFrontProject (Project)
open ThorHelperProgram (Op)
open ThorInvokeProgram (Procedure)
open ThorParsedWrite (size)
open ThorFrontExpr (localType)
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

structure Start where
  ctx : Context
  header : Header
  vars : Vars
  base : Nat
  body : Nat

def zero (p : Position) : Value :=
  ⟨localType p.field.ty,List.replicate p.field.size.cells 0⟩

def start (abi : ABI) (w : World) (es : List Entry) (project : Project)
    (e : Entry) : Option Start := do
  let u ← sheet w.catalog project e.1.proc.1
  let f ← ThorParsedFrame.frame false abi w es e
  let b ← w.bodies.find? (·.start == e.1.proc)
  let ps := (f.2.2.1.2.take b.fields.length)
  let args := ps.map zero
  let outs := f.2.2.2.2
  guard (ps.length == b.fields.length && outs.length == b.results.length)
  let results := (b.results.zip outs).map fun (o,p) =>
    ((p.field.name,(o.label.map (·.pos)).getD e.1.proc.2), zero p)
  let formals : Vars := (b.fields.zip ps).map fun ((pos,_),p) =>
    (pos,localType p.field.ty,p.cell,p.field.size.cells)
  let named : Vars := (b.results.zip outs).filterMap fun (o,p) =>
    o.label.map fun label => (label.pos,localType p.field.ty,size args+p.cell,p.field.size.cells)
  let body ← e.2.2.implementation
  let profile : ThorInvokePlan.Profile :=
    {args := args.map (·.ty),results := (outs.map zero).map (·.ty),
     pureFn := ThorParsedReview.fnAt u e.2.2.origin.site.2}
  return ⟨⟨abi,w,e.1.proc.1,u,[],[],[]⟩,{profile,cfg := abi.cfg,results},formals ++ named,
    size args + size (outs.map zero),body.id⟩

def assemble (s : Start) : Option (Procedure Op) := do
  let (locals,run) ← ThorParsedControl.body s.ctx s.body s.vars s.base
  return ⟨{s.header with locals},run⟩

theorem assembled {s p} (ok : assemble s = some p) :
    ThorParsedControl.body s.ctx s.body s.vars s.base = some (p.header.locals,p.body) ∧
    p.header.profile = s.header.profile ∧ p.header.results = s.header.results ∧
    p.header.cfg = s.header.cfg := by
  obtain ⟨⟨_,_⟩,h,v⟩ := Option.bind_eq_some_iff.mp ok
  cases v
  exact ⟨h,rfl,rfl,rfl⟩

open ThorInvokeProgram (src dst translate source target prepare compile)
open ThorHelperProgram (emit)
open ThorRegionExit (signal)

def left (rt lib ds l n cfg) := ThorExpressions.evaluate
  (src (ThorHelperProgram.source rt lib) (source (ThorHelperProgram.source rt lib) lib ds l n) cfg) signal
def right (rt lib ds l n cfg) := ThorExpressions.execute
  (dst (ThorHelperProgram.target rt lib)
    (target (ThorHelperProgram.target rt lib) lib (compile emit ds) l n) cfg) signal

theorem linked (rt lib ds l n cfg) : ThorRegionCode.Linked
    (left rt lib ds l n cfg) (right rt lib ds l n cfg)
    (ThorExpressions.lower (translate emit cfg)) :=
  ThorInvokeLink.region (ThorHelperProgram.supported rt lib) lib ds l n cfg

theorem pending {s p} (ok : assemble s = some p) (rt lib ds l n frame env depth fs w) :
    let g := ThorExpressions.lower (translate emit p.header.cfg)
    let srcBody := p.body frame
    let ev := left rt lib ds l n p.header.cfg
    let run := right rt lib ds l n p.header.cfg
    ThorParsedControl.body s.ctx s.body s.vars s.base = some (p.header.locals,p.body) ∧
    ThorRegionCode.execute env run depth (ThorRegionCode.lower g srcBody) fs w =
      ThorRegionExit.drain fs (ThorRegionCode.source env ev depth srcBody w) :=
  ⟨(assembled ok).1, ThorRegionCode.scheduled (linked ..) ..⟩

theorem nested {s p} (ok : assemble s = some p) (rt lib ds l n frame env w) :
    let g := ThorExpressions.lower (translate emit p.header.cfg)
    let stmt := p.body frame
    let a := ThorRegionProof.observe env (left rt lib ds l n p.header.cfg) stmt w
    let b := ThorRegionProof.delivered env (right rt lib ds l n p.header.cfg)
      (ThorRegionCode.lower g stmt) w
    p.header.profile = s.header.profile ∧ b = a ∧ ThorRegionProof.Stable b ∧
      (∀ r, ThorRegionProof.Completes b r ↔ ThorRegionProof.Completes a r) ∧
      (ThorRegionProof.Diverges b ↔ ThorRegionProof.Diverges a) ∧
      (ThorRegionProof.Infinite b ↔ ThorRegionProof.Infinite a) :=
  ⟨(assembled ok).2.1,ThorRegionProof.allDepths (linked ..) ..,ThorRegionProof.complete (linked ..) ..⟩
end ThorParsedRegion
