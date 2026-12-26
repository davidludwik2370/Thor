import ThorParsedLift

/- Call plans are computed at occurrences. The callee is selected by
   the specialization key, and argument order stays in the source. -/
namespace ThorParsedCalls
open ThorParsedGraph (Entry)
open ThorFrontExpr (Indirect localType)
open ThorFrontApply (Use)
open ThorParsedTypes (key)
open ThorParsedRegion (Start start)
open ThorParsedOperand (Context Binding Values)
open ThorParsedChecks (location)
open ThorInvokePlan
open ThorFrontCatalog (World Body)
open ThorFrontProject (Project)
open ThorFrontInfer (Ty)
open ThorExpressions (Value)
open ThorElabLayout (ABI)
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def row (p : Project) (ctx : Context) (pos : ThorFrontFiles.Location) := do
  guard (pos.1 == ctx.file)
  let idx ← ThorFrontProject.fetch p ctx.file
  let [(i,_)] := ThorParsedTargets.callees
    idx pos.2 | none
  return i

def args (as : List ThorFrontInfer.Actual) : Option (List Actual) := do
  guard (as.all fun a => !a.spread)
  return as.map fun a => ⟨localType a.ty,a.label⟩

def fallback (es : List Entry) (abi : ABI) (b : Body) (k : ThorFrontApply.Key)
    (f : ThorFrontArguments.Field) (ty : Ty) : Option Default := do
  match f.mode with
  | .required => return .required
  | .variadic => none
  | .fallback pos =>
    if let some _ := b.captures.find? (·.handler.site == pos) then
      let child : ThorFrontApply.Key := ⟨pos,k.env⟩
      guard (es.any fun e => e.1 == child)
      return .constant (handle ty (key es child))
    let d ← b.fallbacks.find? (·.lo == pos.2)
    guard (pos.1 == b.start.1)
    let val ← ThorFrontConstant.eval k.env d.term
    let v := ThorParsedConstant.value val
    guard (ThorParsedConstant.fits abi.cfg v && ThorFrontConstant.fits ty val)
    let x ← ThorExpressionSlots.convert false abi.cfg.word ty ⟨v.ty,v.data⟩
    return .constant x

def fields (es : List Entry) (abi : ABI) (w : World) (k : ThorFrontApply.Key) (ts : List Ty) : Option (List Formal) :=
  do
    let b ← w.bodies.find? (·.start == k.proc)
    guard (b.fields.length == ts.length)
    (b.fields.zip ts).mapM fun ((_,f),ty) => do
      return Formal.mk f.name ty (← fallback es abi b k f ty)

def checked (i : Nat) (c : Call) : Option (Nat × Call) := do
  let q ← plan c
  guard (q.ops.all (fun op => op.2 != .missing))
  return (i,c)

theorem executable {i c p} (ok : checked i c = some p) :
    p = (i,c) ∧ ∃ q, plan c = some q ∧ (∀ op ∈ q.ops, op.2 ≠ .missing) ∧
      ∀ w xs, marshal w (some q) xs = bind w c xs := by
  obtain ⟨q,h,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,g,v⟩ := Option.bind_eq_some_iff.mp r
  cases v
  refine ⟨rfl,q,h,?_,fun w xs => h ▸ parameters w c xs⟩
  simp [guard] at g
  rintro ⟨t,_⟩ mem rfl
  exact g t mem

def direct (ctx : Context) (es : List Entry) (p : Project) (e : Entry) (u : Use) : Option (Nat × Call) := do
  let i ← row p ctx u.call.pos
  let k := ThorFrontApply.next e.1 u
  let child ← es.find? (·.1 == k)
  let callee ← start ctx.abi ctx.world es p child
  let profile := callee.header.profile
  let fs ← fields es ctx.abi ctx.world k profile.args
  checked i ⟨location ctx.file ctx.unit i,.direct (key es k),profile,fs,← args u.call.args,[]⟩

def indirect (p : Project) (ctx : Context) (v : Indirect) : Option (Nat × Call) := do
  let i ← row p ctx v.observed.callSite
  let h := v.handler
  let ts := h.inputs.map localType
  let profile : Profile := ⟨ts,h.outputs.map (localType ∘ ThorFrontCatalog.Output.ty),h.pureFn,0,0,[]⟩
  let fs := ts.zipIdx.map fun (t,j) => Formal.mk (toString j) t .required
  checked i ⟨location ctx.file ctx.unit i,.indirect (ThorFrontCallable.shape h),profile,fs,
    ← args v.arguments,[]⟩

def bindAll (ctx : Context) (es : List Entry) (p : Project) (e : Entry) : Option Binding := do
  let ds ← e.2.1.uses.mapM (direct ctx es p e)
  let vs ← e.2.1.via.mapM (indirect p ctx)
  guard ((ds ++ vs).map Prod.fst).Nodup
  return ds ++ vs

def handlerType (h : Profile) : Ty :=
  let marker := if h.pureFn then "fn:" else "proc:"
  .wrap (marker ++ toString h.args.length ++ "->" ++ toString h.results.length)
    (h.args.headD (.atom "void" false))

-- Resolve through the project table before constructing a procedure value.
-- A shadowing local of the same name must be read from its live frame.
def ref (ctx : Context) (es : List Entry) (p : Project) (i : Nat) : Option (Nat × Value) := do
  let r ← ctx.unit.w[i]?
  guard (r.kind == "Ident" || r.kind == "Selector")
  let dest ← ThorFrontProject.resolve ctx.world.catalog p (ctx.file,i)
  let loc ← ThorFrontProject.address p dest
  let b ← ctx.world.bodies.find? (·.owner.site == loc)
  let e ← es.find? fun a => a.1.proc == b.start && a.1.env.isEmpty
  let s ← start ctx.abi ctx.world es p e
  return (i,handle (handlerType s.header.profile) (key es e.1))

def references (ctx : Context) (es : List Entry) (p : Project) : Values :=
  (List.range ctx.unit.w.length).filterMap (ref ctx es p)

theorem origin {ctx es p i v} (read : (i,v) ∈ references ctx es p) :
    ∃ dest b e s, ThorFrontProject.resolve ctx.world.catalog p (ctx.file,i) = some dest ∧
      ThorFrontProject.address p dest = some b.owner.site ∧ b ∈ ctx.world.bodies ∧
      e ∈ es ∧ e.1.proc = b.start ∧ e.1.env = [] ∧ start ctx.abi ctx.world es p e = some s ∧
      ∀ xs, select (.indirect (handlerType s.header.profile)) (v::xs) = some (key es e.1,xs) := by
  obtain ⟨j,_,hit⟩ := List.mem_filterMap.mp read
  unfold ref at hit
  simp only [Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,dest,h,loc,eq,b,g,e,a,s,t,r⟩ := hit
  cases r
  have v : b.owner.site = loc := by simpa using List.find?_some g
  have u : e.1.proc = b.start ∧ e.1.env = [] := by simpa using List.find?_some a
  exact ⟨dest,b,e,s,h,v.symm ▸ eq,List.mem_of_find?_eq_some g,List.mem_of_find?_eq_some a,
    u.1,u.2,t,fun _ => dynamicTarget ..⟩
end ThorParsedCalls
