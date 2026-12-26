import ThorElabCall

/- Derive result slots and procedure images for a graph of instantiations.
   Edges may point forward, backward or to the current instance. Elaboration
   never invokes a body to discover its result layout. -/
namespace ThorElabProgram
open ThorElabSpecialize
open ThorElabFields (Table Decl measure assemble)
open ThorElabRank (Choice)
open ThorElabLayout (ABI)
open ThorInvokePlan (Call Meta)
open ThorInvokeFrame (Header Layout)
open ThorInvokeProgram (Program Procedure prepare compile Term)
open ThorInvokeHistory (observe run Completes Diverges Stable)
open ThorInvokeLink (scalar)
open ThorExpressionOps (Op)
open ThorExpressions (Value Pack)
open ThorFrontInfer (Ty)
open ThorTyped (Key)
open ThorLocalTyping (Id)
set_option maxHeartbeats 2500000

def zeros (abi : ABI) (t : Table) : List Id → List Ty → Option (List (Id × Value))
  | [],[] => some []
  | n::ns,x::xs => do
    let z ← measure abi t x
    return (n,⟨x,List.replicate z.cells 0⟩) :: (← zeros abi t ns xs)
  | _,_ => none

theorem initialized {abi t ids ts vs} (ok : zeros abi t ids ts = some vs) :
    vs.map Prod.fst = ids ∧ vs.map (fun x => x.2.ty) = ts ∧
    ∀ p ∈ vs, ∃ z, measure abi t p.2.ty = some z ∧ p.2.cells = List.replicate z.cells 0 := by
  induction ids generalizing ts vs with
  | nil => cases ts <;> simp [zeros] at ok; subst vs; simp
  | cons n ns ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      simp only [zeros,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨z,known,more,h,rfl⟩ := ok
      obtain ⟨a,b,c⟩ := ih h
      refine ⟨by simp [a],by simp [b],?_⟩
      intro p mem
      rcases List.mem_cons.mp mem with rfl | prev
      · exact ⟨z,known,rfl⟩
      · exact c _ prev

def header (abi : ABI) (t : Table) (s : Spec) (ns : List Id) : Option Header := do
  let vs ← zeros abi t ns s.abi.results
  return {profile := s.abi,cfg := abi.cfg,results := vs}

theorem valid {abi t s ids h} (ok : header abi t s ids = some h) {args : Pack}
    (typed : args.map Value.ty = s.abi.args) :
    h.profile = s.abi ∧ h.results.map Prod.fst = ids ∧ h.valid args = true := by
  simp [header,Option.bind_eq_some_iff] at ok
  obtain ⟨vs,z,rfl⟩ := ok
  exact ⟨rfl,(initialized z).1,by simp [Header.valid,typed,(initialized z).2.1]⟩

abbrev Body := Layout → ThorRegionCode.Stmt (Term Op)
structure Instance where
  spec : Spec
  ids : List Id
  body : Body
  -- 8.8 derives this from the specialized result obligations.
  ownsResult : Bool := false

def instanceOf (e : Effects) (known : List (Nat × Key)) (c : Choice) (body : Spec → Body) :
    Instance :=
  let s := specialize e known c
  ⟨s,(c.decl.results.map Prod.fst).zipIdx,body s,false⟩

def registry (ds : List Instance) := ds.map Instance.spec

def install (abi : ABI) (t : Table) (r : Registry) (d : Instance) :
    Option (Key × Procedure Op) := do
  let k ← address r d.spec
  let h ← header abi t d.spec d.ids
  return (k,⟨{h with promoted := d.spec.abi.pureFn && d.ownsResult},d.body⟩)

def link (native : Bool) (abi : ABI) (base : Table) (types : List Decl) (ds : List Instance) :
    Option (Program Op) := do
  guard (registry ds).Nodup
  let t ← assemble native abi base types
  ds.mapM (install abi t (registry ds))

theorem image (abi t types ds) : link true abi t types ds = link false abi t types ds := by
  simp only [link,ThorElabFields.nested]

theorem targetOf {r abi t d k proc} (ok : install abi t r d = some (k,proc)) :
    entry r k = some d.spec ∧ proc.header.profile = d.spec.abi ∧ proc.body = d.body := by
  simp only [install,header,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,addr,_,⟨_,_,rfl⟩,rfl,rfl⟩ := ok
  exact ⟨resolves addr,rfl,rfl⟩

theorem contains {abi r t ds prog k p} (ok : List.mapM (install abi t r) ds = some prog)
    (hit : ThorInvokeProgram.resolve k prog = some p) :
    ∃ d ∈ ds, install abi t r d = some (k,p) := by
  induction ds generalizing prog with
  | nil => simp at ok; subst prog; contradiction
  | cons a ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨i,proc,h,tail,more,rfl⟩ := ok
    by_cases eq : i = k
    · subst i; simp [ThorInvokeProgram.resolve] at hit
      subst proc; exact ⟨a,by simp,h⟩
    · simp [ThorInvokeProgram.resolve,eq] at hit
      obtain ⟨d,m,x⟩ := ih more hit
      exact ⟨d,List.mem_cons_of_mem _ m,x⟩

theorem faithful {abi t types ds prog k p s}
    (ok : link true abi t types ds = some prog)
    (addr : address (registry ds) s = some k)
    (hit : ThorInvokeProgram.resolve k prog = some p) :
    p.header.profile = s.abi ∧
    ∃ d ∈ ds, d.spec = s ∧ p.body = d.body := by
  simp only [link,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,h⟩ := ok
  obtain ⟨d,m,done⟩ := contains h hit
  obtain ⟨x,y,z⟩ := targetOf done
  have eq := Option.some.inj (x.symm.trans (resolves addr))
  exact ⟨by rw [y,eq],d,m,eq,z⟩

-- Successful installation supplies code at every registered address.
-- In particular a hit in the registry cannot degrade to "missing body".
theorem present {r abi t ds prog s k}
    (ok : List.mapM (install abi t r) ds = some prog)
    (mem : s ∈ registry ds) (addr : address r s = some k) :
    ∃ d, ThorInvokeProgram.resolve k prog = some d := by
  induction ds generalizing prog with
  | nil => contradiction
  | cons a ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨i,p,h,tail,more,rfl⟩ := ok
    by_cases eq : i = k
    · subst i; exact ⟨p,by simp [ThorInvokeProgram.resolve]⟩
    · simp only [registry,List.map_cons,List.mem_cons] at mem
      rcases mem with e | rest
      · simp only [install,bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,u,_,_,rfl,_⟩ := h
        rw [e] at addr
        exact (eq (Option.some.inj (u.symm.trans addr))).elim
      · simpa [ThorInvokeProgram.resolve,eq] using ih more rest

theorem delivered {abi t types ds prog k s}
    (ok : link true abi t types ds = some prog)
    (addr : address (registry ds) s = some k) :
    ∃ p, ThorInvokeProgram.findCode k (compile (fun _ => id) prog) =
        some (ThorInvokeProgram.emit (fun _ => id) p) ∧
      p.header.profile = s.abi ∧ ∃ d ∈ ds, d.spec = s ∧ p.body = d.body := by
  have built := ok
  simp only [link,bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,ready⟩ := built
  obtain ⟨p,hit⟩ := present ready (registered.mp addr).1 addr
  exact ⟨p,by rw [ThorInvokeProgram.dispatch,hit]; rfl,faithful ok addr hit⟩

-- A closed call derives the procedure, type arguments, logical address,
-- saved parameter pack and declaration defaults before executing 8.6.
structure Request where
  scope : ThorLocalTyping.Scope
  catalog : ThorElabCall.Catalog
  name : String
  explicit : ThorFrontInfer.Bindings
  actuals : List ThorFrontInfer.Actual
  site : ThorTyped.Site
  effects : Key → Effects
  statics : Choice → List (Nat × Key)
  defaults : Spec → ThorElabCall.Defaults
  original : Meta
  pack : ThorElabCall.Bundle
  saved : ThorElabCall.Saved

def start (native : Bool) (r : Registry) (q : Request) : Option (Call × Pack) := do
  let c ← ThorElabCall.select native q.scope q.catalog q.name q.explicit q.actuals
  let e := q.effects c.decl.origin
  let known := q.statics c
  let call ← ThorElabCall.direct r e known q.site (q.defaults (specialize e known c)) q.original c
  return (call,← ThorElabCall.arguments native q.pack q.saved c)

theorem launch (r q) : start true r q = start false r q := by
  simp only [start,ThorElabCall.selected,ThorElabCall.regroup]

def program (native : Bool) (abi t types ds q) := do
  let prog ← link native abi t types ds
  let (c,xs) ← start native (registry ds) q
  return (prog,c,xs)

theorem elaboration (abi t types ds q) :
    program true abi t types ds q = program false abi t types ds q := by
  simp only [program,image,launch]

theorem composition {abi t types ds q prog c xs}
    (src : program false abi t types ds q = some (prog,c,xs)) (lib w) :
    program true abi t types ds q = some (prog,c,xs) ∧
    let a := observe (scalar false lib) lib prog c xs w
    let b := run (scalar true lib) lib (compile (fun _ => id) prog) (prepare c) xs w
    b = a ∧ Stable b ∧ (∀ r, Completes b r ↔ Completes a r) ∧
      (Diverges b ↔ Diverges a) ∧ (Diverges b ↔ ¬ ∃ r, Completes b r) :=
  ⟨by rw [elaboration,src],ThorInvokeLink.canonical lib prog c xs w⟩

end ThorElabProgram
