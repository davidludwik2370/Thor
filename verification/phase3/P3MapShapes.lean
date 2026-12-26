import P3MapProofs

/- Mapping contracts on a resolved fixed-arity callback. Use the same
   nominal types, result binders and specialization as an ordinary call.
   Only the integer instance is dispatched from raw calls at present. -/
namespace Production.Standard.Calls.Mapping
open PartC
set_option autoImplicit false

inductive Row where
  | action
  | element (ty : Ty)
  | record (explicitType : Option Shape) (fields : Types)
  deriving DecidableEq

def outputs (h : Header) : List Output :=
  if h.outputs.isEmpty then h.result.toList.map (fun t => ⟨t,none⟩) else h.outputs

def inferred (rs : List Output) : Types :=
  rs.zipIdx.map fun (r,i) =>
    ((r.binder.map Prod.fst).getD ("v" ++ toString i),r.ty)

def shape (cat : Catalogue) (rs : List Output) (specified : Option Ty) : Option Row := do
  guard (rs.all fun r => r.ty.concrete)
  match rs,specified with
  | [],none => return .action
  | [],some _ => none
  | [v],some ty =>
    guard (v.ty == ty)
    return .element ty
  | [v],none => return .element v.ty
  | _::_::_,some (.record ty) =>
    let fields ← cat.fields ty
    guard (fields.map Field.ty == rs.map Output.ty)
    return .record (some ty) (fields.map fun f => (f.key,f.ty))
  | _::_::_,some _ => none
  | _::_::_,none =>
    let fields := inferred rs
    guard (fields.map Prod.fst).Nodup
    return .record none fields

-- A one-field struct is still a whole job for a unary callback.
-- In the spread case positions come from declaration order, not names.
def arguments (cat : Catalogue) (job : Ty) (arity : Nat) : Option (List Ty) := do
  if arity == 1 then return [job]
  let .record s := job | none
  let fields ← cat.fields s
  guard (fields.length ≤ arity)
  return fields.map Field.ty

structure Contract where
  spread : Bool
  supplied : List Ty
  omitted : List String
  row : Row
  deriving DecidableEq

-- Shape calculation never invokes a callback or evaluates a default.
-- The actual invocation must evaluate omitted defaults on each job.
def signature (cat : Catalogue) (job : Ty) (h : Header) (specified : Option Ty) :
    Option Contract := do
  let args ← arguments cat job h.params.length
  let rest := h.params.drop args.length
  guard (rest.all (fun p => (h.defaults.lookup p.1).isSome))
  let vars ← h.bindTypes args
  let extra ← rest.mapM (fun p => replaceTy vars p.2.ty)
  let inst ← specialize h (args ++ extra)
  let row ← shape cat (outputs inst.head) specified
  return ⟨h.params.length != 1,args,rest.map Prod.fst,row⟩

theorem whole (cat : Catalogue) (ty : Ty) : arguments cat ty 1 = some [ty] := by rfl

theorem labels (rs : List Output) : (inferred rs).map Prod.snd = rs.map Output.ty := by
  simp only [inferred,List.map_map]
  change rs.zipIdx.map (Output.ty ∘ Prod.fst) = _
  rw [← List.map_map,List.zipIdx_map_fst]

-- The specialization admitted in the ordinary interpreter above has
-- precisely this input and output policy even for a renamed override.
theorem scalar (cat : Catalogue) (specified : Option Ty)
    (ok : specified = none ∨ specified = some .int) :
    ∃ a, Series.Op.pmap.callback = some a ∧
      arguments cat .int a.inputs.length = some (a.inputs.map Port.type) ∧
      shape cat (a.result.toList.map fun t => ⟨t.type,none⟩) specified = some (.element .int) := by
  rcases ok with rfl | rfl <;> exact ⟨_,rfl,rfl,rfl⟩

-- Relate the worker machine to the normalized allocation specification.
-- A rejected outer result never produces a schedule, whereas missing
-- work or task storage can still produce every result on the caller.
def normalized (r : ThorHelperWorkers.Request) (n w : Nat) : Resources :=
  ⟨r.cores,r.threads,ThorHelperWorkers.descriptors r n,ThorHelperWorkers.pending r w,r.created⟩

theorem planned {r : ThorHelperWorkers.Request} {n w : Nat}
    (initial : ThorHelperWorkers.count r = some n) (outer : r.nested = false) :
    ThorHelperWorkers.dispatch r = some w ↔
      ThorHelperWorkers.output r ∧ count r.count r.requested (normalized r n w) = some w := by
  rw [ThorHelperWorkers.planned initial]
  cases h : ThorHelperWorkers.output r <;> simp [count,normalized,outer]

theorem positioned {α : Type} {r : ThorHelperWorkers.Request} {n w log}
    (initial : ThorHelperWorkers.count r = some n) (outer : r.nested = false)
    (result : ThorHelperWorkers.output r)
    (computed : count r.count r.requested (normalized r n w) = some w)
    (run : ThorSchedule.Run (ThorHelperWorkers.bank r w) log) (rows : Nat → α) :
    (log.filterMap ThorSchedule.index).Nodup ∧
    ThorHelperWorkers.collect r.count rows log = ((List.range r.count).map rows).map some := by
  have accepted := (planned initial outer).mpr ⟨result,computed⟩
  obtain ⟨_,_,once,inOrder,_⟩ := ThorHelperWorkers.execution rows accepted run
  exact ⟨once,inOrder⟩

end Production.Standard.Calls.Mapping
