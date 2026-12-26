import P3Instances

/- Type witnesses carry no executable code into the destination. A bad
   query still needs a diagnostic. Only reject a resolved direct call.
   Unsupported syntax, failed lookup and an incomplete declaration round
   delegate to the rest of the reference. -/
namespace Production.Standard.Packages.Query
open PartC Calls
set_option autoImplicit false

theorem erased (r : Resolved) (key : String) (e : Expr) (code : List Step) :
    recordAlias r key {e with code} = recordAlias r key e := rfl

theorem exactType {r name value result}
    (yes : recordAlias r name value = some result) :
    ∃ ty, value.ty = some ty ∧ ty.concrete ∧
      result = {r with names := (name,ty)::r.names} := by
  unfold recordAlias at yes
  cases present : value.ty with
  | none => simp [present] at yes
  | some ty =>
    simp [present,guard,Option.bind_eq_some_iff] at yes
    exact ⟨ty,rfl,yes.1,yes.2.symm⟩

theorem checked {ds known d result} (hit : alias ds known d = some result) :
    ∃ site args e ty, syntaxOf d.file d.decl = some (site,args) ∧
      inspect known (available known ds) d args = some e ∧
      e.ty = some ty ∧ ty.concrete ∧ result.names = (d.decl.symbol,ty)::known.names ∧
      result.shapes = known.shapes ∧ result.constants = known.constants := by
  simp only [alias,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨site,args⟩,read,e,ok,found⟩ := hit
  obtain ⟨ty,exactTy,concrete,rfl⟩ := exactType found
  exact ⟨site,args,e,ty,read,ok,exactTy,concrete,rfl,rfl,rfl⟩

def cause (site : Site) : Cause := ⟨"check","call-query",site,[]⟩

-- Resolve preceding type variables in argument order. A failed inference
-- alone is insufficient evidence of a type error. The primitive domains
-- below have no implicit conversion in either direction.
def incompatible (want got : Ty) : Bool :=
  (want == .bool && got == .int) || (want == .int && got == .bool)

def firstConflict (c : Check) : Types → List (Ty × List Node) → Option Site
  | _,[] => none
  | vars,(formal,nodes)::rest => do
    let e ← expr c c.here.weight nodes
    let got ← e.ty
    if let some expected := replaceTy vars formal then
      if incompatible expected got then return ← region nodes
    let next ← unify vars (formal,got)
    firstConflict c next rest

-- Only a required direct signature. Missing arguments are legal for
-- defaults, which are not in the signatures read by recipe.
def problem (r : Resolved) (ds : List SourceDecl) (d : SourceDecl) : Option Cause := do
  let (site,args) ← syntaxOf d.file d.decl
  let group::rev := args.reverse | none
  guard (group.text == "(")
  let key ← qualified rev.reverse
  let all := available r ds
  let globals := functions all d.scope
  let h ← globals.lookup key
  guard (h.symbol != "main")
  let parts := arguments group.body
  guard (parts.all fun part => !part.isEmpty &&
    !part.any (fun x => ["=", "..", "**"].contains x.text))
  if let some value := inspect r all d args then
    guard value.ty.isNone
    return cause site
  -- A trailing type may be supplied or inferred. A witness that failed
  -- to resolve is not by itself evidence of a bad runtime argument.
  guard h.dependent.isNone
  if parts.length != h.params.length then return cause site
  let here := {h with weight := d.file.weight,pureFn := false}
  let env : Check := ⟨globals,here,[],r.inFile d.scope,[],[]⟩
  let blame ← firstConflict env [] ((h.params.map (·.2.ty)).zip parts)
  return cause blame

-- For a project with one query we can diagnose a contradiction before
-- checking any declaration depending on its result. No guessed result
-- type is entered into the catalogue, even on this error path.
def rejection (c : Context) (q : Physical.Walk) (paths : Option Paths) : Option Cause := do
  let pages ← q.sources.mapM (page c)
  let ds ← declarations pages (← paths)
  let defs := ds.filter (!·.decl.callable)
  let (queries,others) := defs.partition fun d => (syntaxOf d.file d.decl).isSome
  let [d] := queries | none
  let r ← resolveTypes ds others.length {} others
  problem r ds d

def fallback (c : Context) (q : Physical.Walk) (paths : Option Paths)
    (rest : Flow.Plan) : Flow.Plan :=
  match rejection c q paths with
  | none => rest
  | some issue => .reject issue []

theorem unknown {c q paths} (miss : rejection c q paths = none) (rest : Flow.Plan) :
    fallback c q paths rest = rest := by simp [fallback,miss]

end Production.Standard.Packages.Query
