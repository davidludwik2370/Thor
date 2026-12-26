import P3PackageSyntax

/- Resolve type names in the file that declared the body. Compute the
   instance closure from statically present calls, including both arms
   of a branch. A recursive call to the same instance adds no new work.
   Runtime recursion has no corresponding depth restriction. -/
namespace Production.Standard.Packages
open PartC Calls
set_option autoImplicit false

structure SourceDecl where
  file : Page
  scope : Index
  decl : Decl

def declarations (pages : List Page) (paths : Paths) : Option (List SourceDecl) := do
  let perFile ← pages.mapM fun file => do
    let names ← visible pages paths file
    pure (file.declarations.map (fun (_,d) => SourceDecl.mk file names d))
  let all := perFile.flatten
  guard (all.map (·.decl.symbol)).Nodup
  return all

structure Resolved where
  names : Types := []
  shapes : List Shape := []
  constants : Choice.Constants := []

def Resolved.inFile (r : Resolved) (scope : Index) : Catalogue :=
  let visibleTypes := scope.filterMap fun (key,d) =>
    (r.names.lookup d.symbol).map (key,·)
  let constants := scope.filterMap fun (key,d) =>
    (r.constants.lookup d.symbol).map (key,·)
  ⟨visibleTypes,r.shapes,constants,false,[],[]⟩

def defineType (known : Resolved) (d : SourceDecl) : Option Resolved := do
  let catalogue := known.inFile d.scope
  let name := d.decl.symbol
  let rhs := d.decl.rhs
  if rhs.head?.any (·.text == "struct") then
    let [_,body] := rhs | none
    guard (body.text == "{")
    let shape ← record catalogue name body.body
    return ⟨(name,.record shape)::known.names,shape::known.shapes,known.constants⟩
  if let some ty := catalogue.resolve rhs then
    return {known with names := (name,ty)::known.names}
  let value ← Choice.declare (← Predicate.eval catalogue d.file.weight rhs)
  return {known with constants := (name,value)::known.constants}

structure Recipe where
  header : Header
  names : Index
  catalogue : Catalogue
  predicates : Choice.Rows
  issues : List Cause

abbrev Recipes := List (String × Recipe)

-- A trailing type default is a declaration-time witness over earlier
-- parameters. Strip only its own comma and group. Preserve all sites
-- and use the file's intrinsic import, not a hardcoded spelling.
def resultSignature (catalogue : Catalogue) (d : SourceDecl) (row : List Node) :
    Option Header := do
  let name::a::b::kind::params::tail := row | none
  guard (name.id && kind.text == "proc" && params.text == "(" && d.decl.clauses.isNone)
  let input := if params.body.getLast?.any (·.text == ",") then params.body.dropLast else params.body
  let last ← (arguments input).getLast?
  let [sigil,key,colon,ty,assign,aliasName,dot,query,group] := last | none
  guard (sigil.text == "$" && key.id && colon.text == ":" && ty.text == "typeid" &&
    assign.text == "=" && d.file.intrinsic == some aliasName.text && dot.text == "." &&
    query.text == "result_type_of" && group.text == "(")
  let [callback,values] := group.body | none
  guard (callback.id && values.text == "(" && (d.scope.lookup key.text).isNone &&
    key.text != aliasName.text && !d.file.imports.any (·.qualifier == some key.text))
  let inputs ← (arguments values.body).mapM fun item => do
    let [x] := item | none
    guard x.id
    return x.text
  let prior := input.take (input.length - last.length)
  guard (prior.getLast?.any (·.text == ","))
  let runtime := prior.dropLast
  let (vars,env) ← parameters catalogue runtime
  guard (env.all (fun p => p.1 != key.text) && (vars.lookup key.text).isNone &&
    (inputs.all (fun x => (env.lookup x).isSome)) && !inputs.contains callback.text)
  let f ← env.lookup callback.text
  guard (f.ty.callable || !f.ty.concrete)
  let scope := {catalogue with names := (key.text,.formal key.text)::catalogue.names}
  let exposed := name::a::b::kind::Node.mk "(" params.site runtime::tail
  let h ← signature scope d.file.fmt d.file.weight exposed
  guard (h.result == some (.formal key.text))
  return {h with dependent := some ⟨key.text,key.site,span aliasName.site group.site,
    callback.text,inputs⟩}

def recipe (types : Resolved) (hasContracts : Bool) (d : SourceDecl) : Option (String × Recipe) := do
  let catalogue := {types.inFile d.scope with
    odinBounds := d.file.odinBounds, source := d.file.source, services := d.file.services}
  let (row,conditions) ← Predicate.detach d.decl.row
  let h ← signature catalogue d.file.fmt d.file.weight row hasContracts <|>
    resultSignature catalogue d row
  guard (conditions.isEmpty || h.poly)
  guard (d.decl.outcome.all fun name => (h.params.lookup name).isNone)
  let reserved := Library.reserved d.file.services ++ d.file.intrinsic.toList ++ d.file.imports.filterMap Edge.qualifier ++ d.scope.map Prod.fst
  guard ((h.params ++ h.resultVars).all fun param => !reserved.contains param.1)
  let key := d.decl.symbol
  return (key,⟨{h with symbol := key},d.scope,catalogue,conditions,[]⟩)

-- Read free names even if every call overrides the literal. This
-- fragment only accepts simple bodies without local binders or fields.
-- Defer those forms rather than misdiagnosing a shadowed name.
def freeNames (limit : Nat) (xs : List Node) : Option (List Node) := do
  match limit with
  | 0 => guard xs.isEmpty; return []
  | n+1 =>
    return (← xs.mapM fun x => do
      guard (![".",":","for","proc","fn","$","@"].contains x.text)
      if !x.body.isEmpty then freeNames n x.body
      else pure (if x.id then [x] else [])).flatten

def diagnoseDefault (outer nested : Header) (vars : Types) : Option (List Cause) := do
  let uses ← freeNames nested.weight nested.body
  let captured ← uses.filterM fun x => do
    if (nested.params.lookup x.text).isSome || (vars.lookup x.text).isSome then return false
    guard ((outer.params.lookup x.text).isSome)
    return true
  return captured.map fun x => ⟨"check","call-default",x.site,[]⟩

-- A trailing inline default has its own lexical frame. Its generic
-- parameters come from the earlier data groups. No local of the caller
-- or of the enclosing procedure enters that frame.
def declared (types : Resolved) (annotated : Bool) (d : SourceDecl) : Option Recipes := do
  if let some ordinary := recipe types annotated d then return [ordinary]
  let n::a::b::k::args::tail := d.decl.row | none
  guard (k.text == "proc" && d.decl.clauses.isNone)
  let last ← (arguments args.body).getLast?
  let name::sep::eq::kind::params::suffix := last | none
  guard (name.id && sep.text == ":" && eq.text == "=" &&
    kind.text == "proc" && params.text == "(" && suffix.getLast?.any (·.text == "{"))
  let earlier := args.body.take (args.body.length - last.length)
  let sig := earlier ++ [name,sep,kind,params] ++ suffix.dropLast
  let row := n::a::b::k::Node.mk "(" args.site sig::tail
  let parent ← recipe types annotated {d with decl := {d.decl with row := row}}
  let (vars,_) ← parameters parent.2.catalogue sig
  guard (!vars.isEmpty)
  let typesHere := {parent.2.catalogue with names := vars ++ parent.2.catalogue.names}
  let sub ← signature typesHere d.file.fmt d.file.weight (name::a::b::kind::params::suffix)
  let inputs := sub.params.filterMap fun (_,p) => match p.ty with
    | .formal key => some key
    | _ => none
  guard (sub.poly && vars.all (fun v => inputs.contains v.1))
  let reserved := Library.reserved d.file.services ++ d.scope.map Prod.fst ++ d.file.imports.filterMap Edge.qualifier
  guard (sub.params.all fun p => !reserved.contains p.1 && (vars.lookup p.1).isNone)
  let key := defaultKey parent.1
  let helper := {sub with symbol := key,decl := kind.site}
  let issues ← diagnoseDefault parent.2.header helper vars
  return [(parent.1,{parent.2 with issues}), (key,⟨helper,d.scope,parent.2.catalogue,[],[]⟩)]

def recipesFor (types : Resolved) (annotated : Bool) (ds : List SourceDecl) :
    Option Recipes := do
  let rs := (← ds.mapM (declared types annotated)).flatten
  guard (rs.map Prod.fst).Nodup
  return rs

def functions (all : Recipes) (scope : Index) : Table :=
  let visible := scope.filterMap fun (key,d) =>
    (all.lookup d.symbol).map (fun item => (key,item.header))
  visible ++ (all.filterMap fun (key,r) =>
    if privateDefault key then some (key,r.header) else none)

structure Use where
  atCall : Site
  symbol : String
  args : List Ty
  deriving DecidableEq

def Use.key (u : Use) := instanceKey u.symbol u.args

mutual
  def needs : Step → List Use
    | .generic site key args => [⟨site,key,args⟩]
    | .push (.pointer (some ⟨site,key,some args⟩)) => [⟨site,key,args⟩]
    | .short _ rhs | .required _ _ _ rhs | .candidate _ _ _ _ rhs | .retained _ rhs => calls rhs
    | .branch _ yes no => calls yes ++ calls no
    | .loop _ test body | .again _ test body => calls test ++ calls body
    | _ => []
  def calls : List Step → List Use
    | [] => []
    | s::rest => needs s ++ calls rest
end

namespace Query

-- An intrinsic is tied to its declaring import. A same-spelled field
-- or call through an unrelated namespace is not a type query.
def syntaxOf (file : Page) (d : Decl) : Option (Site × List Node) := do
  let [key,dot,name,args] := d.rhs | none
  guard (file.intrinsic == some key.text && dot.text == "." &&
    name.text == "result_type_of" && args.text == "(")
  return (span key.site args.site,args.body)

-- Use only signatures available in the current dependency round.
-- Reconsider blocked queries after another type has become available.
-- Do not require the bodies of unrelated or forward-declared routines.
def available (known : Resolved) (ds : List SourceDecl) : Recipes :=
  ds.filterMap fun d =>
    if d.decl.callable && d.decl.clauses.isNone then recipe known false d else none

-- Static call checking uses the real expression reader. The witness
-- instructions are inspected for generic uses, never sent to the
-- evaluator. An unresolved dependency is not a user diagnostic.
def inspect (known : Resolved) (all : Recipes) (d : SourceDecl)
    (args : List Node) : Option Expr := do
  let group::rev := args.reverse | none
  guard (group.text == "(")
  let key ← qualified rev.reverse
  let globals := functions all d.scope
  let h ← globals.lookup key
  guard (h.symbol != "main")
  let context : Check := ⟨globals,{h with pureFn := false},[],known.inFile d.scope,[],[]⟩
  let e ← expr context d.file.weight args
  guard (indexErrors e.code).isEmpty
  -- Call resolution has to validate all the constraints, even when the
  -- call does not otherwise demand an executable specialization.
  for u in calls e.code do
    let r ← all.lookup u.symbol
    let info ← specialize r.header u.args
    let catalogue := {r.catalogue with names := info.vars ++ r.catalogue.names}
    let violations ← Predicate.violations catalogue r.header.weight r.predicates
    guard violations.isEmpty
  return e

def recordAlias (known : Resolved) (name : String) (value : Expr) : Option Resolved := do
  let some ty := value.ty | none
  guard ty.concrete
  return {known with names := (name,ty)::known.names}

def alias (ds : List SourceDecl) (known : Resolved) (d : SourceDecl) : Option Resolved := do
  let (_,args) ← syntaxOf d.file d.decl
  let value ← inspect known (available known ds) d args
  recordAlias known d.decl.symbol value

end Query

-- Each successful round resolves at least one additional declaration.
-- The result carries layouts, type aliases and constants only. No
-- instructions for an unevaluated call enter the runtime or host plan.
def resolveTypes (all : List SourceDecl) : Nat → Resolved → List SourceDecl → Option Resolved
  | _,r,[] => some r
  | 0,_,_::_ => none
  | n+1,r,ds => do
    let (next,waiting) := ds.foldl (fun (done,rest) d =>
      match defineType done d <|> Query.alias all done d with
      | none => (done,d::rest)
      | some more => (more,rest)) (r,[])
    guard (waiting.length < ds.length)
    resolveTypes all n next waiting.reverse

def checkBody (all : Recipes) (r : Recipe) (h : Header) (vars : Types) : Option Function := do
  let fs := functions all r.names
  guard (vars.all (fun (k,_) => (fs.lookup k).isNone && !(Library.reserved r.catalogue.services).contains k))
  let catalogue := {r.catalogue with names := vars ++ r.catalogue.names}
  let errors ← Predicate.violations catalogue h.weight r.predicates
  let f ← Calls.check fs h catalogue
  return {f with errors := errors ++ (r.issues ++ f.errors)}

def instantiate (all : Recipes) (u : Use) : Option Function := do
  let r ← all.lookup u.symbol
  guard r.header.poly
  let instanceInfo ← specialize r.header u.args
  checkBody all r instanceInfo.head instanceInfo.vars

-- The key includes every concrete argument type. Two uses of the same
-- instance still have distinct sites, even though they share a body.
def requestsOf (fs : Calls.Package) := fs.flatMap fun f => calls f.2.code

def fresh (fs : Calls.Package) (uses : List Use) : List Use :=
  (uses.foldl (fun (seen,work) u =>
    if seen.contains u.key then (seen,work)
    else (u.key::seen,u::work)) (fs.map Prod.fst,[])).2.reverse

def closure (all : Recipes) : Nat → Calls.Package → List Use → Option Calls.Package
  | _,fs,[] => some fs
  | 0,_,_::_ => none
  | n+1,fs,us => do
    let batch ← us.mapM fun u => do pure (u.key,← instantiate all u)
    let next := fs ++ batch
    closure all n next (fresh next (requestsOf batch))

def slots (h : Header) :=
  (h.params.filterMap fun (_,p) => match p.ty with
    | .formal k => some k
    | _ => none).eraseDups ++ h.dependent.toList.map (·.name)

-- The derived type is not an independent choice. A variable callback
-- in this fragment has two scalar ports per input and result, and two
-- possible purity contracts. Only uses at actual call sites are built.
def instanceSpace (shapes : List Shape) (h : Header) :=
  let dataSlots := (slots h).length - h.dependent.toList.length
  let variants := match h.dependent with
    | none => 1
    | some d => 2 ^ (d.inputs.length + 2)
  (shapes.length+2) ^ dataSlots * variants

def capacity (shapes : List Shape) (all : Recipes) :=
  all.foldl (fun size (_,r) =>
    if r.header.poly then size + instanceSpace shapes r.header else size) 0

structure Linked where
  code : Calls.Package
  types : Resolved
  templates : Recipes

def elaborate (pages : List Page) (paths : Paths) : Option Linked := do
  let ds ← declarations pages paths
  let defs := ds.filter (!·.decl.callable)
  let r ← resolveTypes ds defs.length {} defs
  -- In an annotated project, defer permission for a slice-returning
  -- procedure to Contracts.bind. Unannotated wrappers need the typed
  -- callee and the evaluated parameter order to infer a promise.
  let annotated := ds.any (·.decl.clauses.isSome)
  let recipes ← recipesFor r annotated (ds.filter (·.decl.callable))
  guard (pages.all fun file => file.intrinsic.isNone ||
    file.declarations.any fun (_,d) => (Query.syntaxOf file d).isSome ||
      (recipes.lookup d.symbol).any (·.header.dependent.isSome))
  let roots ← (recipes.filter (!·.2.header.poly)).mapM fun (key,f) => do
    pure (key,← checkBody recipes f f.header [])
  let fs ← closure recipes (capacity r.shapes recipes) roots (fresh roots (requestsOf roots))
  guard (fs.map Prod.fst).Nodup
  -- Defer bodies that have no checked instance to the general rules.
  -- A type-only file can also have an unused fmt import.
  let exported := recipes.filter fun r => !privateDefault r.1
  guard (exported.all fun (k,_) => fs.any fun (_,f) => f.head.symbol == k)
  guard (pages.all fun file => !file.fmt || file.declarations.any fun (_,d) =>
    fs.any fun (_,g) => g.head.symbol == d.symbol && g.printed)
  -- Check the actual target of every request. A key collision or a
  -- missing definition must never redirect execution to another body.
  guard ((requestsOf fs).all fun u => (fs.lookup u.key).any fun f =>
    f.head.symbol == u.symbol && f.head.params.map (·.2.ty) == u.args)
  return ⟨fs,r,exported⟩

end Production.Standard.Packages
