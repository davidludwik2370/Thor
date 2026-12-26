import P3GeneralSourceLifecycle

/- Obtain the executable interface from the same selected declaration
   identities as the body table. Keep the original module name, not the
   alias by which some other file imports it. Structural aliases have no
   nominal layout. Constants have no runtime entry. -/
namespace Production.Standard.General.Source.Raw.Process
open PartC (Callee Public)
open Sequence.Fold Check
set_option autoImplicit false
variable {s : Universe} {cmd : Argv.Command}

def typeName : Ground → Option String
  | .aggregate "struct" fields => do
    let parts ← fields.mapM fun f => do return f.1 ++ ":" ++ (← typeName f.2)
    return "struct{" ++ String.intercalate "," parts ++ "}"
  | .dynamic (.native "int") => some "[dynamic]int"
  | .slice elem => do return "[]" ++ (← typeName elem)
  | .fixed n elem => do return "[" ++ toString n ++ "]" ++ (← typeName elem)
  | t@(.native name) => do
    guard (name == "string" || (Body.scalarAbi t).isSome)
    return name
  | _ => none
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i mem
    have h := List.sizeOf_lt_of_mem mem
    have : sizeOf f.2 < sizeOf f := by cases f; simp; omega
    omega

abbrev Signature := String × String × List String × List String

structure Exports where
  function : Option Signature := none
  aliasName : Option (String × String) := none
  record : Option PartC.Layout := none

-- Internal slot identities include file and offset. Public signatures
-- use the nominal declaration in its own package, including through an
-- alias or a differently spelled import in the calling file.
def symbolOf (s : Universe) (d : Decl) : Option String := do
  let own ← Reference.Surface.Opened.unique s.project.units (·.path == d.unit.file.dir)
  let n := d.binder.entry.name
  return if own.name == "main" then n else own.name ++ "." ++ n

def publicType (s : Universe) (a : Catalog.Answers) (t : Ground) : Option String := do
  if let .pointer false elem := t then
    return "^" ++ (← publicType s a elem)
  if let .declared k := t then
    let (_,r) ← Types.rowOf (Types.definitions s a) t
    guard r.layout.isSome
    return ← symbolOf s (← declared s a k.1)
  typeName t

def publicLayout (s : Universe) (a : Catalog.Answers) (symbol : String) (r : Types.Row) :
    Option PartC.Layout := do
  let layout := (← r.layout).layout
  guard (r.columns.length == layout.fields.length)
  let fields ← (r.columns.zip layout.fields).mapM fun (f,(n,i,_)) => do
    guard (n == f.slot)
    return (f.name,i,← publicType s a f.type)
  return {layout with identity := symbol,fields}

-- A public template describes the declaration, never the first
-- instance seen at a call. Keep the two token lists of the original
-- signature and its trailing predicates. Include the entire signature
-- because a permission may precede the span of its parameter. Ignore
-- comments, byte offsets, the private body and the order of callers.
-- This is a symbolic public description. Types.scheme still resolves
-- the bindings in the defining scope for each application.
def writtenSignature (symbol : String) (d : Decl) (generic : Bool) : Option Signature := do
  let (sig,body) ← d.routine
  guard (Types.hasPoly sig == generic && sig.span.2 ≤ body.span.1)
  let tokens := (ThorFrontParse.join d.unit.pieces).filter fun token =>
    sig.span.1 ≤ token.pos && ThorFrontParse.finish token ≤ body.span.1
  let inside := tokens.takeWhile fun token => token.pos < sig.span.2
  let trailing := tokens.drop inside.length
  guard (!inside.isEmpty)
  return (symbol,if generic then "template" else "callback receiver",
    inside.map ThorFrontParse.txt,trailing.map ThorFrontParse.txt)

def template (symbol : String) (d : Decl) := writtenSignature symbol d true

def describeTemplate (symbol : String) (d : Decl) (visible checked : Bool) :
    Option Exports := do
  guard checked
  if visible then return {function := some (← template symbol d)}
  return {}

theorem oneTemplate {sym d output} (ok : describeTemplate sym d true true = some output) :
    ∃ sig, template sym d = some sig ∧ output.function = some sig := by
  cases h : template sym d <;> simp [describeTemplate,h,guard] at ok
  subst output
  exact ⟨_,rfl,rfl⟩

-- An uninstantiated callback has no selected outputs. Check the
-- declaration-site intrinsic and operand names, stopping the prefix
-- before the binder being introduced. Only a prior abstract type
-- variable can stand for an as-yet unknown callback. A concrete
-- callback must already accept the written application.
def symbolicDefault (read : Types.Reader) (bs : Types.Prefix) (expr : ThorFrontParse.Tree) :
    Option Unit := do
  let q ← Types.ungroup expr
  let .ok b ← Types.queryBinding read bs expr | none
  match b.meaning with
  | .target _ => discard (read.atPrefix bs q)
  | .value (.declared k) =>
    guard (bs.any fun t => match t.meaning with
      | .type (.declared key) => k == key && t.entry.site == key.1
      | _ => false)
    for arg in ← group (← Types.queryCall q) "args" do
      discard (read.atPrefix bs arg)
  | _ => none

-- An unused procedure template still needs a well-formed symbolic
-- signature. The body and where clauses belong to actual instances.
-- Never use this route to drop a purity, effect or transfer obligation.
def dormantHeader (s : Universe) (a : Catalog.Answers) (d : Decl) (tags : Tags) : Option Types.Prototype := do
  let (sig,_) ← d.routine
  guard (Types.hasPoly sig && !(← pureKind d.unit sig))
  guard (tags.policy.free.isNone && tags.contract.isEmpty && tags.hooks.isEmpty)
  let (bs,ps,rs) ← abstractFields s a d sig
  guard (!bs.isEmpty && (Types.defaultFault sig).isNone)
  let read := Types.signatureReader s a d.unit (Types.definitions s a) (constants s a a)
  for f in ← Types.formals sig do
    let ns ← group f "names"
    if ns.any (fun n => (header n).kind == "PolyType") then
      let [n] := ns | none
      guard (!(details f).promoted && (← Types.modifier d.unit n) == .inferred)
      if typeParameter f then
        guard (children (← child f "type")).isEmpty
        if let some expr := child f "default" then
          let key := site d.unit n
          guard (bs.any (·.entry.site == key))
          symbolicDefault read (bs.takeWhile (·.entry.site != key)) expr
      else guard (((header f).wire.roles.lookup "default").isNone)
    if let some ty := child f "type" then guard (Types.patterns ty).isSome
  Types.prototype d.unit sig ps rs

def publish (a : Catalog.Answers) (m : Member s cmd) : Option Exports := do
  let d ← declared s a m.key
  let symbol ← symbolOf s d
  let e := d.binder.entry
  let visible := e.visibility == Names.Visibility.external
  -- Startup.prepare checks every promise before extracting this ABI.
  -- A contract changes neither the symbol nor the calling convention.
  match m.code with
  | some r =>
    let h := r.proc.head
    -- A table's erased element type loses names and defaults just as
    -- a direct callback does. Retain the declared signature for both.
    let table := fun (t : Ground) => (Types.tableElement t).any fun e =>
      match e with | .callable .. => true | _ => false
    if Types.receivesCallback h || h.inputs.any (fun f => table f.param.type) ||
        h.outputs.any (fun r => table r.type || (Slot.arrow r.type).isSome) then
      if visible then return {function := some (← writtenSignature symbol d false)}
      return {}
    let ins ← h.inputs.mapM fun x => do
      if x.param.variadic then
        let .slice t := x.param.type | none
        return ".." ++ (← publicType s a t)
      publicType s a x.param.type
    let outs ← h.outputs.mapM fun x => publicType s a x.type
    let conv ← match h.convention with
      | "odin" => some "proc"
      | "contextless" => some "proc \"contextless\""
      | _ => none
    guard (!h.pureFn || !outs.isEmpty)
    if visible then return {function := some (symbol,conv,ins,outs)}
    return {}
  | none =>
    if (Types.inlineParent s a d).isSome then
      guard (!visible)
      return {}
    if (constants s a a m.key).isSome || nativeAlias s a m.key == some "soa_zip" then return {}
    let alias ← Types.definitions s a m.key
    if let .query := alias then return {}
    -- Use qualified declaration identities for group membership. A
    -- procedure alias or group introduces no additional executable body.
    if let .mixed hs := alias then
      let links ← hs.mapM fun h => do symbolOf s (← declared s a (Types.memberSite h))
      if visible then return {function := some (symbol,"proc group",links,[])}
      return {}
    if let .family hs := alias then
      let links ← hs.mapM fun h => do symbolOf s (← declared s a h.head.key.1)
      if visible then return {function := some (symbol,"proc group",links,[])}
      return {}
    if let .target h := alias then
      if h.head.key.1 == m.key then
        -- Publish the one declared interface, independent of the
        -- number of selected providers in the analyzed program.
        guard (Types.receivesCallback h.head && !m.more.isEmpty)
        if visible then return {function := some (← writtenSignature symbol d false)}
        return {}
      let target ← symbolOf s (← declared s a h.head.key.1)
      if visible then return {function := some (symbol,"proc alias",[target],[])}
      return {}
    if let .generic _ := alias then
      let checked := !m.more.isEmpty || s.computed.any fun c => c.2.checked.any (·.1 == m.key)
      return ← describeTemplate symbol d visible (checked || (dormantHeader s a d m.tags).isSome)
    if let .record key layout := alias then
      if key.1 == m.key then
        if visible then return {record := some (← publicLayout s a symbol (← Types.admitted layout))}
        return {}
    let ty ← match alias with
      | .procedure h => callbackName h.head
      | .tableType t h => do pure ((← tablePrefix t h) ++ (← callbackName h.head))
      | _ => publicType s a (← alias.ground)
    if visible then return {aliasName := some (symbol,ty)}
    return {}

-- A directory discovered on a syntactically present but inactive
-- edge cannot install hooks. The installed query service contributes
-- types only. The projection for output uses standard stdout. Imported
-- native helpers require a separate interface premise before projection.
def internal (p : Catalog.Project) (a : Catalog.Answers) (root : String) :=
  let units := p.units
  let arcs := Body.dependencies p a
  let live := units.foldl (fun seen _ => (seen ++ arcs.filterMap fun (x,y) =>
      if seen.contains x then some y else none).eraseDups) [root]
  units.all fun u => live.contains u.path && (u.path == root) == (u.name == "main") &&
    u.files.all fun f => (Catalog.present a f.imports).all fun imp =>
      units.any (·.identity == imp.owner) || p.libraries.any fun m =>
        ["thor:intrinsics","core:fmt","thor:format"].contains m.path && m.contents.identity == imp.owner

def expose (a : Catalog.Answers) (root : String) (ms : Members s cmd) : Option Public := do
  let modules := s.project.units.map Catalog.Unit.name
  guard (modules.Nodup && internal s.project a root)
  let xs ← ms.mapM (publish a)
  return ⟨modules,xs.filterMap Exports.record,xs.filterMap Exports.function,xs.filterMap Exports.aliasName⟩

theorem owner {a root ms api} (exposed : expose (s := s) (cmd := cmd) a root ms = some api) :
    internal s.project a root ∧ api.modules = s.project.units.map Catalog.Unit.name ∧
      ∃ xs, ms.mapM (publish a) = some xs ∧ api.types = xs.filterMap Exports.record ∧
        api.signatures = xs.filterMap Exports.function ∧ api.reflection = xs.filterMap Exports.aliasName := by
  simp only [expose,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at exposed
  obtain ⟨_,ok,xs,h,rfl⟩ := exposed
  simp [guard] at ok
  exact ⟨ok.2,rfl,xs,h,rfl,rfl,rfl⟩

-- First direct-call rule for programs with no host requests. It is
-- insufficient that a call *could* be kept at runtime. The staging
-- policy must actually rule out selecting the call for host execution.
def retained (m : Member s cmd) :=
  (allRows [m]).all fun r => !r.uses.any (·.operand.explicitJob) && r.targets.all fun d =>
    !Stage.enabled (Stage.mode cmd) d.head.pureFn &&
      (r.proc.head.convention != "contextless" || d.head.convention == "contextless")

theorem runtimeOnly {m : Member s cmd} {r d} (h : retained m)
    (routine : m.code = some r) (call : d ∈ r.targets) :
    Stage.enabled (Stage.mode cmd) d.head.pureFn = false := by
  have mem : r ∈ allRows [m] :=
    List.mem_append_left _ (List.mem_filterMap.mpr ⟨m,List.mem_cons_self,routine⟩)
  have all := List.all_eq_true.mp h r mem
  simpa using (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 d call)).1

end Production.Standard.General.Source.Raw.Process
