import ThorFrontResults
import ThorFrontFlow

/- Expression projection for the closed package checker. The parser reduces
   types bottom up, while reporting operator spans in native preorder. -/
namespace ThorFrontExpr
open ThorInput (Token Tokens identifier digit)
open ThorFrontFiles ThorFrontInfer ThorFrontDispatch ThorFrontCatalog ThorFrontApply
open ThorFrontRead (str tok nextTo boolean)

open ThorFrontCallable

structure Context where
  world : World
  body : Body
  key : Key

structure Env where
  scope : ThorFrontScope.Scope
  sites : List (String × Nat)
  handlers : List (Nat × Handler)
  frozen : List Nat

def enter (e : Env) : Env := {e with scope := ThorFrontScope.enter e.scope}

def localType : Ty → Ty
  | .atom n _ => .atom n false
  | t => t

def bindLocal (e : Env) (x : Token) (ty : Ty) : Option Env := do
  let inner ← ThorFrontScope.declare e.scope (str x) (localType ty)
  return ⟨inner,(str x,x.pos)::e.sites,e.handlers,e.frozen⟩

theorem fresh {e x ty inner} (h : bindLocal e x ty = some inner) :
    ThorFrontScope.resolve inner.scope (str x) = some (localType ty) ∧
    inner.sites.lookup (str x) = some x.pos := by
  simp [bindLocal,Option.bind_eq_some_iff] at h
  obtain ⟨scope,ok,rfl⟩ := h
  exact ⟨(ThorFrontScope.shadows ok).1,by simp⟩

structure Fact where
  lo : Nat
  hi : Nat
  kind : String
  op : String
  ty : String
  deriving Repr, DecidableEq

def resultsAt (kind : String) (pos : Nat) (rs : List Output) : List Fact :=
  if rs.length > 1 || rs.any (·.label.isSome) then
    rs.zipIdx.map fun (r,i) => ⟨pos,i,kind,(r.label.map str).getD "_",render r.ty⟩
  else []

structure Indirect where
  handler : Handler
  symbol : Location
  arguments : List Actual
  observed : Observation
  deriving Repr, DecidableEq

def validPlan (k : Key) (i : Indirect) :=
  decide (invoke i.handler (renderEnv k.env) i.observed.callSite i.symbol i.arguments = some i.observed)

structure Trace where
  uses : List Use := []
  facts : List Fact := []
  refs : List (Nat × Location) := []
  via : List Indirect := []
  flow : ThorFrontFlow.Code := .skip
  deriving Repr, DecidableEq

def join (x y : Trace) : Trace :=
  ⟨x.uses ++ y.uses,x.facts ++ y.facts,x.refs ++ y.refs,x.via ++ y.via,ThorFrontFlow.thenDo x.flow y.flow⟩

structure Value where
  lo : Nat
  hi : Nat
  ty : Ty
  trace : Trace := {}
  extra : List Ty
  callback : Option (Handler × ThorFrontFlow.Source)

def single (v : Value) := v.extra.isEmpty && v.ty != .atom "void" false

def wrap (kind op : String) (lo hi : Nat) (ty : Ty) (tr : Trace) : Value :=
  ⟨lo,hi,ty,{tr with facts := ⟨lo,hi,kind,op,render ty⟩::tr.facts},[],none⟩

def stop (t : Token) := t.pos + t.text.length

def fields (w : World) (ty : Ty) : Option Params := do
  let fs ← ThorFrontStructure.fields w.records ty
  return fs.map fun f => (f.name,f.ty)

def memberFact (base : Value) (name : Token) (hit : ThorFrontStructure.Hit) : Fact :=
  ⟨base.lo,stop name,"Member",String.intercalate "." hit.path,render base.ty⟩

def projectField (w : World) (base : Value) (name : Token) : Option Value := do
  let hit ← ThorFrontStructure.select w.records base.ty (str name)
  let tr := {base.trace with facts := memberFact base name hit :: base.trace.facts}
  return wrap "Selector" "." base.lo (stop name) hit.ty tr

theorem fieldOrigin {w v name out} (h : projectField w v name = some out) :
    ∃ hit, ThorFrontStructure.Route w.records (str name) v.ty hit ∧
      (∀ other, ThorFrontStructure.Route w.records (str name) v.ty other → other = hit) ∧
      out.ty = hit.ty ∧ memberFact v name hit ∈ out.trace.facts ∧
      out.trace.uses = v.trace.uses ∧ out.lo = v.lo ∧ out.hi = stop name := by
  simp only [projectField,bind,Option.bind_eq_some_iff] at h
  obtain ⟨hit,found,eq⟩ := h
  cases eq
  obtain ⟨route,only⟩ := ThorFrontStructure.unique found
  exact ⟨hit,route,only,rfl,.tail _ (.head _),rfl,rfl,rfl⟩

def variantNames (w : World) (ty : Ty) : Option (List String) := do
  let .atom key false := ty | none
  guard (key.startsWith "enum@")
  let d ← w.catalog.ds.find? fun d => active w.catalog.flags d.path &&
    (enumeration d).any (·.1 == key)
  return (← enumeration d).2

def projectVariant (w : World) (base : Value) (name : Token) (ty : Ty) : Option Value := do
  let ns ← variantNames w ty
  guard (ns.contains (str name))
  let fact := Fact.mk base.lo (stop name) "Variant" (str name) (render ty)
  return wrap "Selector" "." base.lo (stop name) ty
    {base.trace with facts := fact :: base.trace.facts}

theorem declaredVariant {w base name ty out}
    (ok : projectVariant w base name ty = some out) :
    ∃ ns, variantNames w ty = some ns ∧ str name ∈ ns ∧ out.ty = ty := by
  simp [projectVariant,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨ns,h,mem,rfl⟩ := ok
  exact ⟨ns,h,mem,rfl⟩

def projectArray (base : Value) (name : Token) (k : String) (t : Ty) : Option Value := do
  let len := (← ThorFrontConstant.decimal (ThorInput.word k).tail.dropLast).toNat
  guard (k == "[" ++ toString len ++ "]")
  let indices ← (str name).toList.mapM ThorFrontStructure.component
  let ty ← ThorFrontStructure.swizzle len indices t
  let fact := Fact.mk base.lo (stop name) "Swizzle" (str name) (render base.ty)
  return wrap "Selector" "." base.lo (stop name) ty
    {base.trace with facts := fact :: base.trace.facts}

def projection (w : World) (v : Value) (name : Token) : Option Value :=
  match v.ty with
  | .wrap "type:" t => projectVariant w v name t
  | .wrap k t => if k.startsWith "[" then projectArray v name k t else projectField w v name
  | _ => projectField w v name

def elem (ty : Ty) : Option Ty := do
  let .wrap k t := underlying ty | none
  guard (k.startsWith "[")
  return t

def intTy (t : Ty) := match underlying t with
  | .atom n _ => numeric n && !floating n
  | _ => false

def booleanTy : Ty := .atom "bool" false
def isBool (ty : Ty) := localType (underlying ty) == booleanTy
def number (ty : Ty) := numeric (render (localType (underlying ty)))

def combine (a b : Ty) : Option Ty := do
  guard ((concrete a b).isSome || (concrete b a).isSome)
  if let .atom _ true := a then return b
  return a

def resultType (op : String) (a b : Value) : Option Ty := do
  guard (single a && single b)
  if ["<<",">>"].contains op then
    guard (intTy a.ty && intTy b.ty)
    return a.ty
  let t ← combine a.ty b.ty
  if ["%","%%","|","~","&","&~"].contains op then guard (intTy t)
  let result ← if ["&&","||"].contains op then do
      guard (isBool t)
      pure booleanTy
    else if ["==","!=","<","<=",">",">="].contains op then some booleanTy
    else do
      guard (number t)
      pure t
  return result

def binary (op : String) (a b : Value) : Option Value := do
  let result ← resultType op a b
  return wrap "Binary" op a.lo b.hi result (join a.trace b.trace)

theorem bothOperands {op a b v} (ok : binary op a b = some v) :
    v.trace.uses = a.trace.uses ++ b.trace.uses ∧
    v.trace.refs = a.trace.refs ++ b.trace.refs ∧
    v.trace.facts = ⟨a.lo,b.hi,"Binary",op,render v.ty⟩ ::
      (a.trace.facts ++ b.trace.facts) := by
  simp only [binary,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,eq⟩ := ok
  cases eq
  exact ⟨rfl,rfl,rfl⟩

open ThorFrontConstant (operator)

abbrev Parse := Nat → Tokens → Option (Value × Tokens)

structure Arg where
  label : Option String
  spread : Bool
  value : Value

def item (parse : Parse) (ts : Tokens) : Option (Arg × Tokens) := do
  let (label,next) := match ts with
    | a::b::c::rest =>
      if identifier a.text && tok b "=" && !(tok c "=" && nextTo b c) then
        (some (str a),c::rest) else (none,ts)
    | _ => (none,ts)
  let (spread,start) := match next with
    | a::b::xs => if tok a "." && tok b "." && nextTo a b then (true,xs) else (false,next)
    | _ => (false,next)
  let (v,r) ← parse 0 start
  guard (single v)
  return (⟨label,spread,v⟩,r)

def arguments (parse : Parse) (close : String) : Tokens → Option (List Arg × Token × Tokens)
  | [] => none
  | t::ts => do
    if tok t close then return ([],t,ts)
    let parser := fun xs => item parse xs
    let (args,tail) ← ThorFrontRead.commaList close parser (ts.length+1) (t::ts)
    let last ← (t::ts)[ts.length-tail.length]?
    return (args,last,tail)

def construct (w : World) (ty : Ty) (args : List Arg) : Option Unit := do
  guard (args.all (fun a => !a.spread))
  if let .wrap k t := underlying ty then
    guard (k == "[]" || k == "[dynamic]" || (k.startsWith "[" &&
      (args.isEmpty || k == "[" ++ toString args.length ++ "]")))
    guard (args.all fun a => a.label.isNone && (concrete t a.value.ty).isSome)
    return ()
  if let .mapOf .. := underlying ty then
    guard args.isEmpty
    return ()
  if let .wrap "^" _ := underlying ty then none
  let fs ← fields w ty
  if args.all (·.label.isSome) then
    guard (decide (args.filterMap Arg.label).Nodup)
    for a in args do
      let field ← fs.lookup (← a.label)
      guard (concrete field a.value.ty).isSome
  else
    guard (args.length == fs.length)
    for (arg,field) in args.zip fs do
      guard (arg.label.isNone && (concrete field.2 arg.value.ty).isSome)

def constantRefs (b : Body) (tr : Trace) :=
  tr.refs.all fun (_,site) => b.fields.any fun (pos,f) =>
    decide (site = (b.start.1,pos)) && b.valueNames.contains f.name

theorem lexical {b tr} (ok : constantRefs b tr) {p site} (m : (p,site) ∈ tr.refs) :
    ∃ f, (site.2,f) ∈ b.fields ∧ site.1 = b.start.1 ∧ f.name ∈ b.valueNames := by
  have h := List.all_eq_true.mp ok _ m
  simp at h
  obtain ⟨pos,f,mem,rfl,name⟩ := h
  exact ⟨f,mem,rfl,name⟩

def observe (site : Location) (args : List Arg) : ThorFrontFlow.Writes :=
  args.zipIdx.filterMap fun (a,i) =>
    a.value.callback.map fun (_,source) => (.argument site i,source)

def recordFlow (tr : Trace) (ws : ThorFrontFlow.Writes) : Trace :=
  if ws.isEmpty then tr else {tr with flow := ThorFrontFlow.thenDo tr.flow (.write ws)}

-- Explicit conversion is a separate relation from argument scoring.
-- A successful conversion changes the type seen by the enclosing overload.
def convertible (w : World) (src dst : Ty) : Bool :=
  let a := underlying src
  let b := underlying dst
  if a == b then true
  else if number a && number b then true
  else if ((variantNames w a).isSome && intTy b) || (intTy a && (variantNames w b).isSome) then true
  else if isBool a && intTy b then true
  else if isBool a && isBool b then true
  else match a,b with
    | .atom ..,.atom .. | .record ..,.record .. | .atom ..,.record .. | .record ..,.atom .. =>
      ThorFrontStructure.sameLayout w.records a b
    | _,_ => false

def convert (w : World) (kind op : String) (lo hi : Nat) (to : Ty)
    (head : Trace) (arg : Value) : Option Value := do
  guard (single arg && convertible w arg.ty to)
  return wrap kind op lo hi to (join head arg.trace)

theorem converted {w kind op lo hi to head arg out}
    (ok : convert w kind op lo hi to head arg = some out) :
    single arg ∧ convertible w arg.ty to ∧ out.ty = to ∧
      out.trace.uses = head.uses ++ arg.trace.uses ∧
      out.trace.facts = ⟨lo,hi,kind,op,render to⟩ :: (head.facts ++ arg.trace.facts) := by
  simp [convert,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨one,pass⟩,rfl⟩ := ok
  exact ⟨one,pass,rfl,rfl,rfl⟩

def typeParams (b : Body) := b.names.filter (!b.valueNames.contains ·)

def binder (b : Body) (name : String) : Option Location := do
  let ts := paramTokens 0 (b.owner.payload.drop 2)
  let pair ← (ts.zip ts.tail).find? (fun (x,y) => tok x "$" && tok y name)
  return (b.start.1,pair.1.pos)

-- Read the type prefix once to establish the result and boundary, then
-- retain nested type applications and package references in source order.
def writtenType (ctx : Context) (env : Env) (xs : Tokens) :
    Option (Ty × Trace × String × Tokens) := do
  let c := ctx.world.catalog
  let d := ctx.body.owner
  let names := typeParams ctx.body
  let (raw,rest) ← typeAt c d names xs
  let ty ← substitute ctx.key.env raw
  let written := xs.take (xs.length-rest.length)
  let mut tr : Trace := {}
  let mut symbol := ""
  let mut skip := 0
  for (t,i) in written.zipIdx do
    if i < skip || !identifier t.text || tok t "map" || tok t "dynamic" then continue
    let ts := written.drop (i+1)
    if ts.head?.any (tok · "=") then continue
    guard (ThorFrontScope.resolve env.scope (str t)).isNone
    -- A local value can hide a predeclared type such as i16.
    if scalar (str t) then continue
    if names.contains (str t) then
      let pos ← binder ctx.body (str t)
      if i == 0 then symbol := tag pos
      tr := {tr with refs := tr.refs ++ [(t.pos,pos)]}
      continue
    let (pkg,name,_) ← qualified c d t ts
    let found ← lookup c.flags (request c d pkg (str name)) c.ds
    if i == 0 then symbol := tag found.site
    let root := recordOwner c c.ds.length found
    let mut base ← alias c c.ds.length (root.getD found)
    if let some owner := root then
      let site ← tagOf owner
      let (params,_) ← recordHeader owner
      if !params.isEmpty then
        let (child,r) ← typeAt c d names (t::ts)
        let last ← written[written.length-r.length-1]?
        let specialized ← substitute ctx.key.env child
        let values := params.map fun p => (ctx.key.env.lookup p).getD pending
        base := .record site (← ThorFrontStructure.arguments params values)
        tr := {tr with facts := tr.facts ++ [⟨t.pos,stop last,"TypeCall",tag found.site,render specialized⟩]}
    if pkg.isSome then
      skip := i+3
      tr := {tr with facts := tr.facts ++ [⟨t.pos,stop name,"Selector",".",render base⟩]}
    else
      tr := {tr with refs := tr.refs ++ [(t.pos,found.site)]}
  return (ty,tr,symbol,rest)

def typedValue (w : World) (parse : Parse) (t : Token) (xs : Tokens)
    (ty : Ty) (head : Trace) (symbol : String) (rest : Tokens) : Option (Value × Tokens) := do
  if let l::tail := rest then
    if tok l "(" then
      let ([a],close,r) ← arguments parse ")" tail | none
      guard (a.label.isNone && !a.spread)
      let out ← convert w "TypeCall" symbol t.pos (stop close) ty head a.value
      return (out,r)
    if tok l "{" then
      let (args,close,r) ← arguments parse "}" tail
      construct w ty args
      let nested := args.foldr (fun a tr => join a.value.trace tr) {}
      return (wrap "Compound" "" t.pos (stop close) ty (join head nested),r)
  let last ← xs[xs.length-rest.length-1]?
  return (⟨t.pos,stop last,.wrap "type:" ty,head,[],none⟩,rest)

def primary (ctx : Context) (env : Env) (parse : Parse) : Tokens → Option (Value × Tokens)
  | [] => none
  | t::ts => do
    let d := ctx.body.owner
    let w := ctx.world
    let file := d.site.1
    let here := (file,t.pos)
    if tok t "(" then
      let (v,r::tail) ← parse 0 ts | none
      guard (tok r ")" && v.ty != .atom "void" false)
      let group := wrap "Paren" "" t.pos (stop r) v.ty v.trace
      return ({group with extra := v.extra, callback := v.callback},tail)
    if ["-","+","!","&","~"].contains (str t) then
      let (v,tail) ← parse 6 ts
      guard (single v)
      let ty ← if tok t "&" then some (.wrap "^" v.ty) else if tok t "!" then do
          guard (isBool v.ty)
          pure booleanTy
        else do
          if tok t "~" then guard (intTy v.ty)
          guard (number v.ty)
          pure v.ty
      return (wrap "Unary" (str t) t.pos v.hi ty v.trace,tail)
    if t.text.all digit then return (⟨t.pos,stop t,.atom "int" true,{},[],none⟩,ts)
    if (boolean t).isSome then return (⟨t.pos,stop t,.atom "bool" true,{},[],none⟩,ts)
    -- Run and Runtime are typed wrappers. The argument site begins at
    -- '#', while the nested expression keeps each of its own byte sites.
    if tok t "#" then
      let tag::more := ts | none
      guard (nextTo t tag && (tok tag "run" || tok tag "runtime"))
      let (v,tail) ← parse 6 more
      guard (single v)
      return ({v with lo := t.pos},tail)
    if tok t "cast" then
      let l::inside := ts | none
      guard (tok l "(")
      let (to,head,_,r::tail) ← writtenType ctx env inside | none
      guard (tok r ")")
      let (arg,rest) ← parse 6 tail
      return (← convert w "Cast" "cast" t.pos arg.hi to head arg,rest)
    if let some ty := ThorFrontScope.resolve env.scope (str t) then
      let pos ← env.sites.lookup (str t)
      let refs := [(t.pos,(file,pos))]
      let cb := env.handlers.lookup pos
      if ts.head?.any (tok · "(") then
        let h ← cb
        let (args,close,tail) ← arguments parse ")" ts.tail
        let actuals := args.map fun a => Actual.mk (file,a.value.lo) a.value.ty a.label a.spread
        guard (acceptsChildren h (args.map fun a => a.value.callback.map Prod.fst))
        let o ← invoke h (renderEnv ctx.key.env) here (file,pos) actuals
        let nested := args.foldr (fun a tr => join a.value.trace tr) {}
        let tr := join {refs := refs,via := [⟨h,(file,pos),actuals,o⟩],facts := resultsAt "Result" t.pos h.outputs} nested
        return (⟨t.pos,stop close,h.output,recordFlow tr ((.call here,.read (file,pos)) :: observe here args),h.outputs.tail.map Output.ty,none⟩,tail)
      return (⟨t.pos,stop t,ty,{refs := refs},[],cb.map (·,.read (file,pos))⟩,ts)
    if let some (ty,tr,site,rest) := writtenType ctx env (t::ts) then
      return ← typedValue w parse t (t::ts) ty tr site rest
    let (pkg,name,start) ← qualified w.catalog d t ts
    let l::more := start | none
    if !tok l "(" && !tok l "{" then
      let found ← lookup w.catalog.flags (request w.catalog d pkg (str name)) w.defs
      let .proc sig _ := found.payload | none
      let b ← w.bodies.find? (·.start == sig.atProc)
      guard (b.names.isEmpty && sig.params.dropLast.all (·.mode == .required) &&
        sig.params.all (fun f => f.mode == .required || f.mode == .variadic) && b.valueNames.isEmpty)
      let isFn := b.owner.payload.head?.any (tok · "fn")
      let children := sig.params.map fun f => b.handlers.lookup f.name
      let h := Handler.mk sig.atProc isFn (sig.params.map fun f =>
        if f.mode == .variadic then .wrap ".." f.ty else f.ty) b.results (packed children)
      let desc := (if isFn then "fn" else "proc") ++ tag h.site
      let tr : Trace := if pkg.isSome then {facts := [⟨t.pos,stop name,"Selector",".",desc⟩]}
        else {refs := [(t.pos,found.site)]}
      return (⟨t.pos,stop name,shape h,tr,[],some (h,.value (.fixed h.site))⟩,start)
    guard (tok l "(")
    let (args,close,tail) ← arguments parse ")" more
    let nested := args.foldr (fun a tr => join a.value.trace tr) {}
    let qual := fun tag => if pkg.isSome then [Fact.mk t.pos (stop name) "Selector" "." tag] else []
    let actuals := args.map fun a => Actual.mk (file,a.value.lo) a.value.ty a.label a.spread
    let u ← dispatch w d ctx.key ⟨here,str name,pkg,actuals,none⟩
    let group := w.defs.any fun d => d.site == u.target && match d.payload with
      | .group _ => true
      | _ => false
    let target ← w.bodies.find? (·.start == u.winner.signature.atProc)
    for n in target.valueNames do
      let bucket ← u.winner.groups.find? (·.field.name == n)
      let [given] := bucket.given | none
      let a ← args.find? (·.value.lo == given.site.2)
      guard (constantRefs ctx.body a.value.trace)
    let mut passed : ThorFrontFlow.Writes := [(.direct here,.value (.fixed target.start))]
    for ((_,f),i) in target.fields.zipIdx do
      let n := f.name
      let some expected := target.handlers.lookup n | continue
      let bucket ← u.winner.groups.find? (·.field.name == n)
      if !bucket.given.isEmpty then
        let [given] := bucket.given | none
        let a ← args.find? (·.value.lo == given.site.2)
        let (cb,source) ← a.value.callback
        let specialized ← specialize (next ctx.key u).env expected
        guard (sameInterface specialized cb)
        passed := (.argument here i,source)::passed
      else
        guard (target.captures.any (·.handler.site == expected.site))
        passed := (.argument here i,.value (.fixed expected.site))::passed
    let pureFn := target.owner.payload.head?.any (tok · "fn")
    let desc := if group then "?" else (if pureFn then "fn" else "proc") ++ tag target.start
    let os ← ThorFrontResults.instantiate (next ctx.key u).env target.results
    let refs := if pkg.isSome then nested.refs else (t.pos,u.target)::nested.refs
    let tr := {nested with refs := refs, uses := u::nested.uses, facts := resultsAt "Result" t.pos os ++ qual desc ++ nested.facts}
    return (⟨t.pos,stop close,u.winner.result,recordFlow tr passed,os.tail.map Output.ty,none⟩,tail)

def bound (parse : Parse) (ts : Tokens) : Option (Trace × Tokens) := do
  if ts.head?.any (fun t => tok t ":" || tok t "]") then return ({},ts)
  let (v,r) ← parse 0 ts
  guard (single v && intTy v.ty)
  return (v.trace,r)

def subscript (parse : Parse) (v : Value) (ts : Tokens) : Option (Value × Tokens) := do
  if let .mapOf k t := underlying v.ty then
    let (key,close::tail) ← parse 0 ts | none
    guard (tok close "]" && single key && (concrete k key.ty).isSome)
    return (wrap "Index" "" v.lo (stop close) t (join v.trace key.trace),tail)
  let ty ← elem v.ty
  let (low,t::tail) ← bound parse ts | none
  if tok t "]" then
    guard (ts != t::tail)
    return (wrap "Index" "" v.lo (stop t) ty (join v.trace low),tail)
  guard (tok t ":")
  let (high,r::rest) ← bound parse tail | none
  guard (tok r "]")
  return (wrap "Slice" "" v.lo (stop r) (.wrap "[]" ty) (join v.trace (join low high)),rest)

-- Native child order is then, condition, else for BOTH spellings.
-- This describes syntax traversal only. It says nothing about runtime evaluation.
def conditional (op : String) (left middle right : Value) : Option Value := do
  let (test,yes) := if op == "?" then (left,middle) else (middle,left)
  guard (isBool test.ty)
  let ty ← combine yes.ty right.ty
  return wrap "Ternary" op left.lo right.hi ty (join yes.trace (join test.trace right.trace))

theorem alternatives {op a b c v} (ok : conditional op a b c = some v) :
    let test := if op == "?" then a else b
    let yes := if op == "?" then b else a
    isBool test.ty ∧ combine yes.ty c.ty = some v.ty ∧
    v.trace.uses = yes.trace.uses ++ (test.trace.uses ++ c.trace.uses) := by
  by_cases h : (op == "?") = true <;>
    simp [conditional,h,Option.bind_eq_some_iff,guard] at ok ⊢ <;>
    obtain ⟨test,ty,got,rfl⟩ := ok <;> exact ⟨test,got,rfl⟩

def chain (w : World) (parse : Parse) (prec : Nat) : Nat → Value → Tokens → Option (Value × Tokens)
  | 0,_,_ => none
  | n+1,v,ts => do
    if let a::r := ts then
      if prec == 0 && (tok a "?" || tok a "if") then
        let short := tok a "?"
        let (mid,sep::tail) ← parse (if short then 0 else 1) r | none
        guard (tok sep (if short then ":" else "else"))
        let (last,rest) ← parse 0 tail
        guard (single v && single mid && single last)
        return (← conditional (str a) v mid last,rest)
      if !single v then return (v,ts)
      if tok a "^" then
        let .wrap "^" t := v.ty | none
        return ← chain w parse prec n (wrap "Deref" "" v.lo (stop a) t v.trace) r
      if tok a "." && !r.head?.any (tok · ".") then
        let name::xs := r | none
        guard (identifier name.text)
        return ← chain w parse prec n (← projection w v name) xs
      if tok a "[" then
        let (nextValue,xs) ← subscript parse v r
        return ← chain w parse prec n nextValue xs
    if let some (op,level,tail) := operator ts then
      if prec ≤ level then
        let (rhs,r) ← parse (level+1) tail
        return ← chain w parse prec n (← binary op v rhs) r
    return (v,ts)

def expr (ctx : Context) (env : Env) : Nat → Parse
  | 0 => fun _ _ => none
  | n+1 => fun prec ts => do
    let parse := expr ctx env n
    let (v,rest) ← primary ctx env parse ts
    chain ctx.world parse prec (rest.length+1) v rest

end ThorFrontExpr
