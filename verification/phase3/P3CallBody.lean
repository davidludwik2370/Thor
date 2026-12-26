import P3Iteration
import P3Attributes

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

structure Block where
  check : Check
  code : List Step := []
  errors : List Cause := []
  exits : Bool := false
  printed : Bool := false
  slices : List (Site × List Site) := []
  tags : Attributes.Policies := []
  boundHere : List String := []
  loopAt : Option Site := none
  breakAt : Option Site := none
  -- A self entry is a scoped binding. Other entries are definite
  -- aliases, invalidated on reassignment or disagreeing control paths.
  roots : List (Site × Site) := []

def Check.value (c : Check) (t : Ty) (xs : List Node) : Option (List Step) := do
  let e ← operand c (expr c c.here.weight) t xs
  guard (e.ty == some t)
  return e.code

def Block.emit (s : Block) (steps : List Step) : Block :=
  {s with code := s.code ++ steps}

def Block.bind (s : Block) (name : Node) (ty : Ty) (fixed : Bool)
    (steps : List Step) : Option Block := do
  let c := s.check
  let collision := s.boundHere.contains name.text
  guard (!collision || (c.locals.lookup name.text).any (·.member.isSome))
  guard (name.id && (c.globals.lookup name.text).isNone &&
    (c.catalogue.names.lookup name.text).isNone &&
    (c.catalogue.constants.lookup name.text).isNone)
  let v : Binding := ⟨ty,name.site,fixed,.inferred,none,false⟩
  let slots := if ty == .slice then (name.site,if fixed then [name.site] else [])::s.slices
    else s.slices
  return {(s.emit steps) with
    check := {c with locals := (name.text,v)::c.locals}
    slices := slots
    errors := if collision then s.errors ++ [Promotion.denial name.site] else s.errors
    boundHere := name.text::s.boundHere}

def Block.isOwner (s : Block) (slot : Site) := s.roots.lookup slot == some slot

def Block.forget (s : Block) (slot : Site) : Block :=
  if s.isOwner slot then s else {s with roots := s.roots.filter (·.1 != slot)}

-- Capture the lexical slot here. Rebinding it does not replace an
-- outstanding debt, and the deferred operation reads its final value.
def Block.owner (s : Block) (name : Node) (fixed scopedOwner : Bool) (init : List Step) := do
  let after := if scopedOwner then [Step.free name.site name.site true] else []
  let next ← s.bind name .slice fixed (init ++ after)
  if scopedOwner then return {next with roots := (name.site,name.site)::s.roots}
  if let [.read _ src,.bind ..] := init then
    if let some root := s.roots.lookup src then
      return {next with roots := (name.site,root)::s.roots}
  return next

-- This grammar recognizes positive fixed counts with representable
-- byte sizes. Zero-length allocation and allocator failures require
-- the distinct empty-storage and failure policies.
def extent (args : Node) : Option Nat := do
  let dim::int::comma::terms := args.body | none
  guard (typeOf [dim,int] == some .slice && comma.text == ",")
  let .integer count ← Choice.literalValue [] (terms.length+1) terms | none
  guard (0 < count && count * 8 < 2^63)
  return count.toNat

def declaration (s : Block) (name : Node) (rest : List Node) (scopedOwner := false) : Option Block := do
  let flag::rhs := rest | none
  guard (!scopedOwner || ["=",">"].contains flag.text)
  if flag.text == ":" then
    let c := s.check
    guard (name.id && (c.locals.lookup name.text).isNone && (c.globals.lookup name.text).isNone &&
      (c.catalogue.names.lookup name.text).isNone && (c.catalogue.constants.lookup name.text).isNone)
    if let some h := (qualified rhs).bind (fun k => c.globals.lookup k) then
      return {s with check := {c with globals := (name.text,h)::c.globals}}
    let value ← Choice.declare (← c.constant rhs)
    let more := (name.text,value) :: c.catalogue.constants
    return {s with check := {c with catalogue := {c.catalogue with constants := more}}}
  let (given,op,terms) ←
    if ["=",">"].contains flag.text then some (none,flag,rhs)
    else do
      let annotation := rest.takeWhile fun t => !["=",">"].contains t.text
      let k::tail := rest.drop annotation.length | none
      pure (some (← s.check.catalogue.resolve annotation),k,tail)
  guard (["=",">"].contains op.text)
  let fixed := op.text == ">"
  if let some args := Zip.actuals s.check terms then
    guard (given.isNone && !fixed && !scopedOwner)
    let cols ← Zip.inputs s.check s.slices (expr s.check s.check.here.weight) args
    let next ← s.bind name (.zipped (cols.map Zip.Column.key)) fixed (Zip.captureAll name.site cols)
    return {next with slices := cols.map (fun col => (col.site,col.locks)) ++ next.slices}
  if let [call,args] := terms then
    if call.text == "make" && args.text == "(" then
      guard (given.all (· == .slice))
      return ← s.owner name fixed scopedOwner [.create (span call.site args.site) name.site (← extent args)]
  let value ← operand s.check (expr s.check s.check.here.weight) given terms
  let some t := value.ty | none
  guard (given.all (· == t))
  let binding := value.code ++ [.bind name.site name.site]
  if t == .slice then
    -- A proc returning a view is checked against its contract at link
    -- time, including any attempt to attach a cleanup to a borrowed result.
    let factory := match value.code.getLast? with
      | some (.gather _ (.seal _)) => true
      | some (.series _ op) => op.allocates
      | some (.call ..) | some (.generic ..) | some (.indirect ..) => true
      | _ => false
    if let some origins := Owners.readOrigin s.check value.code then
      guard (!scopedOwner)
      -- A runtime barrier never changes the access requested by the
      -- declaration. A mutable alias demands write access even if unused.
      if !fixed then
        return ← s.bind name .slice false binding
      let next ← s.bind name .slice true binding
      let sites := origins ++ [name.site]
      return {next with slices := (name.site,sites)::s.slices,check := {next.check with
        readOnlyOrigins := (name.site,sites)::s.check.readOnlyOrigins}}
    guard (factory || !scopedOwner)
    return ← s.owner name fixed scopedOwner binding
  if let .table _ := t then
    if !scopedOwner then return ← s.bind name t fixed binding
    let some (.gather _ (.seal _)) := value.code.getLast? | none
    let next ← s.bind name t fixed (binding ++ [.free name.site name.site true])
    return {next with roots := (name.site,name.site)::s.roots}
  if t == .info .text && scopedOwner then
    match (keepAlive value.code).1.getLast? with
    | some (.format (.finish ..)) | some (.call ..) | some (.generic ..) | some (.indirect ..) => pure ()
    | _ => none
    let next ← s.bind name t fixed (binding ++ [.free name.site name.site true])
    return {next with roots := (name.site,name.site)::s.roots}
  guard (!scopedOwner)
  s.bind name t fixed binding

-- The result itself is the destination of an anonymous allocation.
-- Its temporary is identified by the whole constructor expression,
-- disjoint from every source binder. It cannot be a second owner.
def constructor (xs : List Node) : Option (List Step) := do
  let [call,args] := xs | none
  guard (call.text == "make" && args.text == "(")
  let p := span call.site args.site
  return [.create p p (← extent args),.read p p]

-- Only replace a slice with a constructor or checked factory. Alias
-- and view assignment also need a separate escape judgment.
def replacement (c : Check) (ty : Ty) (operand : List Node) : Option (List Step) := do
  if ty != .slice then return ← c.value ty operand
  if let some fresh := constructor operand then return fresh
  let code ← c.value .slice operand
  match code.getLast? with
  | some (.call ..) | some (.generic ..) | some (.indirect ..) => return code
  | _ => none

-- Header aliases are read from the pre-assignment environment. A
-- scoped binding cannot take on the cleanup of a borrowed scoped view.
-- If its origin cannot be shown, leave the case outside this reader.
def copies (s : Block) (p : Site) (dst : List Parallel.Destination)
    (rhs : List (List Step)) : Option Block := do
  let mut after := s
  let mut first : Option Cause := none
  for (d,code) in dst.zip rhs do
    if let .bind _ slot := d.commit then
      if d.want == some .slice then
        after := after.forget slot
        if let [.read _ src] := code then
          if s.isOwner slot then
            let root ← s.roots.lookup src
            if first.isNone then first := some ⟨"check","scope-owner",p,[root]⟩
          else if let some root := s.roots.lookup src then
            -- A possibly longer-lived slot requires an escape judgment.
            guard (root.1 == slot.1 && root.2.1 < slot.2.1)
            after := {after with roots := (slot,root)::after.roots}
  return {after with errors := after.errors ++ first.toList}

-- Check both sides against the original environment. No binding made
-- during a commit can affect a pending address or a right-hand operand.
def assign (s : Block) (p : Site) (lhs rhs : List Node) : Option Block := do
  let dest ← (arguments lhs).mapM (Parallel.resolve s.check p)
  let values := arguments rhs
  guard (!dest.isEmpty && dest.length == values.length)
  let arguments ← (dest.zip values).mapM fun (d,terms) => do
    if let some ty := d.want then
      if ty == .slice then
        if let [x] := terms then
          if let some v := s.check.locals.lookup x.text then
            guard (v.ty == .slice && (Owners.protectedAt s.check v.atName).isNone)
            return [Step.read x.site v.atName]
      return ← replacement s.check ty terms
    let v ← expr s.check s.check.here.weight terms
    guard (v.ty.any Ty.plain)
    return v.code
  let next ← copies s p dest arguments
  return {next.emit (Parallel.prepare dest arguments) with
    errors := next.errors ++ dest.flatMap Parallel.Destination.errors}

-- A break consumes the pending address operands. No right-hand value
-- or store is executed. All arms are checked before selection.
def armWrites (c : Check) (dst : List Parallel.Destination) (ts : List Node) :
    Option (List Step) := do
  let mask := dst.map fun d => !d.capture.isEmpty
  if ts.map Node.text == ["break"] then
    return List.replicate (mask.count true) .discard
  let values := arguments ts
  guard (dst.length == values.length)
  let code ← (dst.zip values).mapM fun (d,xs) => do
    let value ← expr c c.here.weight xs
    let some t := value.ty | none
    guard (t.plain && d.want.all (· == t))
    return value.code
  return code.flatten ++ [.arrange mask] ++ dst.map Parallel.Destination.commit

def switchWrites (s : Block) (p : Site) (lhs rhs : List Node) : Option Block := do
  let dst ← (arguments lhs).mapM (Parallel.resolve s.check p)
  guard (!dst.isEmpty && dst.all fun d => d.want.all Ty.plain)
  let choice ← Decision.parse s.check (expr s.check s.check.here.weight) rhs
  let arm := armWrites s.check dst
  let steps ← choice.dispatch arm (← arm choice.fallback)
  return {s.emit (dst.flatMap Parallel.Destination.capture ++ steps) with
    errors := s.errors ++ dst.flatMap Parallel.Destination.errors}

def ungroup : Nat → List Node → List Node
  | n+1,[x] => if x.text == "(" then ungroup n x.body else [x]
  | _,ts => ts

-- A stand-alone blank evaluates its operand, then completes its
-- ordinary temporary lifetime. A plain set literal is temporary, but
-- a set alias or a comprehension has no such implicit release.
def discardOperand (terms : List Node) (e : Expr) : List Step :=
  match e.code.getLast? with
  | some (.gather p (.seal (some .keys))) =>
    if let some (some .keys,group) := Gather.destination terms then
      if !(group.body.any (·.text == "for")) then
        e.code ++ [.bind p p,.free p p false]
      else e.code ++ [.discard]
    else e.code ++ [.discard]
  | _ => e.consume [.discard]

def rightList (c : Check) (rhs : List Node) (mask : Option (List Bool)) :
    Option Results.Bundle := do
  let read := expr c c.here.weight
  let parts := arguments rhs
  if parts.length == 1 then return ← Results.choose c read rhs mask
  let values ← parts.mapM read
  let types ← values.mapM Expr.ty
  guard (types.all Ty.plain)
  return ⟨types,values.flatMap Expr.code⟩

def unpackInto (s : Block) (p : Site) (lhs rhs : List Node)
    (declare : Option Bool) : Option Block := do
  let targets := arguments lhs
  guard (targets.length > 1)
  let mask := targets.map fun row => row.map Node.text == ["_"]
  let values ← rightList s.check rhs (some mask)
  guard (values.types.length == targets.length)
  if let some fixed := declare then
    let names ← targets.mapM fun row => do
      let [x] := row | none
      return x
    -- The whole right side was resolved before any name became visible.
    let after ← (names.zip values.types).foldlM (fun a (x,t) =>
      if x.text == "_" then some a else a.bind x t fixed []) s
    let commits := names.map fun x =>
      if x.text == "_" then Step.discard else Step.bind x.site x.site
    return after.emit (values.code ++ [.arrange (List.replicate names.length false)] ++ commits)
  let dst ← targets.mapM (Parallel.resolve s.check p)
  guard ((dst.zip values.types).all (fun (d,t) => d.want.all (· == t)))
  let after := s.emit (Parallel.prepare dst [values.code])
  return {after with errors := s.errors ++ dst.flatMap Parallel.Destination.errors}

def resultExit (s : Block) (p : Site) (rhs : List Node) : Option Block := do
  let h := s.check.here
  let vars := h.resultVars
  let values ← if rhs.isEmpty then do
      guard (vars.length == h.results.length)
      pure (vars.map (fun v => Step.read p v.2.atName))
    else if h.results.length == 1 then s.check.value (← h.results.head?) rhs
    else do
      let result ← rightList s.check rhs none
      guard (result.types == h.results)
      pure result.code
  let exit := [Step.arrange (List.replicate h.results.length false),.leave p]
  return {s.emit (values ++ exit) with exits := true}

def simple (s : Block) (xs : List Node) (implicitResult : Bool) : Option Block := do
  let c := s.check
  let h := c.here
  let x::rest := xs | none
  let p ← region xs
  if x.text == "using" then
    let opened ← Promotion.statement c s.boundHere x.site rest
    return {s.emit opened.seen with
      errors := s.errors ++ opened.problem.toList
      check := opened.check
      boundHere := opened.names}
  if x.text == "continue" || x.text == "break" then
    guard rest.isEmpty
    let target ← if x.text == "break" then s.breakAt else s.loopAt
    return s.emit [.abort p (.jump target (x.text == "continue"))]
  if !h.outputs.isEmpty && (x.text == "return" || (h.pureFn && implicitResult)) then
    return ← resultExit s p (if x.text == "return" then rest else xs)
  if h.result == some .slice && (x.text == "return" || (h.pureFn && implicitResult)) then
    if let some code := constructor (if x.text == "return" then rest else xs) then
      return {s.emit (code ++ [.leave p]) with exits := true}
  if x.text == "return" then
    if let some t := h.result then
      return {s.emit ((← c.value t rest) ++ [.leave p]) with exits := true}
    guard rest.isEmpty
    return {s.emit [.leave p] with exits := true}
  if let [names,op::rhs] := split ":" xs then
    if names.any (·.text == ",") && ["=",">"].contains op.text then
      return ← unpackInto s p names rhs (some (op.text == ">"))
  if let [lhs,rhs] := split "=" xs then
    if lhs.any (·.text == ",") && !(lhs.any (·.text == ":")) && (arguments rhs).length == 1 then
      if let some after := unpackInto s p lhs rhs none then return after
    if !(lhs.any (·.text == ":")) && Decision.tagged (ungroup h.weight rhs) then
      return ← switchWrites s p lhs (ungroup h.weight rhs)
    if !(lhs.any (·.text == ":")) &&
        (lhs.any (·.text == ",") || lhs.any (·.text == ".") ||
          (lhs.length > 2 && lhs.getLast?.any (·.text == "["))) then
      return ← assign s p lhs rhs
  if let some args := Service.printArgs c xs then
    let [part] := arguments args.body | none
    let v ← expr c h.weight part
    return s.emit (← Service.basicLine p v)
  if x.text == "fmt" then
    let [dot,name,args] := rest | none
    guard (h.fmt && !h.pureFn && dot.text == "." && name.text == "println" && args.text == "(")
    let e ← match c.constant args.body with
      | some (.sequence q) => Constants.display q
      | _ => expr c c.here.weight args.body
    return {s.emit (← Service.basicLine p e) with printed := true}
  if x.text == "delete" || x.text == "defer" then
    let later := x.text == "defer"
    let [del,args] := if later then rest else xs | none
    guard (del.text == "delete" && args.text == "(")
    let [y] := args.body | none
    let v ← c.locals.lookup y.text
    -- A fixed header still allows the owner to release its storage.
    -- Authority to release is checked independently of access for writing.
    guard (v.ty == .slice || v.ty == .info .text || (match v.ty with | .table _ => true | _ => false))
    return s.emit [.free (span del.site args.site) v.atName later]
  if let op::rhs := rest then
    if op.text == "~" then
      let colon::more := rhs | none
      guard (colon.text == ":")
      return ← declaration s x more true
    if op.text == ":" then return ← declaration s x rhs
    if op.text == "=" then
      if x.text == "_" then
        if let [i] := rhs then
          if let some v := c.locals.lookup i.text then
            if (c.indexTypes.lookup v.atName).isSome then
              return s.emit [.read i.site v.atName,.discard]
        let e ← expr c h.weight rhs
        guard e.ty.isSome
        return s.emit (discardOperand (ungroup h.weight rhs) e)
      let v ← c.locals.lookup x.text
      if v.member.isSome then return ← assign s p [x] rhs
      guard (!Owners.parameterSlot h v.atName)
      let selection := Choice.tagged rhs
      let operand ← if selection then Choice.one c.catalogue.constants c.constant rhs else some rhs
      if selection && operand.map Node.text == ["break"] then
        guard (!v.fixed)
        return s
      if v.ty == .slice && s.isOwner v.atName && operand.length == 1 then
        return ← assign s p [x] operand
      let value ← replacement c v.ty operand
      let next := (s.forget v.atName).emit (value ++ [.bind x.site v.atName])
      if v.fixed then
        return {next with errors := next.errors ++ [⟨"check","binding-immutable",x.site,[v.atName]⟩]}
      return next
    if op.text == "[" && rhs.head?.any (fun a => a.text == "=") then
      let base ← expr c h.weight [x]
      guard (base.ty == some .slice)
      let site := span x.site op.site
      let place ← itemPlace c (expr c h.weight) site base.code op.body
      return s.emit (place.store (if h.pureFn then p else site) (← c.value .int (rhs.drop 1)))
  let e ← expr c h.weight xs
  if implicitResult && h.pureFn then
    guard (e.ty == h.result)
    return {s.emit (e.code ++ [.leave p]) with exits := true}
  guard e.ty.isNone
  return s.emit e.code

-- Each arm is a separate lexical block. The default is a fallback
-- even if it appeared before an ordinary case in the source.
def statementSwitch (s : Block) (xs : List Node)
    (arm : List (List Node) → Option Block) : Option Block := do
  let choice ← Decision.parse s.check (expr s.check s.check.here.weight) xs false
  guard (!choice.arms.isEmpty)
  let read := fun ts => arm (Choice.statements ts)
  let arms ← choice.arms.mapM fun a => do
    let b ← read a.result
    return (Decision.Path.mk a.loc a.predicate b.code,b)
  let fallback ← read choice.fallback
  let paths := arms.map Prod.snd ++ [fallback]
  let code := Decision.ladder (arms.map Prod.fst) fallback.code
  let p ← region xs
  return {s.emit (governing choice.key code ++ code ++ [.finishSwitch p]) with
    errors := s.errors ++ paths.flatMap Block.errors
    roots := s.roots.filter fun r => paths.all fun b => b.roots.contains r
    printed := s.printed || paths.any Block.printed
    slices := s.slices ++ paths.flatMap Block.slices
    tags := s.tags ++ paths.flatMap Block.tags
    exits := paths.all Block.exits}

-- Each nested scope starts with its parent's lexical environment. Only
-- its instructions and static obligations escape it. Both arms contribute
-- diagnostics even when one has no possible runtime entry.
def body : Nat → Block → List (List Node) → Bool → Option Block
  | 0,_,_,_ => none
  | _+1,s,[],_ => some s
  | n+1,s,xs::tail,outer => do
    guard (!s.exits)
    let head::rest := xs | none
    -- A selected declaration is in the surrounding scope. An inactive
    -- declaration has no binding, mandatory check, host job or cleanup.
    if head.text == "@" then
      let (a,row) ← Attributes.peel xs {}
      if row.isEmpty then
        let more::after := tail | none
        guard (!more.isEmpty)
        return ← body n s ((xs ++ more)::after) outer
      guard a.contract.isEmpty
      let policy := match a.policy.free with
        | some p => {a.policy with free := none}.bad "attr-no-alloc" p
        | none => a.policy
      let binder::sep::terms := row | none
      guard (binder.id && binder.text != "_" && [":","~"].contains sep.text &&
        !(sep.text == ":" && terms.head?.any (·.text == ":")))
      let next ← simple s row false
      guard ((next.check.locals.lookup binder.text).any (·.atName == binder.site))
      body n {next with tags := next.tags ++ [(binder.site,policy)]} tail outer
    else if head.text == "when" then
      let chosen ← Choice.conditional s.check.constant s.check.here.weight xs
      body n s (chosen ++ tail) outer
    else if Choice.tagged xs && !(s.check.here.pureFn && outer && tail.isEmpty) then
      let chosen ← Choice.choose s.check.catalogue.constants s.check.constant false xs
      body n s (chosen ++ tail) outer
    else if Decision.tagged xs && !(s.check.here.pureFn && outer && tail.isEmpty) then
      let target ← region xs
      let next ← statementSwitch s xs fun rows =>
        body n {check := s.check, roots := s.roots, loopAt := s.loopAt, breakAt := some target} rows false
      body n next tail outer
    -- A loop binder followed by 'in' is not a Boolean membership
    -- test on an identically named outer value. An iterable outside
    -- this reader's domain must stay pending.
    else if head.text == "for" && rest[1]?.any (fun x => [":",",","in"].contains x.text) then
      let p ← region xs
      let (header,rows) ← Iteration.rows rest
      let parts ← Iteration.parse s.check head header
      -- Resolve the iterable in the surrounding environment. A local
      -- declaration in the body may shadow the iteration name.
      let a ← body n {check := parts.context, roots := s.roots, loopAt := some p, breakAt := some p} rows false
      let issues ← a.errors.mapM (Iteration.diagnostic parts)
      let merged := {s.emit (Iteration.compile p parts a.code) with
        errors := s.errors ++ issues
        roots := s.roots.filter fun r => a.roots.contains r
        printed := s.printed || a.printed
        slices := s.slices ++ a.slices
        tags := s.tags ++ a.tags}
      body n merged tail outer
    else if head.text == "if" || head.text == "for" then
      let p ← region xs
      let cond := rest.takeWhile (fun x => x.text != "{" && x.text != "do")
      let yes::after := rest.drop cond.length | none
      let test ← s.check.value .bool cond
      let loop := head.text == "for"
      let rows ← if yes.text == "do" then do
          guard (!after.isEmpty)
          pure [after]
        else some (Choice.statements yes.body)
      let after := if yes.text == "do" then [] else after
      let jump := if loop then some p else s.loopAt
      let stop := if loop then some p else s.breakAt
      let a ← body n {check := s.check, roots := s.roots, loopAt := jump, breakAt := stop} rows false
      let b ← match after with
        | [] => some ({check := s.check, roots := s.roots, loopAt := s.loopAt, breakAt := s.breakAt} : Block)
        | [tag,no] => do
          guard (!loop && tag.text == "else" && no.text == "{")
          body n {check := s.check, roots := s.roots, loopAt := s.loopAt, breakAt := s.breakAt} ((split ";" no.body).filter (!·.isEmpty)) false
        | _ => none
      let test := governing test (a.code ++ b.code)
      let steps := if loop then [Step.loop p test a.code]
        else test ++ [.branch p a.code b.code]
      let merged := {s.emit steps with
        errors := s.errors ++ a.errors ++ b.errors
        roots := s.roots.filter fun r => a.roots.contains r && b.roots.contains r
        printed := s.printed || a.printed || b.printed
        slices := s.slices ++ a.slices ++ b.slices
        tags := s.tags ++ a.tags ++ b.tags
        exits := !loop && a.exits && b.exits}
      body n merged tail outer
    else body n (← simple s xs (outer && tail.isEmpty)) tail outer

structure Function where
  head : Header
  code : List Step
  errors : List Cause
  printed : Bool
  slices : List (Site × List Site)
  tags : Attributes.Policies

-- Deferred control flow still participates in mandatory checking.
-- Compile-time selection has already removed inactive syntax.
mutual
  def indexIssue : Step → List Cause
    | .push (.invalid issue) => [issue]
    | .pick _ _ policy => policy.problem.toList
    | .arithmetic _ _ _ problem => problem.toList
    | .reduce _ _ problems => problems
    | .short _ xs | .required _ _ _ xs | .retained _ xs | .candidate _ _ _ _ xs =>
      indexErrors xs
    | .branch _ a b | .loop _ a b | .again _ a b => indexErrors a ++ indexErrors b
    | _ => []
  def indexErrors : List Step → List Cause
    | [] => []
    | first::rest => indexIssue first ++ indexErrors rest
end

def check (t : Table) (h : Header) (catalogue : Catalogue := {}) : Option Function := do
  let env := h.params ++ h.resultVars
  let first ← Results.init h.resultVars
  let entry ← Promotion.parameters ⟨t,h,env,catalogue,[],[]⟩
  let scope : Block := {check := entry.check, code := first ++ entry.seen, boundHere := entry.names,
                        errors := entry.problem.toList}
  let b ← body h.weight scope ((split ";" h.body).filter (!·.isEmpty)) true
  guard (b.exits || h.results.isEmpty)
  let code := if h.symbol == "main" then .start h.extent :: b.code else b.code
  -- A conflicting scoped cleanup already rejects the body. Simulating
  -- those cleanups could lose the original cause in a secondary failure.
  let issues ← if b.errors.any (·.rule == "scope-owner") then some [] else Owners.judge t h code
  return ⟨h,code,b.errors ++ indexErrors code ++ issues,b.printed,b.slices,b.tags⟩

abbrev Package := List (String × Function)

def orderedCauses (xs : List Cause) :=
  decide (xs.Pairwise (fun a b =>
    a.location.1 = b.location.1 ∧ a.location.2.2 ≤ b.location.2.1))

-- A typed needle may supply the context for multiple bad elements.
-- When the list chose its own element type, a mismatch for the whole
-- operation can instead precede the mismatches nested inside it.
def sameList (first : Cause) (rest : List Cause) : Bool :=
  match first.related,rest with
  | [needle],_ =>
    rest.all (·.related == [needle]) && orderedCauses (first::rest)
  | [],next::_ =>
    match next.related with
    | [needle] =>
      needle.1 == first.location.1 && needle.2.1 == first.location.2.1 &&
      rest.all (fun e => e.related == [needle] && e.location.1 == needle.1 &&
        decide (needle.2.2 ≤ e.location.2.1 ∧ e.location.2.2 ≤ first.location.2.2)) &&
      orderedCauses rest
    | _ => false
  | _,_ => false

-- Keep one diagnostic per independent destination or list element.
-- Competing phases still require a separate priority judgment.
def coordinated : List Cause → Bool
  | [] | [_] => true
  | first :: rest =>
    rest.all (fun e => e.rule == first.rule && e.phase == first.phase) &&
      if first.rule == "expr-membership" then sameList first rest
      else first.rule == "binding-immutable" &&
        rest.all (·.related == first.related) && orderedCauses (first::rest)

def readBodies (p : Platform) (i : Origins.Prepared) : Option Package := do
  guard (Reference.plain p i.command)
  let t ← table i
  let fs ← t.mapM (fun (_,h) => check t h)
  -- Only the linked reader has the full set of attribute obligations.
  guard (fs.all fun f => f.tags.isEmpty)
  guard (fs.all fun f => !f.head.fmt ||
    fs.any fun g => g.head.decl.1 == f.head.decl.1 && g.printed)
  guard (coordinated (fs.flatMap Function.errors))
  return fs.map fun f => (f.head.symbol,f)

end Production.Standard.Calls
