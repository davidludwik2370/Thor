import P3GeneralSourceQueryFaults

namespace Production.Standard.General.Source.Raw.Body
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core Control Equations
set_option autoImplicit false

-- Keep a reader for each substatement. A when arm is spliced into
-- its enclosing list. An ordinary nested block retains its own scope.
abbrev Read (c : Context) := Lexical → Attempt (Piece c)
structure Readers (c : Context) where
  run : Read c
  below : List (Tree × Read c)

variable {c : Context}

def Readers.atChild (es : Parts (Readers c)) (parent : Tree) (field : String)
    (env : Lexical) : Attempt (Piece c) := do
  let some pos := (header parent).wire.roles.lookup field | none
  let some entry := part es pos | none
  entry.run env

-- Recover a denied address or constant application in the same lexical
-- environment. Skip nested scopes, type syntax and inactive alternatives.
-- The ordinary reader must still succeed to admit any expression.
def operandFault (c : Context) (bs : Lexical) (t : Tree) : Option Cause :=
  let constant := fun x => (expression c bs x).bind Operand.scalar
  Switch.visit (fun x parts => do
    let h := header x
    if h.kind == "Unary" && h.op == "&" then
      if let some e := frozenAt c bs (← child x "expr") then return e
    if h.kind == "WhenExpr" then
      let take ← (← constant (← child x "cond")).flag?
      return ← role x parts (if take then "x" else "y")
    if h.kind == "Declaration" then
      return ← (← group x "values").findSome? (fun a => (part parts a.span).join)
    guard (["ExpressionStatement","Return","Assignment","FieldValue","Paren","Unary",
      "Binary","Call","Index","Slice","Selector","Deref","Ternary","Compound"].contains h.kind)
    if let some e := parts.findSome? Prod.snd then return e
    QueryFault.constantFailure c.src c.answers c.unit (QueryFault.argumentType c bs) x) (fun x read => do
      if (Switch.feature "CompileSwitchExpr" x).isSome then
        let selected ← Switch.resolveArm c.unit x constant
        return ← (← Switch.results selected).findSome? read
      (children x).findSome? read) t

def diagnose {α : Type} (check : Attempt α) (explain : Unit → Option Cause) : Attempt α :=
  ExceptT.mk (check.run <|> (explain ()).map (fun why => Except.error (.inl why)))

theorem preserves {α : Type} (check : Attempt α) (explain : Unit → Option Cause) :
    resultOf (diagnose check explain) = resultOf check := by
  change ((check.run <|> (explain ()).map (fun why => Except.error (α := α) (Sum.inl why : Stop))).bind
    Except.toOption : Option α) = _
  unfold resultOf
  cases check.run <;> cases explain () <;> rfl

-- Preserve explicit refusals. If no rule applied, resume only from
-- expression positions. In particular a declaration's type and a
-- type-only mention cannot become an executable initializer.
def suspend {α : Type} (bs : Lexical) (roots : Unit → Option (List Tree)) (read : Attempt α) :
    Attempt α :=
  ExceptT.mk (read.run <|> do
    let xs ← roots ()
    guard (!xs.isEmpty)
    return .error (.inr ⟨bs,xs,[],[]⟩))

theorem suspended {α : Type} (bs roots) (read : Attempt α) :
    resultOf (suspend bs roots read) = resultOf read := by
  unfold resultOf suspend
  cases read.run with
  | some => rfl
  | none =>
    cases h : roots () with
    | none => rfl
    | some xs => cases xs <;> rfl

-- Return operands use the same representability boundary as call
-- arguments. Require a one-to-one placement before blaming a particular
-- expression. A pack, an omitted named result or an unknown type is not
-- evidence for a scalar conversion error.
def returnFault (c : Context) (bs : Lexical) (t : Tree) : Option Cause := do
  guard ((header t).kind == "Return" && !bs.deferred)
  let xs ← group t "values"
  guard (xs.length == c.head.outputs.length)
  let actual ← xs.mapM (readType c bs)
  guard (actual.all (·.width == 1))
  (xs.zip (actual.zip c.head.outputs)).findSome? fun (x,value,r) => do
    guard (Types.Family.comparable r.type && QueryFault.incompatible value r.type)
    return QueryFault.mismatch (site c.unit x)

def withOperandFault {α : Type} (c : Context) (bs : Lexical) (t : Tree) (attempt : Attempt α) :=
  let roots := fun (_ : Unit) => do
    match (header t).kind with
    | "ExpressionStatement" => return [← child t "expr"]
    | "Return" => group t "values"
    | "Assignment" => return (← group t "lhs") ++ (← group t "rhs")
    | _ => none
  suspend bs roots (diagnose attempt fun _ => operandFault c bs t <|> returnFault c bs t)

def localIntro (c : Context) (bs : Lexical) (t : Tree) : Attempt (Intro c) :=
  suspend bs (fun _ => group t "values") <|
    diagnose (withOperandFault c bs t (introAt c bs t <|> Raw.Collection.intro c bs t : Option (Intro c)))
      fun _ => QueryFault.localDeclaration c bs t

def testAt (c : Context) (bs : Lexical) (t : Tree) : Attempt (Piece c) :=
  suspend bs (fun _ => (child t "cond").map List.singleton) <|
    diagnose (condition c bs t) fun _ => do operandFault c bs (← child t "cond")

def referenceFault (c : Context) (bs : Lexical) (t : Tree) : Option Cause := do
  let domain ← child t "expr"
  if let some e := operandFault c bs domain then return e
  let first::_ ← group t "bindings" | none
  guard ((header first).kind == "Unary" && (header first).op == "&")
  let some (.fixed ..) := (← expression c bs domain).known | none
  frozenAt c bs domain

def introduced (env : Lexical) (d : Intro c) : Lexical :=
  let keys := d.slots.map Prod.fst
  {env with types := d.slots ++ env.types
            writable := if d.mutableSlots then keys ++ env.writable else env.writable
            frozen := if d.mutableSlots then env.frozen else keys ++ env.frozen}

theorem introducedFrozen {env : Lexical} {d : Intro c} {k : Callee} :
    k ∈ (introduced env d).frozen ↔
      (d.mutableSlots = false ∧ ∃ ty, (k,ty) ∈ d.slots) ∨ k ∈ env.frozen := by
  cases h : d.mutableSlots <;> simp [introduced,h,List.mem_map]

-- A local carries the declared interface (or the initializer's for
-- inference). Its binder is never the identity of that initializer.
-- Resolve before inserting any sibling from a parallel declaration.
def afterDeclaration (c : Context) (bs : Lexical) (t : Tree) (d : Intro c)
    (base : Lexical) : Lexical :=
  let env := introduced base d
  let init := retainedSlots d.discard ((group t "values").getD [])
  let view := fun p => do
    let i ← d.slots.findIdx? (·.1.1 == p)
    let (_,ty@(.callable ..)) ← d.slots[i]? | none
    let h ← if let some node := child t "type" then do
        let .procedure h ← (annotatedPart c bs node).1 | none
        pure h
      else do
        guard (init.length == d.slots.length)
        let node ← init[i]?
        (readType c bs node).bind Types.Part.selected <|> do
          Operand.callbackView c.src c.answers (readType c bs) node (← expression c bs node)
    guard (h.head.signature.key == ty)
    return Types.Part.target (h.bindAt p)
  {env with definitions := fun p => view p <|> env.definitions p}

def priorLines (rev : List (Line c)) (_ : Unit) : List Use :=
  rev.reverse.flatMap fun
    | .inl x => x.uses
    | .inr d => d.values.flatMap Piece.uses

def inBlock (c : Context) (body : Tree) (rs : List (Tree × Read c)) (env : Lexical)
    (params : Promotion.Introductions := []) :
    Attempt (Piece c) := do
  let b ← Raw.block c.unit c.head.key.2 body
  let sel ← Local.passes c.src c.answers c.unit env c.head.key.2 b
  let mut out : List (Line c) := []
  let mut live := env
  let mut opened := params.map Prod.fst
  let mut consulted := []
  for i in [:b.order.length] do
    let some x := b.order[i]? | none
    if ← Catalog.active sel.checking x.path then
      let (t,frame) ← cursor b sel.collecting sel.checking i
      if !params.isEmpty && i == 0 then
        let _ ← Promotion.checked frame (site c.unit body) body.span.1 params
      let frame := {frame with earlier := opened ++ frame.earlier}
      guard (Catalog.visible frame).isSome
      let bs := push c.src c.answers c.unit b live frame
      match (header t).kind with
      | "When" => pure ()
      | "Using" =>
        let added ← Promotion.statement c bs t frame
        let names := added.map Prod.fst
        live := Promotion.extend live added
        opened := names ++ opened
      | "Declaration" =>
        if variableGroup t then
          let d ← preceding (priorLines out) (localIntro c bs t)
          let added ← Promotion.declaration c bs t frame d.slots
          live := Promotion.extend (afterDeclaration c bs t d live) added
          opened := added.map Prod.fst ++ opened
          out := .inr d :: out
        else
          if (details t).promoted then rejectAt (site c.unit t)
          -- An unused declaration still needs its own static derivation.
          let names ← localNames c.unit t
          let here := {bs with frames := hoisted frame :: env.frames}
          if !(names.all fun n => (bs.value n.site).isSome ||
              (bs.definitions n.site).any Types.Part.alias) then
            let some reason := QueryFault.declaration c.src c.answers c.unit here t | none
            throw (Sum.inl reason : Stop)
          for name in names do
            if (bs.value name.site).isSome then continue
            let d ← localDecl c.unit b name.site
            let r := Types.formation c.src c.answers c.unit here.frames here.atUse here.value d.value
            consulted := consulted ++ r.evidence.map (mentioned c.src)
      | _ =>
        if staticSwitch t then continue
        let some (_,read) := Reference.Surface.Opened.unique rs (fun (a,_) =>
          a.span == t.span && (header a).kind == (header t).kind) | none
        out := .inl (← preceding (priorLines out) (read bs)) :: out
  let result ← lines c body out
  return {result with uses := consulted ++ result.uses}

-- The initializer runs outside the new frame, once. Both branches
-- or the entire loop including its post step share one continuation.
def withInit (c : Context) (t : Tree) (bs : Lexical) (next : Read c) : Attempt (Piece c) := do
  if ((header t).wire.roles.lookup "init").isNone then return ← next bs
  let start ← child t "init"
  -- An interval's endpoints see the initializer but not the iterator.
  let atEntry := if (header t).kind == "Range" then "expr" else "body"
  let frame ← controlFrame c.unit t (← child t atEntry)
  guard (Catalog.visible frame).isSome
  let inner := {bs with frames := frame :: bs.frames}
  match (header start).kind with
  | "Declaration" =>
    guard (!(details start).promoted)
    let d ← localIntro c bs start
    guard d.cleanup.isEmpty
    openScope d (← preceding (fun _ => d.values.flatMap Piece.uses) (next (afterDeclaration c bs start d inner)))
  | "Assignment" | "ExpressionStatement" =>
    let init ← withOperandFault c bs start (if (header start).kind == "Assignment" then
      assignment c bs start else statement c bs start)
    sequenceAt c t [init, ← preceding (fun _ => init.uses) (next inner)]
  | _ => none

def loopAt (c : Context) (t : Tree) (cs : Parts (Readers c)) (bs : Lexical) :
    Attempt (Piece c) := do
  let p := site c.unit t
  let loopScope := {bs with jumps := ⟨some p,some p,none⟩}
  let test ← if ((header t).wire.roles.lookup "cond").isSome then testAt c bs t
    else place c p (.exact (.literal (.flag true))) [(.native "bool",.value)]
  let [use] := test.uses | none
  let step ← preceding (fun _ => test.uses) (Readers.atChild cs t "body" loopScope)
    (some (use.operand,true))
  let post ← if ((header t).wire.roles.lookup "post").isSome then
      preceding (fun _ => test.uses ++ (guarded use.operand true step).uses)
        (Readers.atChild cs t "post" bs) (some (use.operand,true))
    else sequenceAt c t []
  guard (!step.later && !post.later && !post.stops)
  node c t (.inheritOdin .branch) [test,guarded use.operand true step,guarded use.operand true post] (fun
    | [check,body,advance] => whileDo p operations.truth check body advance
    | _ => Resolved.malformed "loop arity")
    (actions := .loop p test.actions step.actions post.actions)

def jump (c : Context) (t : Tree) (bs : Lexical) : Option (Piece c) := do
  let p := site c.unit t
  guard ((children t).isEmpty && (header t).name.isEmpty)
  let exit ← match (header t).op with
    | "break" => do pure (Exit.leave p (← bs.jumps.leave))
    | "continue" => do pure (Exit.again p (← bs.jumps.again))
    | "fallthrough" => do
      let (here,sw) ← bs.jumps.fall
      guard (p = here)
      pure (Exit.fall p sw)
    | _ => none
  node c t (.inheritOdin .branch) [] (fun _ => .finish exit) true

def switchAt (c : Context) (t : Tree) (below : List (Tree × Read c)) (env : Lexical) :
    Attempt (Piece c) := do
  -- A #switch splices the selected statements into its surroundings.
  -- It cannot use a runtime switch and give the arms fresh scopes.
  let .node _ _ tags _ := t
  guard (!tags.any (·.tag == "CompileSwitch"))
  let sub ← suspend env (fun _ => (child t "expr").map List.singleton) (Switch.subject c env t)
  let root ← child t "body"
  guard ((header root).kind == "Block")
  let p := site c.unit t
  let rows ← (children root).mapM fun arm => do
    guard ((header arm).kind == "Case")
    let clauses ← group arm "types"
    let some ps := clauses.mapM (Switch.label c env sub) | none
    let xs ← group arm "body"
    let tail := xs.getLast?.filter fun x => (header x).kind == "Other" && (header x).op == "fallthrough"
    let jumps := {env.jumps with leave := some p, fall := tail.map fun x => (site c.unit x,p)}
    let body := fun (_ : Unit) => inBlock c arm below {env with jumps}
    let leaves := fold (fun x (rs : Parts Bool) =>
      if !staticSwitch x && ["Switch","For","Range"].contains (header x).kind then false
      else (header x).op == "break" || rs.any Prod.snd) arm
    return Switch.Clause.mk ps body tail.isSome leaves
  Switch.assemble c t sub rows

def resolveAt (c : Context) (t : Tree) (children : Parts (Readers c)) : Readers c :=
  let below := children.flatMap (fun e => (e.1,e.2.run) :: e.2.below)
  let run : Read c := fun bs => do
    match (header t).kind with
    | "Block" => inBlock c t below bs
    | "ExpressionStatement" => withOperandFault c bs t (statement c bs t)
    | "Return" => withOperandFault c bs t (returnAt c bs t)
    | "Switch" => withInit c t bs (switchAt c t below)
    | "For" => withInit c t bs (loopAt c t children)
    | "Range" => withInit c t bs fun outer => do
      let visit := Readers.atChild children t "body"
      return ← diagnose (Interval.assemble c t outer visit <|> ArrayIteration.assemble c t outer visit)
        (fun _ => referenceFault c outer t)
    | "Other" => jump c t bs
    | "Assignment" => withOperandFault c bs t (assignment c bs t)
    | "Defer" =>
      let task ← Readers.atChild children t "stmt" {bs with deferred := true, jumps := {}}
      guard (!task.later)
      node c t (.inheritOdin .lifetime) [task] Control.ordered false true (actions := .delay task.actions)
    | "If" => withInit c t bs fun bs => do
      let test ← testAt c bs t
      let [use] := test.uses | none
      let yes ← preceding (fun _ => test.uses) (Readers.atChild children t "body" bs)
        (some (use.operand,true))
      let no ← if ((header t).wire.roles.lookup "else").isSome then do
          pure (some (← preceding (fun _ => test.uses ++ (guarded use.operand true yes).uses)
            (Readers.atChild children t "else" bs) (some (use.operand,false))))
        else pure none
      conditional c t test yes no
    | _ => none
  ⟨run,below⟩

-- Package slots are visible through ordinary name lookup. They do
-- not become formal parameters, lexical shadows or constant answers.
def elaborateFrom (base : Lexical) (c : Context) (decl : Decl)
    (spec : Option Specialization := none) : Attempt (Piece c) := do
  let (_,t) ← decl.routine
  let frame ← procedureFrame c.unit decl.value
  -- Lifted bodies can name earlier type and constant witnesses, but
  -- never acquire the invoking scope or the enclosing runtime slots.
  let mut frames := [frame]
  if let some parent := Types.inlineParent c.src c.answers decl then
    let selection ← spec
    let owner ← procedureFrame c.unit parent.value
    let visible := owner.earlier.filter fun e =>
      (selection.types.lookup e.site).isSome || (selection.values.lookup e.site).isSome
    frames := frames ++ [⟨visible,[],[]⟩]
  let types := c.head.inputs.map (fun f => ((f.binder,c.head.key.2),f.param.type))
  let results := resultSlots c
  let base := if c.head.pureFn then outermost c.src c.answers else base
  let env := {outermost c.src c.answers with
    frames
    value := fun p => match spec.bind (fun x => x.values.lookup p) with
      | some v => ScalarInput.constant v
      | none => constants c.src c.answers c.answers p
    types := types ++ results ++ base.types
    writable := results.map Prod.fst ++ base.writable
    frozen := base.frozen
    typeBinders := spec.toList.flatMap fun x => x.types.map Prod.fst
    definitions := match spec with
      | none => formals c.src c.answers c.head.key.1 types
      | some x => specializeFormals c.src c.answers types x}
  if c.head.pureFn then
    guard (!c.head.inputs.any (fun f => Types.pointerBearing env.atUse f.param.type) &&
      !c.head.outputs.any (fun f => Types.pointerBearing env.atUse f.type))
  let params ← Promotion.parameters c env decl.value frame
  let readers := fold (resolveAt c) t
  let code ← if params.isEmpty then readers.run env else do
    guard ((header t).kind == "Block")
    inBlock c t readers.below (Promotion.extend env params) params
  guard (code.stops || c.head.outputs.isEmpty)
  -- Array inputs are private values whose subviews need a stable
  -- lifetime. A locked slice instead borrows its caller's backing.
  let protectedInputs := c.head.inputs.filter fun f => match f.param.type with
    | .fixed .. => true
    | .dynamic _ => c.head.pureFn
    | .slice _ => c.head.pureFn || f.param.permission == .readOnly
    | _ => false
  let code ← if protectedInputs.isEmpty then pure code else do
    let slots := protectedInputs.map (fun f => ((f.binder,c.head.key.2),f.param.type))
    let args ← slots.mapM fun (k,ty) => place c k.1 (.input k ty) [(ty,.value)]
    openScope ⟨site c.unit t,.inheritOdin .declaration,slots,args,false,
      List.replicate slots.length false,[],none,[]⟩ code
  let named ← initializeResults c t code
  node c decl.value (.inheritOdin .call) [named]
    (fun ts => sequence (Control.ordered ts) (.finish (.ret (site c.unit t) []))) true false c.outputs named.actions

def elaborate (c : Context) (decl : Decl) (spec : Option Specialization := none) :=
  elaborateFrom (outermost c.src c.answers) c decl spec

def body (c : Context) (decl : Decl) (spec : Option Specialization := none) : Option (Piece c) :=
  resultOf (elaborate c decl spec)

def diagnostic (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (p : Site) : Option Cause := do
  let h ← Types.signature s a p
  let d ← declared s a p
  let .error (.inl cause) ← (elaborate ⟨s,a,cmd,d.unit,h⟩ d).run | none
  return cause

structure Routine (s : Universe) (cmd : Argv.Command) where
  attach : List (Site × List Item) → Procedure Item (s.files.map Prod.fst) cmd
  targets : List Direct
  tests : List Static.Test
  occurrences : List Use
  actions : Actions

-- Project at the routine boundary, so the graph, allocation,
-- initialization and evaluation rules cannot run a type-only call.
def Routine.uses {s : Universe} {cmd : Argv.Command} (r : Routine s cmd) :=
  r.occurrences.filter (!·.typeOnly)

theorem Routine.executed {s cmd} {r : Routine s cmd} {u} :
    u ∈ r.uses ↔ u ∈ r.occurrences ∧ u.typeOnly = false := by
  simp [Routine.uses]

def Routine.proc {s : Universe} {cmd : Argv.Command} (r : Routine s cmd) := r.attach []

def Routine.calls {s : Universe} {cmd : Argv.Command} (r : Routine s cmd) :=
  r.targets.map (·.head.key)

def closure (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (p : Site)
    (base : Lexical) : Option (Resolved.Env Item → Routine s cmd) := do
  let h ← Types.signature s a p
  let d ← declared s a p
  let c := Context.mk s a cmd d.unit h
  let piece ← resultOf (elaborateFrom base c d)
  if eq : piece.code.val.result = c.outputs then
    return fun slots =>
      ⟨fun early => Layout.withStorage slots early piece.code.property h eq,
        piece.targets,piece.tests,piece.uses,piece.actions⟩
  else none

def routine (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (p : Site) :=
  (closure s a cmd p (outermost s a)).map fun r => r []

theorem origin {s a cmd p r} (ok : routine s a cmd p = some r) :
    Types.signature s a p = some r.proc.head ∧ r.proc.head.key = (p,[]) ∧
    ∃ d, declared s a p = some d ∧ ∃ actual,
      body ⟨s,a,cmd,d.unit,r.proc.head⟩ d = some actual ∧
      r.proc.form = actual.code.val.form [] ∧ r.targets = actual.targets ∧
      r.tests = actual.tests ∧ (r.occurrences = actual.uses ∧ r.actions = actual.actions) ∧
      ∀ early, (r.attach early).head = r.proc.head ∧ (r.attach early).form = r.proc.form := by
  simp only [routine,Option.map_eq_some_iff] at ok
  obtain ⟨_,ok,rfl⟩ := ok
  simp only [closure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨h,found,d,chosen,part,plan,ok⟩ := ok
  split at ok
  · cases ok
    exact ⟨found,(Types.sourceHead found).1,d,chosen,part,plan,rfl,rfl,rfl,⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  · contradiction


-- A fixed callback is a specialization of the analysis context only.
-- Keep every runtime port and the receiver's original signature.
def applicable (s : Universe) (a : Catalog.Answers) (sig : Tree)
    (h : Linking.Head Ground) (x : Specialization) :=
  Types.hasPoly sig || ((declared s a h.key.1).bind (Types.inlineParent s a)).isSome ||
    (x.types.isEmpty && x.values.isEmpty && x.erased.isEmpty && !x.fixed.isEmpty &&
    (Types.signature s a h.key.1).any fun declared =>
      Types.receivesCallback declared && declared.signature.key == h.signature.key &&
      declared.inputs.map (·.binder) == h.inputs.map (·.binder) &&
      declared.outputs.map (·.binder) == h.outputs.map (·.binder))

-- Use the application selected at the parent's call site. The graph
-- starts at ordinary source bodies. Only a site in a derived body
-- can request another instance.
def specialized (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (edge : Direct) :
    Option (Routine s cmd) := do
  let x ← edge.selection
  let key := edge.head.key
  guard (x.substitution == some key.2)
  let d ← declared s a key.1
  let (sig,_) ← d.routine
  guard (applicable s a sig edge.head x)
  let c := Context.mk s a cmd d.unit edge.head
  let piece ← body c d (some x)
  if eq : piece.code.val.result = c.outputs then
    return ⟨fun early => Layout.specialized early piece.code.property edge.head eq,
      piece.targets,piece.tests,piece.uses,piece.actions⟩
  else none

theorem specializedOrigin {s a cmd e r} (ok : specialized s a cmd e = some r) :
    r.proc.head = e.head ∧ ∃ x d, e.selection = some x ∧
      x.substitution = some e.head.key.2 ∧ declared s a e.head.key.1 = some d ∧ ∃ part,
      body ⟨s,a,cmd,d.unit,e.head⟩ d (some x) = some part ∧
      r.proc.form = part.code.val.form [] ∧ r.targets = part.targets ∧
      r.tests = part.tests ∧ (r.occurrences = part.uses ∧ r.actions = part.actions) ∧
      ∀ saved, (r.attach saved).head = e.head ∧ (r.attach saved).form = r.proc.form := by
  simp only [specialized,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,sel,_,key,d,decl,⟨_,_⟩,_,_,_,part,plan,ok⟩ := ok
  split at ok
  · cases ok
    exact ⟨rfl,x,d,sel,by simpa [guard] using key,decl,part,plan,rfl,rfl,rfl,⟨rfl,rfl⟩,
      fun _ => ⟨rfl,rfl⟩⟩
  · contradiction
end Production.Standard.General.Source.Raw.Body
