import P3GeneralSourceStatements

/- A lexical declaration introduces a new region. Evaluate all
   initializers in the old environment. Only the continuation runs
   with the complete group and its fresh serial. -/
namespace Production.Standard.General.Source.Raw.Body
open PartC (Callee Site)
open ThorFrontParse (Tree)
open Sequence.Fold Control Equations Resolved.Core
set_option autoImplicit false

variable {c : Context}

def ascribed (c : Context) (env : Lexical) (t : Tree) : Option Ground := do
  let name ← child t "type"
  Slot.localType c.src c.answers c.unit env.frames env.value env.atUse name

-- A hoisted type supplies source uses but never a call in the
-- statement stream. A parameter's identity is not a procedure body.
def mentioned (s : Universe) (m : Types.Mention) : Use :=
  let k := m.provider.key
  let ty := m.provider.signature.key
  let x := if (declarations s).contains k.1 then
      Operand.exact (.typed ty (.callback (some k)))
    else Operand.input k ty
  ⟨x,[],[],m.atUse,m.transfers,true,m.request⟩

theorem mentionStatic (s : Universe) (m : Types.Mention) :
    (mentioned s m).typeOnly ∧ (mentioned s m).sinks = [] ∧
      (mentioned s m).transfers = m.transfers ∧
      (mentioned s m).request = m.request := ⟨rfl,rfl,rfl,rfl⟩

-- When a query needs ordinary expression placement (for example,
-- a callback whose body must establish a #ro input), keep the very
-- same operand and its conversion requirements. Discard the executable
-- layout before constructing the enclosing declaration.
def examine (c : Context) (env : Lexical) (t : Tree) (xs : Types.Children) :
    Option (Types.Part × Use) := do
  guard ((header t).kind == "Call")
  let .query ← role t xs "callee" | none
  let call ← Types.queryCall t
  let x ← expression c env call
  let edge ← x.callView
  guard (!x.explicitJob)
  let pos := site c.unit call
  let code : Plan c ← Operand.staged [c.head.key] x [] (pos,edge.output)
  let callback := Operand.callbackView c.src c.answers (readType c env) call x
  let answer ← Types.inspect [.applied edge.head.outputs callback]
  return (answer,⟨x,[],[],pos,code.transfers,true,none⟩)

theorem examined {c env t xs answer use} (ok : examine c env t xs = some (answer,use)) :
    role t xs "callee" = some Types.Part.query ∧ use.typeOnly ∧ use.sinks = [] ∧
    ∃ call e ty, Types.queryCall t = some call ∧ expression c env call = some use.operand ∧
      use.operand.callView = some e ∧ e.head.outputs ≠ [] ∧
      Application.query e.head.outputs = some ty ∧ answer.ground = some ty := by
  unfold examine at ok
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,f,callee,rest⟩ := ok
  cases f <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨call,query,x,found,e,edge,_,_,plan,_,a,check,rfl,rfl⟩ := rest
  obtain ⟨rs,cb,ty,same,ne,out,matchType⟩ := Types.inspected check
  cases same
  exact ⟨callee,rfl,rfl,call,e,ty,query,found,edge,ne,out,matchType⟩

-- Carry obligations through a surrounding type expression. A compile-
-- time choice contributes only its condition and the selected branch.
def annotatedPart (c : Context) (env : Lexical) :=
  fun root =>
    let native := (FileRules.mode c.unit).map (·.nativeBounds (c.cmd.has "--odin-compatible"))
    let report := Types.inScope (α := Use) c.unit (fun outer t xs =>
      -- Parameter names belong to the nested type, without variables
      -- in the enclosing activation. Use exactly the declaration rule.
      if outer.inHeader then
        let (v,notes) := Types.formationStep c.src c.answers c.unit env.value outer t xs native
        (v,notes.map (mentioned c.src))
      else
        let usual := Types.readPart c.src c.answers c.unit outer.frames outer.lookup env.value t xs native
        match examine c env t xs with
        | none =>
          -- Purely structural operands may have no executable layout.
          -- Keep their selected bodies and provider duties as well.
          if let some Types.Part.query := role t xs "callee" then
            let r := Types.formationAt c.src c.answers c.unit outer.frames outer.lookup env.value t
              (fun p => do
                let (k,ty) ← env.types.find? (·.1.1 == p)
                guard (env.writable.contains k)
                return ty) native
            (r.value,r.evidence.map (mentioned c.src))
          else (usual,[])
        | some (answer,use) =>
          if usual.any (fun r => r.ground != answer.ground) then (none,[])
          else (usual <|> some answer,[use])) ⟨env.frames,env.atUse,false⟩ root
    (report.value,report.evidence)

def annotationAt (c : Context) (env : Lexical) (t : Tree) :
    Option (Option Ground × List Use) := do
  if ((header t).wire.roles.lookup "type").isNone then return (none,[])
  let (some a,uses) := annotatedPart c env (← child t "type") | none
  return (some (← a.ground),uses)

-- Retire the slots after the complete lexical continuation, including
-- its defers, on each structured exit. Values are captured before writes.
def cells (fields : List (Site × Slot.Shape)) (vs : List Item)
    (k : List Item → Term Item) : Term Item :=
  if fields.length = vs.length then
    let alloc := (fields.zip vs).map fun ((p,rep),v) => rep.create p v
    .bind (Control.ordered alloc) fun slots =>
      .ensure (k slots) (fun _ => Control.ordered ((fields.zip slots).reverse.map fun ((p,_),x) =>
        operations.prim p .retire [x]))
  else Resolved.malformed "local initializer width"

def fieldsOf (c : Context) (slots : List (Callee × Ground)) :=
  slots.mapM fun (k,t) => do return (k.1,← Slot.localShape c.src c.answers (Types.definitions c.src c.answers) t)

structure Intro (c : Context) where
  atDecl : Site
  tag : Source.Rule
  slots : List (Callee × Ground)
  values : List (Piece c)
  mutableSlots : Bool
  discard : List Bool
  cleanup : List Site
  annotation : Option (Option Ground)
  inspected : List Use

def retainedSlots {α : Type} (mask : List Bool) (xs : List α) : List α :=
  (xs.zip mask).filterMap fun (x,blank) => if blank then none else some x

-- Match each erased tilde to the immediately preceding binder. A
-- discarded result consumes a position but cannot register a cleanup.
def markers (c : Context) (t : Tree) (names : List Names.Entry) : Option (List Site) := do
  let mut out := []
  for (lo,hi,replacement) in (details t).edits do
    if replacement == "=" then continue
    guard (replacement == "" && (ThorFrontLex.decode
      (ThorIndexRoute.field c.unit.file.raw (lo,hi))) == some "~")
    let n ← (names.takeWhile (fun n => n.site.2.2 ≤ lo)).getLast?
    guard (n.name != "_" && !out.contains n.site)
    out := n.site :: out
  return out

-- Retain the source type before specialization. Only substitute at
-- the original type binders, so local definitions shadow them normally.
-- Outer none means no ascription to check, inner none an unread type.
def templateType (c : Context) (env : Lexical) (t : Tree) : Option (Option Ground) := do
  guard (!env.typeBinders.isEmpty)
  let ann ← child t "type"
  let symbolic := fun p => if env.typeBinders.contains p then
      some (Types.Part.type (.declared (p,[]))) else env.atUse p
  return Slot.localType c.src c.answers c.unit env.frames env.value symbolic ann

-- A cleanup plan and a permission rule come from the same markers.
def introAt (c : Context) (env : Lexical) (t : Tree) : Option (Intro c) := do
  guard (variableGroup t)
  let ns ← localNames c.unit t
  let owners ← markers c t ns
  let mask := ns.map (·.name == "_")
  let raw ← group t "values"
  guard (owners.isEmpty || (!raw.isEmpty && ((header t).wire.roles.lookup "type").isNone))
  guard (ns.length > 0)
  let (ascription,inspected) ← annotationAt c env t
  let types ← if let some ty := ascription then do
      pure (List.replicate ns.length ty)
    else do
      let operands ← raw.mapM (expression c env)
      guard (operands.all (fun x => 0 < x.width))
      pure (← operands.mapM Operand.inferred).flatten
  guard (types.length == ns.length)
  -- Check even discarded slots. Only initialized structural values
  -- can lack an addressable storage representation.
  let reps ← (types.filter fun ty => !Columns.structural ty).mapM (Slot.localShape c.src c.answers env.atUse)
  let wanted : Wiring.Pack := types.map (fun ty => (ty,.value))
  let initial ← if raw.isEmpty then do
      guard (reps.length == types.length)
      let zeros ← reps.mapM (fun rep => rep.zero)
      pure [← node c t (.inheritOdin .representation) [] (fun _ => Control.values zeros) false false wanted
        (.zero types)]
    else distribute c env raw wanted mask
  let mutSlots := !(details t).edits.any (·.2.2 == "=")
  let tag := if !owners.isEmpty then Source.Rule.extension "scope-owner"
    else if mutSlots then .inheritOdin .declaration else .extension "binding-immutable"
  let slots := (ns.map fun n => (n.site,c.head.key.2)).zip types
  let sinks ← (slots.zip mask).mapM fun ((k,ty),blank) => do
    if blank then return Sink.ignore
    if owners.contains k.1 then
      -- A numeric binding retains its own value, even from a borrowed
      -- input. No reference escapes through that copy.
      if (numberKind ty).isSome then return .ignore
      guard (ty == Slot.ints || ty == .native "string" || (match ty with | .slice _ => true | _ => false))
      -- The marker controls cleanup. A dynamic array's immutable
      -- header may still expose writable elements.
      return .auto k (mutSlots || ty == Slot.ints)
    return .bind k ty mutSlots
  return ⟨site c.unit t,tag,retainedSlots mask slots,routeResults initial sinks,mutSlots,mask,owners,
    templateType c env t,inspected⟩

def resume (xs : List Callee) (env : Layout.Activation Item) (body : Plan c)
    (vs : List Item) (serial : Nat) : Term Item :=
  match Resolved.extend env.locals xs vs serial with
  | some locals => Layout.instantiate body {env with locals}
  | none => Resolved.malformed "local arity"

theorem bound {keys env vs n locals} (body : Plan c)
    (ok : Resolved.extend env.locals keys vs n = some locals) :
    let next := {env with locals}
    ∃ tree, Specified (c.src.files.map Prod.fst) c.cmd (body.val.rule next)
      (derive (body.val.rule next) (body.val.form [])) (body.val.form []) tree ∧
      resume keys env body vs n = evaluate tree := by
  simp only [resume,ok]
  exact Layout.atEnvironment _ _

-- Immutable arrays also have an addressable lifetime. Keep the owner
-- private and expose a protected borrow. Slice headers are already
-- independent values and need no new backing allocation.
def locked (slots : List (Site × Slot.Shape)) (vs : List Item) (k : List Item → Term Item) : Term Item :=
  match slots,vs with
  | [],[] => k []
  | (p,s@(.numeric _))::more,v::xs =>
    cells [(p,s)] [v] fun here => locked more xs fun rest => k (here ++ rest)
  | (p,s@(.fixed ..))::more,v::xs =>
    cells [(p,s)] [v] fun
      | [.backing w] => locked more xs fun rest => k (.backing (Fixed.protect w)::rest)
      | _ => Resolved.malformed "immutable array slot"
  | _::more,v::xs =>
    let y := match v with
      | .data (.view w) => Item.data (.view (Slot.lock w))
      | _ => v
    locked more xs fun rest => k (y::rest)
  | _,_ => Resolved.malformed "immutable binding width"

-- Keep the tail as an open region. Its meaning is derived from its
-- checked layout at every actual extension, exactly as for a call.
-- Read each marked slot on exit before disposing of the local cells.
-- The reversed list follows result positions, even for a single call
-- supplying several results among other expressions.
def releases (slots : List (Callee × Ground)) (owners : List Site) (locals : List Item) :=
  (slots.zip locals).reverse.filterMap fun ((k,ty),v) =>
    if owners.contains k.1 then
      if (numberKind ty).isSome then some (operations.prim k.1 (.exactOp .destroy) [v])
      else some (Term.bind (Slot.read k.1 ty v) fun
        | [x] => Slot.dispose k.1 x
        | _ => Resolved.malformed "cleanup slot width")
    else none

-- Column descriptors and copied rows use values. Keep ordinary
-- cells in order and reinsert the values at their original positions.
def protectColumns (mutable : Bool) : Item → Item
  | .array cols => .array (cols.map fun x => match x with
    | .data (.view w) => .data (.view (if mutable then w else Slot.lock w))
    | _ => x)
  | x => x

def interleave (mutable : Bool) : List (Ground × Item) → List Item → Option (List Item)
  | [],[] => some []
  | [],_ => none
  | (ty,v)::more,locals => do
    if Columns.structural ty then
      return protectColumns mutable v :: (← interleave mutable more locals)
    let x::xs := locals | none
    return x :: (← interleave mutable more xs)

-- An immutable alias may forward a declaration's body evidence.
-- Resolve the alias only in its continuation. Its own initializer
-- was read in the enclosing frame. Mutable slots keep their original
-- identity even if the currently stored value happens to be known.
def fixedOrigins (d : Intro c) : List (Callee × Layout.Origin) :=
  if d.mutableSlots then [] else
  let source := d.values.flatMap fun x =>
    let n := x.code.val.result.length
    match n,x.actions with
    | 1,.value _ (.exact (.typed _ (.callback (some k)))) => [some (Layout.Origin.declaration k)]
    | 1,.value _ (.input k (.callable ..)) => [some (.localSlot k)]
    | _,_ => List.replicate n none
  (d.slots.zip (retainedSlots d.discard source)).filterMap fun ((k,_),via) =>
    via.map (k,·)

def through (origins : List (Callee × Layout.Origin)) (t : Layout.Transfer) : Layout.Transfer :=
  match t.origin with
  | .localSlot k => {t with origin := (origins.lookup k).getD t.origin}
  | _ => t

def inside (d : Intro c) (uses : List Use) :=
  if d.mutableSlots then uses else
  let origins := fixedOrigins d
  if origins.isEmpty then uses else
  uses.map fun u => {u with transfers := u.transfers.map (through origins)}

theorem keepsMutable {d : Intro c} (w : d.mutableSlots) (xs) : inside d xs = xs := by
  simp [inside,w]

theorem throughSite (origins t) : (through origins t).atUse = t.atUse := by
  unfold through
  split <;> rfl

def openScope (d : Intro c) (rest : Piece c) : Option (Piece c) := do
  let fields ← fieldsOf c (d.slots.filter fun (_,t) => !Columns.structural t)
  let code ← Layout.compose [c.head.key] d.atDecl d.tag (d.values.map Piece.code) []
    (fun env _ args => declare (Control.ordered args) (fun vs n =>
      let next := fun locals =>
        let body := resume (d.slots.map Prod.fst) env rest.code locals n
        if d.cleanup.isEmpty then body else
          Term.ensure body fun _ => Control.ordered (releases d.slots d.cleanup locals)
      if vs.length != d.discard.length then Resolved.malformed "declaration result width" else
        let kept := retainedSlots d.discard vs
        let allocate := if d.mutableSlots then cells else locked
        if fields.length == kept.length then allocate fields kept next else
        let pairs := (d.slots.map Prod.snd).zip kept
        let stored := pairs.filterMap fun (t,x) => if Columns.structural t then none else some x
        allocate fields stored fun locals =>
          match interleave d.mutableSlots pairs locals with
          | some values => next values
          | none => Resolved.malformed "binding layout"))
  return ⟨code,d.values.flatMap Piece.targets ++ rest.targets,rest.stops,false,
    d.values.flatMap Piece.tests ++ rest.tests,d.inspected ++ d.values.flatMap Piece.uses ++ inside d rest.uses,
    .scope d.atDecl d.slots d.mutableSlots d.discard d.cleanup d.annotation (d.values.map Piece.actions) rest.actions⟩

-- A declaration starts a new continuation, not a new cleanup scope.
-- Operations before it enclose the continuation, so their defers run last.
abbrev Line (c : Context) := Piece c ⊕ Intro c

def lines (c : Context) (body : Tree) (rev : List (Line c)) : Option (Piece c) := do
  let mut tail := []
  for x in rev do
    match x with
    | .inl step => tail := step :: tail
    | .inr d => tail := [← openScope d (← sequenceAt c body tail)]
  sequenceAt c body tail

end Production.Standard.General.Source.Raw.Body
