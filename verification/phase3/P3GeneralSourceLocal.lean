import P3GeneralSourceWhen

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

-- Break and continue need not refer to the same construct. The
-- source position on a fallthrough restricts it to the tail of its case.
structure Destinations where
  leave : Option Site := none
  again : Option Site := none
  fall : Option (Site × Site) := none

-- Access to a scalar constant is lexical. Runtime locals still
-- participate in shadowing, but cannot supply a constant answer.
structure Lexical where
  frames : Frames
  value : Site → Option Constant
  types : List (Callee × Ground)
  writable : List Callee
  deferred : Bool
  jumps : Destinations
  definitions : Types.Lookup
  -- A parameter or an iterator can also lack direct write permission.
  -- Only an explicitly immutable local justifies a :> diagnostic.
  frozen : List Callee
  -- Exact type binders retained when checking a template's storage promises.
  typeBinders : List Site := []

def outermost (s : Universe) (a : Catalog.Answers) : Lexical :=
  ⟨[],constants s a a,[],[],false,{},Types.definitions s a,[],[]⟩

-- An inline type can use the ambient value types. A hoisted ::
-- declaration gets the ambient types at entry to its statement list.
def withInputs (params : List (Callee × Ground)) (base : Types.Lookup) : Types.Lookup :=
  fun p => match params.find? (·.1.1 == p) with
    | some (_,ty@(.callable ..)) =>
      match base p with
      | some (.target h) => if h.head.signature.key == ty then some (.target h) else none
      | _ => some (.value ty)
    | some (_,ty) =>
      if let some elem@(.callable ..) := Types.tableElement ty then
        match base p with
        | some (.tableValue table h) =>
          if table == ty && h.head.signature.key == elem then some (.tableValue table h) else none
        | _ => some (.value ty)
      else some (.value ty)
    | none => base p

-- A table carries its declared element interface, not a particular
-- callback chosen at runtime. Use exactly the prefix that formed the
-- result type. Never search initializers for a convenient callee.
def formalTable (s : Universe) (a : Catalog.Answers) (key p : Site) : Option Types.Part := do
  let d ← declared s a key
  let (sig,_) ← d.routine
  let r := Types.formation s a d.unit [] (Types.definitions s a) (constants s a a) sig
  let .procedure _ ← r.value | none
  let b ← (← r.afterGroup).find? (·.entry.site == p)
  let v@(.tableValue ..) := b.meaning | none
  return v

def formals (s : Universe) (a : Catalog.Answers) (key : Site)
    (params : List (Callee × Ground)) : Types.Lookup :=
  let table := Types.definitions s a
  withInputs params fun p => do
    if let some (_,ty) := params.find? (·.1.1 == p) then
      if (Types.tableElement ty).isSome then return ← formalTable s a key p
      let .target (.mk _ _ slots _) ← table key | none
      return .target (← slots.lookup p)
    table p

-- Use the interface selected during inference. Re-reading the
-- ultimate target's parameter names here would lose renamings at
-- intermediate callback boundaries. Defaults must have a real origin.
def boundTarget (key : Site) (ty : Option Ground) (cb : CallbackBinding)
    (table : Types.Lookup) : Option Types.Part := do
  let (view,defaults) ← if !cb.instanceKey.isEmpty then do
      guard cb.target.isSome
      pure (← ty,[])
    else match cb.target with
    | some k => do
      let .target (.mk h ds [] none) ← table k | none
      let t := ty.getD {h.signature with pureFn := cb.pureFn}.key
      guard (Slot.shaped h.signature t)
      pure (t,ds)
    | none => do pure (← ty,[])
  -- The body sees the receiving port's promises, not those of the
  -- original declaration. An unfixed input dispatches through key.
  let .callable q abi ps rs := view | none
  guard (q == cb.pureFn && ps.length == cb.parameters.length && rs.length == cb.results.length)
  let ins := (ps.zip cb.parameters).map fun (p,(n,k)) => Linking.Formal.mk n k p
  let outs := (rs.zip cb.results).map fun (r,pos) => Result.mk r pos
  let fills ← cb.defaults.mapM fun k => do return (k,← defaults.lookup k)
  return .target (.mk ⟨(cb.target.getD key,cb.instanceKey),q,abi,ins,outs⟩ fills [] none)

def specializeFormals (s : Universe) (a : Catalog.Answers)
    (params : List (Callee × Ground)) (spec : Specialization) : Types.Lookup :=
  let table := Types.definitions s a
  withInputs params fun k => match spec.fixed.lookup k, spec.types.lookup k with
    | some cb,none =>
      -- An anonymous provider has a body at a physical site but no
      -- entry in the table of names. Obtain its own checked header.
      let provider := fun p => table p <|> do
        let d ← declared s a p
        guard ((header d.binder.declaration).kind == "Procedure")
        let (h,ds) ← Types.describe s a p
        return Types.Part.target (.mk h ds [] none)
      boundTarget k ((params.find? (·.1.1 == k)).map Prod.snd) cb provider
    | none,some ty => some (.type ty)
    | none,none => table k
    | _,_ => none

def Lexical.atUse (env : Lexical) := withInputs env.types env.definitions

def localDecl (u : Frontend.Unit) (b : Block) (key : Site) : Option Decl := do
  let all ← globals u b.order
  let d ← Reference.Surface.Opened.unique all (·.item.entry.site == key)
  let vs ← group d.item.declaration "values"
  let ns ← group d.item.declaration "names"
  guard (vs.length == ns.length)
  return ⟨u,d.item,← vs[d.item.slot]?⟩

-- Constants and aliases share a scope at block entry. Outer locals,
-- including formal parameters and named results, may supply types.
-- A variable from this very list has not been introduced there, even
-- if its spelling appears earlier than the :: declaration.
def hoisted (frame : Catalog.Block) : Catalog.Block := ⟨[],[],frame.constants⟩

theorem hoistedNames (frame : Catalog.Block) :
    (hoisted frame).earlier = [] ∧ (hoisted frame).later = [] ∧
    (hoisted frame).constants = frame.constants := ⟨rfl,rfl,rfl⟩

-- A Thor call head can itself be selected before the underlying Odin
-- constant declaration is checked. If a local shadows that head at its
-- spelling, the hoisted reading alone cannot certify the selection.
def stableHeads (frame : Catalog.Block) (d : Decl) : Bool :=
  let hidden := ((frame.earlier ++ frame.later).filter fun v =>
    v.site.2.1 < d.binder.declaration.span.1).map Names.Entry.name
  hidden.isEmpty || fold (α := Bool) (fun t xs =>
    xs.all Prod.snd && !(child t "callee").any fun f =>
      (useAt d.unit f []).any fun use => hidden.contains use.root) d.value

def push (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (b : Block)
    (env : Lexical) (frame : Catalog.Block) : Lexical :=
  let context := hoisted frame :: env.frames
  let ks := frame.constants.map Names.Entry.site
  let fallback := fun (inside : Site → Option Constant) k =>
    if ks.contains k then inside k else env.value k
  let values := expandBy (localDecl u b) (fun inside d => do
    guard (((header d.binder.declaration).wire.roles.lookup "type").isNone)
    (scalarIn context s a a u (fallback inside) d.value).bind Constant.freeze) ks
  let inheritPart := fun (inside : Types.Lookup) k =>
    if ks.contains k then inside k else env.atUse k
  let defs := expandBy (localDecl u b) (fun inside d =>
    if stableHeads frame d then Types.definition s a context (fallback values) (inheritPart inside) d else none) ks
  {env with frames := frame :: env.frames, value := fallback values, definitions := fun k =>
    if ks.contains k then defs k else env.definitions k}

namespace Local
open Question

-- During collection expose only declarations from earlier decisions.
-- During checking expose the full constant frame and the runtime
-- variables strictly before the condition in the selected arm.
def frameAt (b : Block) (first : Option Catalog.Answers) (soFar : Catalog.Answers)
    (key : Callee) : Option Catalog.Block := do
  match first with
  | none => LocalWhen.collecting b.layout soFar key
  | some collected =>
    let before := b.variables.filter (fun v => v.item.site.2.1 < key.1.2.1)
    guard (before.all fun v => (Catalog.active soFar v.path).isSome)
    LocalWhen.statements b.layout collected (Catalog.present soFar before) []

-- Decide one switch in one lexical frame. All its case bits are
-- installed together before collecting any declarations from its arms.
def switchDecisions (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (env : Lexical) (sub : Substitution) (t : Tree) : Option Decisions := do
  let arms ← staticCases t
  let read := scalarIn env.frames s a a u env.value
  let subject ← ((header t).wire.roles.lookup "expr").mapM fun _ => do
    read (← child t "expr")
  let rows ← arms.mapM fun x => do return (← group x "types",some x.span)
  let defaults := rows.filter (·.1.isEmpty)
  guard (defaults.length ≤ 1)
  let selected ← Body.Switch.first (Body.Switch.staticTest u read subject)
    (some (defaults.head?.bind Prod.snd)) rows
  return arms.map fun arm => ((site u arm,sub), selected == some arm.span)

def scan (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Lexical)
    (sub : Substitution) (b : Block) (first : Option Catalog.Answers) :
    Option Decisions := do
  let mut ds : Decisions := []
  for x in b.order do
    let isSwitch := staticSwitch x.item
    if isSwitch || (header x.item).kind == "When" then
      let prior := answers ds
      if ← Catalog.active prior x.path then
        let cond ← if isSwitch then some x.item else child x.item "cond"
        let k := (site u cond,sub)
        let frame ← frameAt b first prior k
        let env := push s a u b bs frame
        if isSwitch then
          ds := ds ++ (← switchDecisions s a u env sub x.item)
        else
          let v ← if sub.isEmpty then
              (← scalarIn env.frames s a a u env.value cond).flag?
            else do
              let answer ← Types.readScoped s a u env.frames env.atUse env.value cond
              (← answer.scalar).flag?
          ds := ds ++ [(k,v)]
  return ds

def passes (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (env : Lexical)
    (sub : Substitution) (b : Block) : Option Selection := do
  let one ← scan s a u env sub b none
  let two ← scan s a u env sub b (some (answers one))
  return ⟨sub,a,answers one,answers two⟩

theorem phases {s a u env sub b sel} (ok : passes s a u env sub b = some sel) :
    ∃ first second, scan s a u env sub b none = some first ∧
      scan s a u env sub b (some (answers first)) = some second ∧
      sel = ⟨sub,a,answers first,answers second⟩ := by
  simp only [passes,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨one,h,two,k,rfl⟩ := ok
  exact ⟨_,_,h,k,rfl⟩

end Local
end Production.Standard.General.Source.Raw
