import P3GeneralSourceContracts
import P3GeneralSourceOpenings
import P3GeneralSourceContainerCalls

/- The direct-call pass sees the entire selected catalog. Linking uses
   the same elaboration for the possibly smaller executable graph. A
   successful pass hands the graph to the remaining checks. -/
namespace Production.Standard.General.Source.Raw.Check
open PartC (Platform Effect)
open ThorShipReads (World)
open Sequence.Fold
set_option autoImplicit false

def tests {s cmd} (ms : Members s cmd) :=
  (allRows ms).flatMap Body.Routine.tests

-- An unavailable control is different from a disabled feature. Check
-- procedure types as well as calls, even on declarations with no users.
-- Top-level selection comes from the ordinary catalog. Nested static
-- branches wait for their own elaboration with the local environment.
def openings (u : Frontend.Unit) (t : ThorFrontParse.Tree) : List PartC.Site :=
  fold (fun x xs =>
    if (header x).kind == "When" || staticSwitch x then []
    else ((Features.occurrence x).map (site u)).toList ++ xs.flatMap Prod.snd) t

-- Unlike a type error, an invalid initializer is a syntax error
-- even inside an inactive arm. Its span starts at the modifier,
-- before the first binder carried by the declaration node.
def misplaced (u : Frontend.Unit) (t : ThorFrontParse.Tree) : Option PartC.Site :=
  fold (fun x xs =>
    let direct : Option PartC.Site := do
      let init ← child x "init"
      guard ((header init).kind == "Declaration" && (details init).promoted)
      let tk ← u.pieces.reverse.find? (·.pos < init.span.1)
      guard (ThorFrontParse.txt tk == "using")
      return (path u,tk.pos,ThorFrontParse.finish tk)
    direct <|> xs.findSome? Prod.snd) t

def controls (a : Catalog.Answers) (page : Page) : Preflight := Id.run do
  let (u,t) := page
  if let some p := misplaced u t then return .invalid ⟨"check","program-odin",p,[]⟩ []
  let some policy := Features.policy u | return .incomplete
  let allowed := policy.allows (ThorFrontParse.thorMode u.file.name false)
  let some ds := items u [] t [] | return .incomplete
  return Static.combine (fun d =>
    match Catalog.active a d.path with
    | none => .incomplete
    | some active => Checks.retained active fun _ =>
      if (header d.item).kind == "Declaration" && (details d.item).promoted then
        .invalid ⟨"check","program-odin",site u d.item,[]⟩ []
      else if allowed then .ready
      else Static.combine (fun p => .invalid ⟨"check","program-odin",p,[]⟩ []) (openings u d.item)) ds

def enabledFiles (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) : Preflight :=
  if cmd.flags.any (fun x => x.startsWith "-feature:" || x.startsWith "--feature:") then .incomplete
  else Static.combine (controls a) s.files

def lifecycle {s cmd} (m : Member s cmd) : Preflight := Id.run do
  if m.tags.hooks.isEmpty then return .ready
  let bad := Preflight.invalid ⟨"check","program-odin",m.key,[]⟩ []
  if m.tags.hooks.length != 1 || cmd.flags.contains "-disable-init-fini" ||
      cmd.flags.contains "--disable-init-fini" then return bad
  let some r := m.code | return .incomplete
  let h := r.proc.head
  if !h.inputs.isEmpty || !h.outputs.isEmpty then return bad
  if h.pureFn then return .incomplete
  if h.convention == "contextless" then return .ready
  let some (u,_) := s.files.find? (fun f => path f.1 == m.key.1) | return .incomplete
  match (Features.policy u).map (·.context) with
  | none => return .incomplete
  | some false => return bad
  | some true => return if h.convention == "odin" then .ready else .incomplete

-- A parameter with a fixed non-callable type can never supply the
-- required callback. This conclusion needs no specializations. For a
-- generic parameter, only the instance knows its actual callable type.
def fixedCallbackFault (s : Universe) (a : Catalog.Answers) (d : Decl) : Option Cause := do
  let (sig,_) ← d.routine
  let fs ← Types.formals sig
  let ds := fs.filter fun f => typeParameter f && (child f "default").isSome
  guard (!ds.isEmpty)
  let (bs,_,_) ← abstractFields s a d sig
  let read := Types.signatureReader s a d.unit (Types.definitions s a) (constants s a a)
  ds.findSome? fun f => do
    let [n] ← group f "names" | none
    let key := site d.unit n
    guard (bs.any (·.entry.site == key))
    let .error atUse ← Types.queryBinding read (bs.takeWhile (·.entry.site != key))
      (← child f "default") | none
    return ⟨"check","call-type",site d.unit atUse,[]⟩

-- Only the elaboration of an active declaration can supply a cause.
-- An absent entry by itself says nothing about whether the program is
-- invalid. Success and diagnostic readings share the same elaborator.
def explanation (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) : Option Cause := do
  if let some ms := primary s a cmd then
    -- If ordinary declarations passed, only a demanded specialization
    -- can explain failure of the ensuing instance sweep.
    return ← Body.failedAt (s := s) (cmd := cmd) a (seeds a ms) ((declarations s).length + 1) []
  (← active s a).findSome? fun k => do
    if let some (.record key layout) := Types.definitions s a k then
      guard (key.1 == k)
      let .error p ← layout () | none
      return ⟨"check","program-odin",p,[]⟩
    if let some (pos,ty) := Types.inputFault s a k then
      return ⟨"check","binding-slice",pos,[ty]⟩
    if let some d := declared s a k then
      if let some (sig,_) := d.routine then
        if Types.hasPoly sig then
          if let some n := Types.inlineFault d.unit sig then
            return ⟨"check","call-default",site d.unit n,[]⟩
          if let some n := Types.binderFault sig then
            return ⟨"check","program-odin",site d.unit n,[]⟩
          if let some (rule,n) := Types.defaultFault sig then
            return ⟨"check",rule,site d.unit n,[]⟩
          if let some cause := fixedCallbackFault s a d then return cause
      if let some cause := QueryFault.signature s a d then return cause
      if let some cause := QueryFault.declaration s a d.unit (outermost s a) d.binder.declaration then
        return cause
    Body.diagnostic s a cmd k

-- A purity obligation concerns the selected body, even if a particular
-- argument or branch would cause no bytes to be written. Look for the
-- resolved operation, never an identifier spelling. Keep the use site.
def consoleSites : Operand → List PartC.Site
  | .series ⟨p,.service (.console _),_⟩ .. => [p]
  | .unwrap _ x xs => consoleSites x ++ xs.flatMap consoleSites
  | .directive _ _ x => consoleSites x
  | .dispatch _ _ _ x xs => consoleSites x ++ xs.flatMap consoleSites
  | .choice _ xs _ | .call _ xs | .compute _ _ xs | .series _ _ xs =>
    xs.flatMap consoleSites
  | _ => []

def consoleUses {s cmd} (rs : Body.Rows s cmd) :=
  rs.filterMap fun r => do
    let p ← r.uses.findSome? fun u => (consoleSites u.operand).head?
    return (r.key,p)

def outputWithin (sites : List (PartC.Callee × PartC.Site)) (cone : List PartC.Callee) :=
  sites.findSome? fun (key,p) => if cone.contains key then some p else none

def pureOutput {s cmd} (rs : Body.Rows s cmd) : Option Cause := do
  let sites := consoleUses rs
  guard (!sites.isEmpty)
  rs.findSome? fun r => do
    guard r.proc.head.pureFn
    let p ← outputWithin sites (Body.needed rs r.key)
    return ⟨"check","pure-io",p,[r.key.1]⟩

-- A declaration can require an adapter independently of substitution.
-- A value parameter occupies one slot even before its type is known.
-- For packs use the known width or leave placement to specialization.
-- Derive only the duty at a fixed port. Do not infer a call result,
-- instantiate a template or check an overridden default's other types.
abbrev WrittenCheck := Policy.Reference ⊕ Equations.Layout.Transfer

-- A template can have a concrete callback port even though *another*
-- argument has an unknown type. Read the port at the definition, with
-- earlier binders shadowing package names. Never choose an instance
-- or assume a substitution to decide an unused header.
def independentPorts (s : Universe) (a : Catalog.Answers) (d : Decl) :
    Option (List (Option Ground)) := do
  let (sig,_) ← d.routine
  let fs ← Types.formals sig
  let mut scope : List Names.Entry := []
  let mut ports := []
  let base := Types.definitions s a
  for f in fs do
    let ns ← Types.fieldNames f
    let ps := (child f "type").toList.flatMap polymorphic
    scope := ps.map (fun n => Names.Entry.mk (header n).name (site d.unit n) .fileOnly []) ++ scope
    let ty := do
      guard ps.isEmpty
      let read := Types.readScoped s a d.unit [⟨scope,[],[]⟩] base (constants s a a)
      let t@(.callable ..) ← (← read (← child f "type")).ground | none
      return t
    ports := ports ++ List.replicate ns.length ty
    scope := (← parameterNames d.unit f) ++ scope
  return ports

def fixedPorts (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (read : ThorFrontParse.Tree → Option Types.Part) (t : ThorFrontParse.Tree) :
    Option (List WrittenCheck) := do
  let f ← child t "callee"
  let selected ← read f
  let args ← group t "args"
  let actuals ← args.mapM fun arg => do
    let term ← if (header arg).kind == "FieldValue" then child arg "value" else some arg
    let v := read term
    let width ← if (header term).kind == "Ident" then some 1 else v.map Types.Part.width
    return (v,← Direct.argument u arg width,width)
  let ports ← match selected with
    | .generic g => do
      let .inr entry ← binding s a u f bs | none
      let types ← independentPorts s a (← declared s a entry.site)
      guard (g.names.length == types.length)
      let src := Invocation.mk (← spelling u f) (actuals.map (·.2.1.2))
      let (placed,_) ← Rest.groupAt t g.names g.rest src
      pure (placed.args.map fun row => row.positions.map fun i => types[i]?.join)
    | .target (.mk h defaults ..) => do
      guard (Types.receivesCallback h)
      let c ← Direct.route u t f (actuals.map (·.2.2)) h defaults
      pure ((← c.inputs).map fun row => row.map (some ·.1))
    | _ => none
  guard (args.length == ports.length)
  return ((args.zip actuals).zip ports).flatMap fun ((arg,v,(pos,_),_),ps) =>
    match v,ps with
    | some q@(.target _),[some ty] | some q@(.family _),[some ty]
    | some q@(.applied [_] (some _)),[some ty] =>
      let notes := Types.argumentAt s u arg pos q [ty]
      ((notes.getD []).flatMap (·.transfers)).map Sum.inr
    | _,_ => []

-- Declaration policy observes written references even if a caller
-- supplies the result type or no instance is requested. A dormant
-- operand never selects a body. Field labels are not references.
def writtenChecks (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (root : ThorFrontParse.Tree) : List WrittenCheck :=
  let read := Types.readScoped s a u bs (Types.definitions s a) (constants s a a)
  fold (α := List WrittenCheck) (fun t xs =>
    let atRole := fun name =>
      ((child t name).bind fun x => part xs x.span).getD []
    match (header t).kind with
    | "Procedure" | "ProcedureType" | "Field" => []
    | "FieldValue" => atRole "value"
    | "WhenExpr" =>
      let arm := do
        let b ← scalarIn bs s a a u (constants s a a) (← child t "cond")
        return atRole (if ← b.flag? then "x" else "y")
      atRole "cond" ++ arm.getD []
    | "Ident" | "Selector" =>
      match binding s a u t bs with
      | some (.inr e) => [.inl ⟨e.site,Direct.nameSite u t,.read⟩]
      | _ => atRole "expr"
    | "Call" => xs.flatMap Prod.snd ++ (fixedPorts s a u bs read t).getD []
    | _ => xs.flatMap Prod.snd) root

def templateChecks (s : Universe) (a : Catalog.Answers) (d : Decl) : List WrittenCheck :=
  Id.run do
    let some (sig,_) := d.routine | return []
    if !Types.hasPoly sig then return []
    let some fs := Types.formals sig | return []
    let mut scope : List Names.Entry := []
    let mut checks := []
    let rs := (child sig "results").toList.flatMap children
    for f in fs ++ rs do
      let ps := (child f "type").toList.flatMap polymorphic
      let types := ps.map fun n => Names.Entry.mk (header n).name (site d.unit n) .fileOnly []
      scope := types ++ scope
      let read := writtenChecks s a d.unit [⟨scope,[],[]⟩]
      if let some ty := child f "type" then checks := checks ++ read ty
      if let some arg := child f "default" then checks := checks ++ read arg
      let some names := parameterNames d.unit f | return checks
      scope := names ++ scope
    return checks

def signatureChecks {s cmd} (a : Catalog.Answers) (ms : Members s cmd) : Preflight := Id.run do
  let some ds := ms.mapM (fun m => declared s a m.key) | return .incomplete
  if let some e := ds.findSome? (fixedCallbackFault s a) then return .invalid e []
  let notes := ds.flatMap (declarationNotes s a) ++ (allRows ms).flatMap Body.Routine.headerNotes
  let written := ds.flatMap (templateChecks s a)
  let reads := notes.flatMap fun m => match m.request with
    | some c => references c
    | none => [Policy.Reference.mk m.provider.key.1 m.atUse .read]
  -- Declaration policy itself is checked once by inspectMembers.
  if let some error := (reads ++ written.filterMap Sum.getLeft?).findSome? (Policy.forbidden (tags ms)) then
    return .invalid error []
  let duties := notes.flatMap (·.transfers) ++ written.filterMap Sum.getRight?
  if duties.isEmpty then return .ready
  let rs := allRows ms
  let some fs := Views.close (Views.propagate rs) (rs.flatMap Views.initial) (Views.capacity rs)
    | return .incomplete
  let needs := duties.flatMap (Views.proofAt rs fs)
  if needs.isEmpty then return .ready
  -- Possible edges prevent admission. Only established edges can
  -- justify reporting a specific write as the cause.
  let some actual := Views.close (Views.propagateWith false rs) (rs.flatMap Views.initial) (Views.capacity rs)
    | return .incomplete
  let sure := duties.flatMap (Views.proofAt rs actual)
  if let some e := (needs.filter sure.contains).findSome? Views.accessCause then return .invalid e []
  return .incomplete

def inspectMembers {s cmd} (a : Catalog.Answers) (ms : Members s cmd) :=
  Checks.peers (signatureChecks a ms) <|
  Checks.peers (Static.combine lifecycle ms) <|
    Checks.peers (Checks.peers (Static.files s a) (Static.combine Static.verdict (tests ms)))
    (Checks.requires (Checks.declarations (tags ms) (refs ms)) fun _ =>
    match pureOutput (allRows ms) with
    | some e => .invalid e []
    | none =>
      if closed ms && noAlloc a ms then Ownership.check a ms else
      match Views.issue (allRows ms) <|> allocationFault a ms with
      | some e => .invalid e []
      | none => .incomplete)

theorem signaturesChecked {s cmd a} {ms : Members s cmd} (ok : inspectMembers a ms = .ready) :
    signatureChecks a ms = .ready := (Checks.clean.mp ok).1

-- Global declaration arity is checked at file scope, including both
-- sides of a 'when'. Unlike local unpacking, an ordinary call is one
-- expression here, whatever its return signature. Let value-producing
-- Thor forms (in particular switch results) use their own pack rules.
def singleForm : ThorFrontParse.Tree → Bool
  | .node r _ fs _ =>
    ["Ident","Literal","Call"].contains r.kind && !fs.any (·.span == r.span)

def arity (u : Frontend.Unit) (t : ThorFrontParse.Tree) : Preflight := Id.run do
  if (header t).kind != "Declaration" || !variableGroup t then return .ready
  let some names := group t "names" | return .incomplete
  let some vs := group t "values" | return .incomplete
  if vs.isEmpty || names.length == vs.length || !vs.all singleForm then return .ready
  let some first := vs.head? | return .incomplete
  let bad : Cause := ⟨"check","program-odin",site u first,[]⟩
  if names.length > vs.length then return .invalid bad []
  -- An extra expression is first reported at the terminator. Preserve
  -- the second diagnostic on the first expression, in that order.
  let some tk := u.pieces.find? (·.pos >= t.span.2) | return .incomplete
  return .invalid ⟨"check","program-odin",(path u,tk.pos,ThorFrontParse.finish tk),[]⟩ [bad]

def fileArity (s : Universe) :=
  Static.combine (fun (page : Page) =>
    match items page.1 [] page.2 [] with
    | none => .incomplete
    | some ds => Static.combine (fun d => arity page.1 d.item) ds) s.userFiles

def early (s : Universe) :=
  match Openings.fault s with
  | some p => Preflight.invalid ⟨"check","names-import",p,[]⟩ []
  | none => fileArity s

def beforeJobs (s : Universe) := match early s with
  | .invalid .. => true
  | _ => false

def assess (s : Universe) (i : Origins.Prepared) : Preflight :=
  match Question.solve s with
  | none => .incomplete
  | some answers =>
    let a := Question.answers answers
    if Body.ordered s.project a then
      Checks.requires (enabledFiles s a i.command) fun _ =>
      Container.diagnose s a i <|
      match entries s a (Requests.project i.command) with
      | none =>
        match explanation s a (Requests.project i.command) with
        | some cause => .invalid cause []
        | none => .incomplete
      | some ms =>
        inspectMembers a ms
    else .incomplete

def review (s : Universe) (i : Origins.Prepared) : Preflight :=
  Checks.requires (early s) fun _ => assess s i

theorem passed {s i} (ok : review s i = .ready) :
    early s = .ready ∧ assess s i = .ready := by
  unfold review at ok
  cases h : early s <;> simp [h,Checks.requires] at ok ⊢
  exact ok

theorem failedOpening {s p} (atSite : Openings.fault s = some p) (i) :
    review s i = .invalid ⟨"check","names-import",p,[]⟩ [] := by
  simp [review,early,atSite,Checks.requires]

theorem controlsChecked {s i ds} (ok : review s i = .ready) (solved : Question.solve s = some ds) :
    ∀ f ∈ s.files, controls (Question.answers ds) f = .ready := by
  have ok := (passed ok).2
  rw [assess,solved] at ok
  dsimp only at ok
  split at ok
  · cases gate : enabledFiles s (Question.answers ds) i.command <;>
      rw [gate,Checks.requires] at ok <;> try contradiction
    unfold enabledFiles at gate
    split at gate
    · contradiction
    · exact Static.all.mp gate
  · contradiction

theorem reviewed {s i} (ok : review s i = .ready) :
    ∃ ds ms, Question.solve s = some ds ∧
      entries s (Question.answers ds) (Requests.project i.command) = some ms ∧
      Static.files s (Question.answers ds) = .ready ∧ (∀ t ∈ tests ms, t.value = true) ∧
      Policy.mandatory (tags ms) (refs ms) = [] ∧ closed ms ∧ noAlloc (Question.answers ds) ms ∧
      Ownership.check (Question.answers ds) ms = .ready ∧
      ∀ m ∈ ms, lifecycle m = .ready := by
  have ok := (passed ok).2
  unfold assess at ok
  split at ok
  · contradiction
  · rename_i ds hit
    dsimp only at ok
    split at ok
    · cases allowed : enabledFiles s (Question.answers ds) i.command <;>
        rw [allowed,Checks.requires] at ok <;> try contradiction
      rw [Container.noAdmission] at ok
      split at ok
      · split at ok <;> contradiction
      · rename_i ms data
        unfold inspectMembers at ok
        obtain ⟨_,ok⟩ := Checks.clean.mp ok
        obtain ⟨roles,ok⟩ := Checks.clean.mp ok
        obtain ⟨staticOK,ok⟩ := Checks.clean.mp ok
        obtain ⟨globalOK,localOK⟩ := Checks.clean.mp staticOK
        have truths : ∀ t ∈ tests ms, t.value = true := by
          intro t mem
          simpa [Static.verdict] using Static.all.mp localOK t mem
        cases guardAt : Checks.declarations (tags ms) (refs ms) <;>
          rw [guardAt,Checks.requires] at ok <;> try contradiction
        split at ok
        · contradiction
        split at ok
        · have both : closed ms && noAlloc (Question.answers ds) ms := by assumption
          exact ⟨ds,ms,hit,data,globalOK,truths,Checks.checked.mp guardAt,
            (Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2,ok,Static.all.mp roles⟩
        · split at ok <;> contradiction
    · contradiction

private theorem selected {α : Type} {xs : List α} {p v}
    (h : Reference.Surface.Opened.unique xs p = some v) : v ∈ xs ∧ p v := by
  unfold Reference.Surface.Opened.unique at h
  split at h
  · rename_i eq
    cases h
    exact List.mem_filter.mp (eq.symm ▸ List.mem_cons_self)
  · contradiction

private theorem visited {α β : Type} {xs : List α} {f : α → Option β} {ys x}
    (h : xs.mapM f = some ys) (inside : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,first,bs,rest,rfl⟩ := h
    rcases List.mem_cons.mp inside with rfl|more
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨y,mem,ok⟩ := ih rest more
      exact ⟨_,List.mem_cons_of_mem _ mem,ok⟩

-- Follow any one exposed name across an arbitrary list of imports.
-- No second search by spelling can substitute a different declaration
-- (including an overload group or a mutable slot) from another file.
theorem openedAt {p a u f env i}
    (ok : Catalog.scope p a u f = some env) (used : i ∈ Catalog.present a f.imports) :
    ∃ pkg r frame,
      Catalog.imported (Catalog.modules p a) i = some (pkg,r) ∧
      Names.expose pkg r = some frame ∧
      ∀ n b, (n,b) ∈ frame → env.lookup n = some b := by
  obtain ⟨imports,here,all,assembled,lookup⟩ := Openings.fileFrame ok
  obtain ⟨⟨pkg,r⟩,mem,resolved⟩ := visited all used
  unfold Names.file at assembled
  obtain ⟨frames,exposed,assembled⟩ := Option.bind_eq_some_iff.mp assembled
  obtain ⟨_,_,assembled⟩ := Option.bind_eq_some_iff.mp assembled
  obtain ⟨frame,inside,definition⟩ := visited exposed mem
  cases assembled
  refine ⟨pkg,r,frame,resolved,definition,fun n b decl => lookup n b ?_⟩
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨frame,inside,decl⟩)

theorem accounted {s a k d ks} (found : declared s a k = some d)
    (checked : active s a = some ks) : k ∈ ks := by
  simp only [declared,Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨⟨u,t⟩,page,_,rows,_,names,b,choice,_,valid,_⟩ := found
  obtain ⟨here,site⟩ := selected choice
  have on : Catalog.active a b.path = some true := by simpa [guard] using valid
  simp only [active,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at checked
  obtain ⟨ys,files,rfl⟩ := checked
  obtain ⟨xs,list,atPage⟩ := visited files (selected page).1
  simp only [rows,names,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at atPage
  obtain ⟨_,_,rfl⟩ := atPage
  refine List.mem_flatten.mpr ⟨_,list,List.mem_map.mpr ⟨b.item,?_,beq_iff_eq.mp site⟩⟩
  exact List.mem_filterMap.mpr ⟨b,here,by simp [on]⟩

-- Ordinary literals have a checked body regardless of reachability.
-- Lifted defaults instead require that body at the requested bindings.
theorem literalReviewed {s a cmd ms key d} (found : entries s a cmd = some ms)
    (src : declared s a key = some d)
    (anon : (header d.binder.declaration).kind = "Procedure")
    (ordinary : (Types.inlineParent s a d).isNone) :
    ∃ r ∈ allRows ms, Body.routine s a cmd key = some r := by
  obtain ⟨m,inside,eq⟩ := List.mem_map.mp (accounted src (complete found).1)
  have hit := ((complete found).2.2 m inside).1
  rw [eq] at hit
  obtain ⟨_,_,_,_,_,_,matchRow⟩ := exactKey hit
  cases e : m.code with
  | some r =>
    exact ⟨r,List.mem_append_left _ (List.mem_filterMap.mpr ⟨m,inside,e⟩),matchRow r e⟩
  | none =>
    have same := ((ownSlot src).2.resolve_right (fun h => h.1 anon)).2
    have kind : (header d.value).kind = "Procedure" := by rw [same,anon]
    have missing : Body.routine s a cmd key = none := by
      obtain ⟨_,_,x,decl,_,back,_⟩ := exactKey hit
      have agree := Option.some.inj (src.symm.trans decl)
      subst x
      exact (back kind).symm.trans e
    have absent := Option.isNone_iff_eq_none.mp ordinary
    simp [member,src,kind,missing,anon,absent,guard,Option.bind_eq_some_iff] at hit

-- Recover a row directly from the original body equation. In particular
-- a statement checked for a declaration policy cannot name a different
-- variant than the one linked at the entry.
theorem included {s a cmd ms k rs} (found : entries s a cmd = some ms)
    (linked : Body.assembleAt s a cmd k = some rs) (r : Body.Routine s cmd)
    (inGraph : r ∈ rs) :
    r ∈ allRows ms := by
  have hit := (Body.constructed linked).2 r inGraph
  obtain ⟨e,sig,b,src,lit,_⟩ := (Types.sourceHead (Body.origin hit).1).2
  have atKey := accounted src (complete found).1
  obtain ⟨m,inside,eq⟩ := List.mem_map.mp atKey
  have h := ((complete found).2.2 m inside).1
  rw [eq] at h
  obtain ⟨_,_,d,decl,_,matchRow,_⟩ := exactKey h
  have same := Option.some.inj (src.symm.trans decl)
  subst e
  have name : (header d.value).kind = "Procedure" := by
    simp [Decl.routine,guard,Option.bind_eq_some_iff] at lit
    exact lit.1.2
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨m,inside,(matchRow name).trans hit⟩)

theorem sameBodies {s i k rs} (passed : review s i = .ready)
    (graph : Body.selectedGraph s i = some (k,rs)) :
    ∃ ds ms, Question.solve s = some ds ∧
      entries s (Question.answers ds) (Requests.project i.command) = some ms ∧
      Policy.mandatory (tags ms) (refs ms) = [] ∧
      ∀ r ∈ rs, r ∈ allRows ms := by
  obtain ⟨ds,ms,solved,checked,_,_,clean,_⟩ := reviewed passed
  simp only [Body.selectedGraph,solved,Bind.bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at graph
  obtain ⟨_,_,_,_,_,assembled,rfl,rfl⟩ := graph
  exact ⟨_,_,solved,checked,clean,included checked assembled⟩

theorem checkedTest {s i k rs} (passed : review s i = .ready)
    (graph : Body.selectedGraph s i = some (k,rs)) {r} (linked : r ∈ rs)
    {t} (present : t ∈ r.tests) : t.value = true := by
  obtain ⟨ds,ms,solved,derived,_,truths,_⟩ := reviewed passed
  obtain ⟨ds',ms',again,entries',_,covers⟩ := sameBodies passed graph
  rw [solved] at again
  cases again
  rw [derived] at entries'
  cases entries'
  exact truths t (List.mem_flatMap.mpr ⟨r,covers r linked,present⟩)

-- Only an identified mandatory error yields rejection. The next pass
-- receives absence for an unsettled prerequisite, never a default body.
abbrev Continue := Option (Universe × Control.Project Resolved.Core.Item) → Flow.Plan

def proceed (i : Origins.Prepared) (s : Option Universe)
    (later : Continue) : Flow.Plan :=
  match s with
  | none => later none
  | some src =>
    match review src i with
    | .incomplete => later none
    | .invalid c cs => .reject c cs
    | .ready => later ((Replies.program i src).map (src,·))

def requests (p : Platform) (i : Origins.Prepared)
    (later : Continue) :=
  let key := Requests.key i
  if Requests.executable i.command &&
      (config p key).any (fun img => ["amd64","arm64","aarch64"].contains img.arch) then
    Replies.fetch p key fun s => proceed key s later
  else later none

theorem same {i j} (h : Requests.Same i j) (p later) :
    requests p i later = requests p j later := by
  simp only [requests,Requests.key,h.1,h.2.1,ite_true,h.2.2]

theorem source {p : Platform} {i : Origins.Prepared} {w : World} {img s}
    (exec : Requests.executable i.command)
    (cfg : config p (Requests.key i) = some img)
    (arch : ["amd64","arm64","aarch64"].contains img.arch)
    (input : collect w p (Requests.key i) = some s)
    (es : List Effect) later :
    Flow.resolve w es (requests p i later) =
      match review s (Requests.key i) with
      | .incomplete => Flow.resolve w es (later none)
      | .invalid c cs => some (.invalid c cs)
      | .ready => Flow.resolve w es (later ((Body.fromSource w p i).map (s,·))) := by
  simp only [requests,exec,cfg,Option.any_some,arch,Bool.and_self,ite_true,Replies.collected,
    input,proceed]
  cases review s (Requests.key i) with
  | incomplete | invalid => rfl
  | ready =>
    simp only [Body.fromSource,exec,ite_true,Body.prepared,cfg,Bind.bind,Option.bind_some,
      arch,guard,input]
    rfl

end Production.Standard.General.Source.Raw.Check
