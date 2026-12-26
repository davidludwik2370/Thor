import P3GeneralSourceChecks

namespace Production.Standard.General.Source.Raw.Check
open PartC (Callee Site)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

variable {s : Universe} {cmd : Argv.Command} {a : Catalog.Answers}

def tags (ms : Members s cmd) : Attributes.Policies := ms.map (fun m => (m.key,m.tags.policy))

-- Passing a known procedure is a use, even when the selected body
-- ignores that parameter. Follow the argument routing, including
-- reordered names and erased type arguments, to the written operand.
def references (x : Direct) : List Policy.Reference :=
  -- A possible target in the call graph is not a written reference.
  if x.indirect then [] else
  ⟨x.head.key.1,x.atName,.read⟩ :: (x.constantReads.map fun (pos,k) => ⟨k,pos,.read⟩) ++
    x.written.filterMap fun (pos,slots) => do
    let [i] := slots | none
    let param ← x.head.inputs[i]?
    let cb ← (← x.selection).fixed.lookup param.binder
    return ⟨← cb.target,pos,.read⟩

-- A value can name a provider even when the program never invokes
-- it. Retain the source site in a comparison, choice or argument.
-- Fixed ports already have a routed read in references above.
def providerReads : Operand → Site → List Policy.Reference
  | .exact (.typed _ (.callback (some k))),p => [⟨k.1,p,.read⟩]
  | .directive _ _ x,p => providerReads x p
  | .compute _ sites xs,_ | .series _ sites xs,_ =>
    (sites.zip (xs.map providerReads)).flatMap fun (p,f) => f p
  | .call c xs,_ =>
    (c.written.zip (xs.map providerReads)).flatMap fun ((p,slots),f) =>
      if slots.any (fun i => ((c.head.inputs[i]?).bind fun v =>
        c.selection.bind fun s => (s.fixed.lookup v.binder).bind (·.target)).isSome) then [] else f p
  | .dispatch _ c _ x xs,_ =>
    providerReads x c.atName ++ (c.written.zip (xs.map providerReads)).flatMap fun ((p,_),f) => f p
  | .choice _ xs _,p => xs.flatMap fun x => providerReads x p
  | .unwrap s x xs,p => providerReads x s.origin ++ xs.flatMap fun v => providerReads v p
  | _,_ => []

def refs (ms : Members s cmd) : List Policy.Reference :=
  (allRows ms).flatMap fun r =>
    r.targets.flatMap references ++ r.occurrences.flatMap fun u =>
      (if u.typeOnly then (u.operand.targets ++ u.request.toList).flatMap references else []) ++
      providerReads u.operand u.atUse

-- Only the mandatory declaration and direct-call use pass. Local uses,
-- ownership promises and the other checks remain separate obligations.
def callPolicy (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) : Preflight :=
  match entries s a cmd with
  | none => .incomplete
  | some ms => Checks.declarations (tags ms) (refs ms)

theorem forbidden {ms : Members s cmd} {r : Body.Routine s cmd} {x : Direct} {t}
    (found : entries s a cmd = some ms) (caller : r ∈ allRows ms)
    (used : x ∈ r.targets) (direct : x.indirect = false) (policy : (tags ms).lookup x.head.key.1 = some t)
    (unused : t.unused.isSome) :
    ∃ c, callPolicy s a cmd = .invalid c [] ∧
      (⟨"check","attr-unused",x.atName,[x.head.key.1]⟩ : Cause) ∈
        Policy.mandatory (tags ms) (refs ms) ∧
      Attributes.quiet (tags ms) (.mandatory c) = false := by
  let ref : Policy.Reference := ⟨x.head.key.1,x.atName,.read⟩
  have see : ref ∈ refs ms :=
    List.mem_flatMap.mpr ⟨r,caller,List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨x,used,by simp [references,direct,ref]⟩)⟩
  have fail : Policy.forbidden (tags ms) ref =
      some ⟨"check","attr-unused",x.atName,[x.head.key.1]⟩ := by
    simp [Policy.forbidden,ref,policy,unused,Policy.qualifying,guard]
  obtain ⟨c,h,_,quiet⟩ := Checks.firstUse see fail
  exact ⟨c,by rw [callPolicy,found]; exact h,(Policy.enforced see fail).1,quiet⟩

-- Value copies can allocate for logical numbers. Promotion across a
-- pure return or a host boundary also owns the storage reached through
-- a header. Indexing such a header is a separate value operation.
abbrev LayoutRisk := Bool → Ground → Option Bool

def storageAt (named : Site → Option Bool) (promote : Bool) : Ground → Option Bool
  | .native name => some ((Numbers.Kind.read name).isSome || (promote && name == "string"))
  | .pointer .. | .callable .. => some false
  | .slice .. | .dynamic .. | .set .. | .map .. | .aggregate "soa[]" _ => some promote
  | .fixed _ ty => storageAt named promote ty
  | .aggregate tag fields => do
    guard (["struct","pair","union","fixed-capacity","soa.row"].contains tag)
    let risks ← fields.mapM fun f => storageAt named promote f.2
    return risks.any id
  | .declared (p,[]) => named p
  | .declared _ => none
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i mem
    have h := List.sizeOf_lt_of_mem mem
    have : sizeOf f.2 < sizeOf f := by cases f; simp; omega
    omega

-- Use the same selected, acyclic by-value declaration paths as type
-- resolution. A pointer to the enclosing row never expands the row.
def layoutRisk (s : Universe) (a : Catalog.Answers) : LayoutRisk := fun promote =>
  let lookup := Types.definitions s a
  let named := expand s a (fun inner d => do
    let (_,row) ← Types.rowOf lookup (.declared (d.binder.entry.site,[]))
    let risks ← row.columns.mapM fun c => storageAt inner promote c.type
    return risks.any id) (declarations s)
  storageAt named promote

def storageUse (p : Site) : Option Bool → List Policy.Operation
  | some true => [⟨p,.mayAllocate⟩]
  | some false => []
  | none => [⟨p,.unresolved⟩]

-- Capture the effect of implicit values, including uninitialized
-- numeric storage. Skip host operands after charging the actual
-- destination of every result, even if a result is discarded.
def storageEffects (risk : LayoutRisk) : Wiring.Form → List Policy.Operation
  | .atUse o _ out xs =>
    let host := o.rule == .extension "phase-run"
    let localUse := if o.rule == .extension "number-big" then [⟨o.atSource,.mayAllocate⟩]
      else out.flatMap fun x => storageUse o.atSource (risk host x.1)
    (if host then [] else xs.flatMap (storageEffects risk)) ++ localUse

def interfaceEffects (risk : LayoutRisk) (h : Linking.Head Ground) :=
  let inputs := h.inputs.flatMap fun x => storageUse x.binder (risk false x.param.type)
  let outputs := h.outputs.flatMap fun y =>
    storageUse ((y.binder.map Prod.snd).getD h.key.1) (risk h.pureFn y.type)
  inputs ++ outputs

-- Only scopes retained by ordinary elaboration participate. Static
-- alternatives removed by when do not contribute runtime storage.
def ascriptions : Body.Actions → List (Site × Option Ground)
  | .scope p _ _ _ _ ann xs rest =>
    ann.toList.map (p,·) ++ xs.flatMap ascriptions ++ ascriptions rest
  | .block _ xs | .exit _ xs => xs.flatMap ascriptions
  | .store _ dst xs => dst.flatMap ascriptions ++ xs.flatMap ascriptions
  | .branch _ x y z | .loop _ x y z => ascriptions x ++ ascriptions y ++ ascriptions z
  | .delay x | .discard x => ascriptions x
  | _ => []

-- Bind one abstract type per source binder. This checks the signature
-- independently of a representative call, without making the unknown
-- types interchangeable or manufacturing an executable instance.
def abstractFields (s : Universe) (a : Catalog.Answers) (d : Decl) (sig : ThorFrontParse.Tree) :
    Option (Types.Prefix × List Types.Field × List Types.Field) := do
  let fs ← Types.formals sig
  let read := Types.signatureReader s a d.unit (Types.definitions s a) (constants s a a)
  let mut bs : Types.Prefix := []
  let mut args := []
  for f in fs do
    let ns ← group f "names"
    let binds := if typeParameter f then ns else (child f "type").toList.flatMap polymorphic
    for t in binds do
      if (bs.findName (header t).name).isNone then
        bs ← bs.add d.unit t (.type (.declared (site d.unit t,[])))
    if ns.any (fun n => (header n).kind == "PolyType") then
      -- A constant has no runtime slot. An abstract scalar carries
      -- only its type. Never choose a sample value for a dependent size.
      if !typeParameter f then
        let [n] := ns | none
        let form ← read.atPrefix bs (← child f "type")
        if let .procedure h := form then
          guard h.head.pureFn
          bs ← bs.add d.unit n (.target h)
        else
          let ty ← form.ground
          guard (ty == .native "string" || (Body.scalarAbi ty).isSome ||
            bs.any (fun b => b.meaning.ground == some ty))
          bs ← bs.add d.unit n (.value ty)
    else
      -- A dormant header needs the callback interface, never the body
      -- of a helper that would be chosen only by a particular call.
      let ports ← if let some lit := Types.inlineLiteral f then do
          let (v,notes) ← Types.inlineField read d.unit { bindings := bs } bs f lit false
          guard (notes.all fun m => m.transfers.isEmpty && m.request.isNone)
          v.ports
        else (← read.atPrefix bs f).ports
      bs ← Types.addGroup d.unit bs f ports
      args := args ++ ports
  let outputs ← Types.outputs read bs sig
  return (bs,args,outputs)

-- An annotated template promises more than its current specializations.
-- Reuse the signature reader with one abstract type per binder. An
-- unconstrained type, when stored inline, could itself be an Integer.
-- Headers and callbacks stop the same layout walk as concrete types.
def templateEffects (s : Universe) (a : Catalog.Answers) (risk : LayoutRisk) (k : Site)
    (facts : Unit → Option Views.Facts) : Option ((Body.Actions → List Policy.Operation) × Views.ReadCharge) := do
  let d ← declared s a k
  let (sig,_) ← d.routine
  let (bs,args,outputs) ← abstractFields s a d sig
  let pureFn ← pureKind d.unit sig
  let atType := fun (promote : Bool) =>
    storageAt (fun p => if bs.any (·.entry.site == p) then some true
      else risk promote (.declared (p,[]))) promote
  let fields := fun (promote : Bool) (xs : List Types.Field) =>
    xs.flatMap fun x => storageUse x.pos (atType promote x.type)
  let ports := fields false args ++ fields pureFn outputs
  let locals := fun body => ports ++ (ascriptions body).flatMap fun (p,ty) =>
    storageUse p (ty.bind (atType false))
  -- Header copies are cheap, extracting an element can be expensive.
  -- Follow permissions to the same formal through aliases and views.
  let reads := args.filterMap fun x => match x.type with
    | .slice elem | .dynamic elem | .pointer _ elem => some (x.pos,atType false elem)
    | _ => none
  if reads.all (·.2 == some false) then return (locals,fun _ _ => [])
  let fs ← facts ()
  return (locals,fun p base =>
    (Views.analyze fs base).slots.flatten.flatMap fun
      | .arg key => (reads.lookup key.1).toList.flatMap (storageUse p)
      | _ => [])

-- Order each procedure's checks before any outgoing call. An absent
-- body or an unsupported layout cannot establish a positive diagnosis.
def effects (a : Catalog.Answers) (ms : Members s cmd) : Allocation.Graph :=
  let risk := layoutRisk s a
  let facts := fun (_ : Unit) =>
    let rs := allRows ms
    Views.close (Views.propagate rs) (rs.flatMap Views.initial) (Views.capacity rs)
  ms.flatMap fun m =>
    let rows := m.code.toList ++ m.more.map Prod.snd
    let (shared,readAt) := if m.code.isNone && m.tags.policy.free.isSome then
        (templateEffects s a risk m.key facts).getD (fun _ => [⟨m.key,.unresolved⟩],fun _ _ => [])
      else (fun _ => [],fun _ _ => [])
    -- A header alone cannot discharge any unseen body.
    if rows.isEmpty && m.tags.policy.free.isSome then
      [((m.key,[]),shared .unknown ++ [⟨m.key,.unresolved⟩])]
    else rows.map fun r =>
      let picks := Body.Providers.summary r
      let own := r.uses.flatMap fun u => Views.collectFrom (some picks) readAt true u.operand
      (r.key,shared r.actions ++ interfaceEffects risk r.proc.head ++ own ++ storageEffects risk r.proc.form)

def Member.keys (m : Member s cmd) :=
  if m.code.isNone && m.more.isEmpty && m.tags.policy.free.isSome then [(m.key,[])]
  else m.code.toList.map Body.Routine.key ++ m.more.map fun x => x.2.key

def promises (ms : Members s cmd) : List Callee :=
  ms.flatMap fun m => if m.tags.policy.free.isSome then m.keys else []

def noAlloc (a : Catalog.Answers) (ms : Members s cmd) :=
  (promises ms).isEmpty || Allocation.check (effects a ms) (promises ms)

-- Direct allocation and specified conservative refusals are both
-- forbidden. An opaque operation alone supplies no location. Every edge
-- in a reported path belongs to the existing policy graph.
structure ChargePath (e : Policy.Effects) where
  key : Callee
  origin : Site
  calls : List Site
  evidence : Policy.Charge e key (calls ++ [origin])

def linkCharge {e : Policy.Effects} (known : List (ChargePath e))
    (k : Callee) : Option (ChargePath e) :=
  (e k).attach.findSome? fun ⟨op,atKey⟩ =>
    match h : op.action with
    | .allocate => some ⟨k,op.location,[],.direct atKey (.inl h)⟩
    | .mayAllocate => some ⟨k,op.location,[],.direct atKey (.inr (.inl h))⟩
    | .target j => known.findSome? fun next =>
      if same : next.key = j then
        some ⟨k,next.origin,op.location :: next.calls,.call atKey h (same ▸ next.evidence)⟩
      else none
    | _ => none

-- One shared table per round. A shortest path need not visit any
-- node twice. A cycle without an allocation never seeds the table.
def chargePaths (g : Allocation.Graph) : List (ChargePath (Allocation.effects g)) :=
  let keys := g.map Prod.fst
  keys.foldl (fun known _ => keys.filterMap fun k =>
    (known.find? (·.key == k)) <|> linkCharge known k) []

-- Dynamic calls can contribute an allocation witness only when
-- the same call is resolved in every row that shares its source site.
-- A matching signature by itself says nothing about the runtime value.
def directPath (ms : Members s cmd) (calls : List Site) :=
  !calls.any fun p => (allRows ms).any fun row =>
    row.targets.any (fun d => d.atCall == p && d.indirect) &&
      (Body.Providers.atSite (Body.Providers.summary row) p).isNone

def allocationFault (a : Catalog.Answers) (ms : Members s cmd) : Option Cause :=
  let paths := chargePaths (effects a ms)
  ms.findSome? fun m => do
    let tag ← m.tags.policy.free
    let hit ← paths.find? (fun p => m.keys.contains p.key && directPath ms p.calls)
    return ⟨"check","attr-no-alloc",hit.origin,tag :: hit.calls⟩

theorem atAllocation {ms : Members s cmd} {c} (bad : allocationFault a ms = some c) :
    ∃ m ∈ ms, ∃ tag k rest, m.tags.policy.free = some tag ∧ k ∈ m.keys ∧
      directPath ms rest ∧ Policy.Charge (Allocation.effects (effects a ms)) k (rest ++ [c.location]) ∧
      c = ⟨"check","attr-no-alloc",c.location,tag :: rest⟩ := by
  obtain ⟨left,m,right,order,hit,_⟩ := List.findSome?_eq_some_iff.mp bad
  obtain ⟨tag,src,lookup⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,found,eq⟩ := Option.bind_eq_some_iff.mp lookup
  have member := List.find?_some found
  cases eq
  exact ⟨m,by rw [order]; simp,tag,p.key,p.calls,src,
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp member).1,(Bool.and_eq_true_iff.mp member).2,p.evidence,rfl⟩

theorem uncharged {ms : Members s cmd} {m : Member s cmd} {k}
    (checked : noAlloc a ms) (mem : m ∈ ms) (tag : m.tags.policy.free.isSome) (instanceAt : k ∈ m.keys) :
    Policy.noAllocation (Allocation.effects (effects a ms)) k :=
  by
    have member : k ∈ promises ms :=
      List.mem_flatMap.mpr ⟨m,mem,by simpa [tag] using instanceAt⟩
    have nonempty : (promises ms).isEmpty = false := by
      cases h : promises ms <;> simp_all
    exact Allocation.sound (by simpa [noAlloc,nonempty] using checked) member

-- A function and every helper it reaches require their own body.
-- Retain the call itself for checking the actual caller at that use.
inductive Reached (ms : Members s cmd) : Callee → Prop where
  | start {r : Body.Routine s cmd} :
    r ∈ allRows ms → r.proc.head.pureFn → Reached ms r.key
  | step {r : Body.Routine s cmd} {x : Direct} :
    Reached ms r.key → r ∈ allRows ms → x ∈ r.targets → Reached ms x.head.key

def closed (ms : Members s cmd) :=
  let rs := allRows ms
  Views.valid rs && (rs.map Body.Routine.key ++ rs.flatMap Body.Routine.calls).all fun k =>
    (Body.choices rs k).length == 1

theorem available {ms : Members s cmd} {k} (all : closed ms) (needed : Reached ms k) :
    ∃ r, Body.choices (allRows ms) k = [r] := by
  have use : k ∈ (allRows ms).map Body.Routine.key ++
      (allRows ms).flatMap Body.Routine.calls := by
    cases needed with
    | start mem _ => exact List.mem_append_left _ (List.mem_map_of_mem mem)
    | step _ mem target =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,List.mem_map_of_mem target⟩)
  exact List.length_eq_one_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 k use))

theorem defined {ms : Members s cmd} {k}
    (derived : entries s a cmd = some ms) (all : closed ms) (needed : Reached ms k) :
    ∃ r, Body.choices (allRows ms) k = [r] ∧
      (Body.routine s a cmd k.1 = some r ∨
        ∃ e, Body.specialized s a cmd e = some r ∧ e.head.key = k) := by
  obtain ⟨r,eq⟩ := available all needed
  have chosen : r ∈ Body.choices (allRows ms) k := by rw [eq]; simp
  obtain ⟨hit,key⟩ := List.mem_filter.mp chosen
  have same : r.key = k := of_decide_eq_true key
  refine ⟨r,eq,?_⟩
  rcases List.mem_append.mp hit with plain|poly
  · obtain ⟨m,mem,present⟩ := List.mem_filterMap.mp plain
    rw [← same]
    exact .inl (regular derived mem present)
  · obtain ⟨⟨e,r'⟩,inside,eq⟩ := List.mem_map.mp poly
    cases eq
    obtain ⟨m,mem,here⟩ := List.mem_flatMap.mp inside
    have made : Body.specialized s a cmd e = some r' :=
      ((complete derived).2.2 m mem).2 _ here
    exact .inr ⟨e,made,by rw [← (Body.specializedOrigin made).1]; exact same⟩

end Production.Standard.General.Source.Raw.Check
