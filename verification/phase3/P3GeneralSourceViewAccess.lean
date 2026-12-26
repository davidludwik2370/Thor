import P3GeneralSourceProviders

/- Derive permissions from the same selected operands as evaluation.
   A procedure exports a requirement per formal and an origin set per
   output. Substitute actual origins at the call, never at the callee.
   This keeps calls with different permissions independent. -/
namespace Production.Standard.General.Source.Raw.Views
open PartC (Callee Site)
open Sequence.Fold
set_option autoImplicit false

inductive Origin where
  | arg (k : Callee)
  | storage (k : Callee)
  | fresh
  | held
  | temporary
  | column (index : Nat) (origin : Origin)
  | locked (origin : Site)
  | unknown
  deriving DecidableEq

inductive Fact where
  | bind (k : Callee) (o : Origin)
  | out (k : Callee) (i : Nat) (o : Origin)
  | write (k : Callee)
  | free (k : Callee)
  | scopedSlot (k : Callee)
  | replacement (k : Callee)
  | ref (k : Callee)
  | openDebt (k : Callee)
  | inlineLock (k : Callee)
  | denied (atUse origin : Site)
  | conflict
  deriving DecidableEq

abbrev Facts := List Fact
abbrev Sources := List Origin

def bound (fs : Facts) (k : Callee) : Sources := fs.filterMap fun
  | .bind l o => if l == k then some o else none
  | _ => none

def requireAccess (p : Site) (os : Sources) : Facts := os.filterMap fun
  | .arg k => some (.write k)
  | .locked origin => some (.denied p origin)
  | .unknown | .column .. => some .conflict
  | .storage _ | .fresh | .held | .temporary => none

-- A local alias, reslice or argument returned by a helper is no
-- longer an independent constructor at a scoped declaration.
def captured : Origin → Origin
  | .fresh => .held
  | o => o

def requireRelease (os : Sources) : Facts := os.filterMap fun
  | .arg k => some (.free k)
  | .storage _ | .column .. | .temporary => some .conflict
  | _ => none

structure Info where
  slots : List Sources
  needs : Facts

def substitute (actual : List (Callee × Sources)) : Origin → Sources
  | .arg k => ((actual.lookup k).getD [.unknown]).map captured
  | o => [o]

-- The caller must meet an explicit or inferred requirement. Only
-- an actual demand in the body is evidence of a write through the
-- formal. In particular #mut does not relax a pure body's borrow.
def needsWrite (fs : Facts) (k : Callee) (mode : Calls.Permission) : Bool :=
  mode == .writable || fs.contains (.write k)

def applyHead (fs : Facts) (c : Direct) (args : List Info)
    (body : Option (Linking.Head Ground) := none) (possibleOnly := false) : Info :=
  let h := body.getD c.head
  -- A pack of inline values has its own backing. Its elements were
  -- copied, so no actual lends write or release rights to this slot.
  -- Spread and named slices keep their incoming origin sets.
  let ports := c.written.flatMap fun (pos,is) => is.map fun i => (pos,i)
  let routed := (ports.zip (args.flatMap Info.slots)).filterMap fun ((pos,i),os) =>
    h.inputs[i]?.map fun x =>
      let sources := if c.bundle.any (·.slot == i) then [Origin.temporary] else os
      -- A view returned through a #ro port remains read-only when
      -- the underlying procedure inferred its own parameter mode.
      let borrowed := body.isSome && (c.head.inputs[i]?.any (·.param.permission == .readOnly))
      let actual := if borrowed then Origin.locked c.atCall :: sources else sources
      ((pos,x.param.permission,possibleOnly && borrowed),(x.binder,h.key.2),actual)
  let actual := routed.map Prod.snd
  -- Shape candidates include unrelated writers. An abstract #ro
  -- input has already imposed its obligation at every conversion.
  -- Retain possible result aliases, but only charge a concrete target
  -- with a conflicting access through that input.
  let needs := routed.flatMap fun ((pos,mode,promised),k,os) =>
    if promised then [] else
    (if needsWrite fs k mode then requireAccess pos os else []) ++
      (if fs.contains (.free k) then requireRelease os else [])
  let result := h.outputs.mapIdx fun i r => match r.type with
    | .native "string" | .slice _ | .dynamic _ | .declared _ | .pointer .. => fs.flatMap fun
      | .out key j o => if key == h.key && i == j then substitute actual o else []
      | _ => []
    | _ => []
  -- An alias of the private backing cannot survive the activation.
  -- Leave such a call open, including escapes through other helpers.
  let escape := if result.flatten.contains .temporary then [Fact.conflict] else []
  ⟨result,args.flatMap Info.needs ++ needs ++ escape⟩

-- Keep places distinct from values. Taking a field address borrows
-- the containing slot. Reading a plain scalar copies no such borrow.
def capturesStorage : Ground → Bool
  | .pointer .. | .declared _ => true
  | _ => false

def traceFrom (picks : Body.Providers.Table) (possibleEdges : Bool) (fs : Facts) : Operand → Bool → Info
  | .exact _,_ => ⟨[[]],[]⟩
  | .input k ty,place =>
    let os := bound fs k
    if place then
      let inline := if fs.contains (.inlineLock k) then Origin.locked k.1 :: os else os
      ⟨[if fs.contains (.ref k) then inline else .storage k :: inline],[]⟩
    else
    match ty with
    | .fixed .. => ⟨[if fs.contains (.ref k) then os else .storage k :: os],[]⟩
    | .native "string" | .slice _ | .dynamic _ | .pointer .. | .declared _ | .aggregate "soa[]" _ => ⟨[os],[]⟩
    | _ => ⟨[[]],[]⟩
  | .compute _ _ args,_ => ⟨[[]],(args.map (fun x => traceFrom picks possibleEdges fs x false)).flatMap Info.needs⟩
  | .series op sites args,place =>
    let selectPlace := match op.form with
      | .address .. | .view (.range (some _) ..) => true
      | .project .. | .element .. => place
      | _ => false
    let xs := args.map fun x => traceFrom picks possibleEdges fs x selectPlace
    let first := ((xs.head?.map Info.slots).getD []).headD []
    let needs := xs.flatMap Info.needs
    match op.form with
    | .columns _ =>
      let columns := xs.zipIdx.flatMap fun (info,i) =>
        info.slots.flatten.map fun o => Origin.column i (captured o)
      ⟨[columns],needs⟩
    | .column _ i =>
      let picked := first.filterMap fun
        | .column j o => if i == j then some o else none
        | .locked p => some (.locked p)
        | .unknown => some .unknown
        | _ => none
      ⟨[picked],needs⟩
    | .address .. => ⟨[first],needs ++ requireAccess op.pos first⟩
    | .deref elem _ | .project _ elem _ =>
      ⟨[if place || capturesStorage elem then first else []],needs⟩
    | .construct _ _ fields =>
      -- Inline array fields copy their elements. A view of such a
      -- field borrows the record at the selection site instead.
      let retained := (fields.zip xs).flatMap fun ((ty,_),x) =>
        if capturesStorage ty then x.slots.flatten else []
      ⟨[retained],needs⟩
    | .service (.helper ..) => ⟨[[.fresh]],needs⟩
    | .format _ | .buffer (.make ..) | .buffer (.grow .make) => ⟨[[.fresh]],needs⟩
    | .buffer (.destroyNumber _) => ⟨[],needs⟩
    | .buffer (.copy _) => ⟨[[]],needs ++ requireAccess (sites.headD op.pos) first⟩
    | .buffer .freeText | .buffer (.release _) | .buffer .freeDynamic => ⟨[],needs ++ requireRelease first⟩
    | .buffer (.grow (.view _)) => ⟨[first.map captured],needs⟩
    | .buffer (.grow action) => ⟨List.replicate (Slot.Buffer.grow action).output.toList.length [],needs⟩
    | .view (.range ..) | .view (.item ..) | .element .. => ⟨[first.map captured],needs⟩
    | _ => ⟨[[]],needs⟩
  | .directive _ _ x,place => traceFrom picks possibleEdges fs x place
  | .dispatch _ c possible target args,_ =>
    let ac := args.map (fun x => traceFrom picks possibleEdges fs x false)
    -- A mutable callback never inherits a slice permission from its
    -- initializer. A frozen alias may use the actual provider's body.
    let pick := Body.Providers.atSite picks c.atCall
    let frozen := pick.any (·.fixed)
    let candidates : List (Linking.Head Ground) := match pick with
      | some h => possible.filter fun (g : Linking.Head Ground) => g.key == h.provider
      | none => if possibleEdges then possible else []
    let ports := c.written.flatMap fun (pos,is) => is.map fun i => (pos,i)
    let interfaceNeeds : Facts :=
      (ports.zip (ac.flatMap Info.slots)).flatMap fun ((pos,i),os) =>
        match c.head.inputs[i]? with
        | some f => match f.param.type with
          | .slice _ => match f.param.permission with
            | .readOnly => []
            | .writable => requireAccess pos os
            | .inferred => if frozen || c.head.pureFn then [] else requireAccess pos os
          | _ => []
        | none => [.conflict]
    let all := candidates.map (fun h => applyHead fs c ac (some h) pick.isNone)
    let slots := c.head.outputs.mapIdx fun i _ => all.flatMap fun r => r.slots[i]?.getD []
    let needs := if all.isEmpty then ac.flatMap Info.needs else all.flatMap Info.needs
    ⟨slots,(traceFrom picks possibleEdges fs target false).needs ++ interfaceNeeds ++ needs⟩
  | .call c args,_ => applyHead fs c (args.map (fun x => traceFrom picks possibleEdges fs x false))
  | .unwrap sh x args,_ =>
    let first := traceFrom picks possibleEdges fs x false
    let more := args.map (fun x => traceFrom picks possibleEdges fs x false)
    let extra := more.flatMap Info.slots
    let slots := sh.payload.mapIdx fun i _ =>
      let defaulted := match sh.failure with
        | .slots ps => if ps[i]?.join.isSome then extra[(ps.take i).filterMap id |>.length]?.getD [] else []
        | .fallback .. => extra[i]?.getD []
        | _ => []
      first.slots[i]?.getD [] ++ defaulted
    ⟨slots,first.needs ++ more.flatMap Info.needs⟩
  | .choice layout args _,_ =>
    let xs := args.map (fun x => traceFrom picks possibleEdges fs x false)
    let data := (xs.drop (layout.selector.toList.length + layout.tests.length)).flatMap Info.slots
    let slots := layout.preferred.mapIdx fun i _ =>
      data.zipIdx.flatMap fun (os,j) => if j % layout.preferred.length == i then os else []
    ⟨slots,xs.flatMap Info.needs⟩

def trace := traceFrom [] true

def analyze (fs : Facts) (x : Operand) := trace fs x false

def route (key : Callee) (p : Site) (os : Sources) : Sink → Facts
  | .ignore => []
  | .write => requireAccess p os
  | .reference k => requireAccess p os ++ k.toList.flatMap fun x => os.map (Fact.bind x)
  | .result i => os.map (Fact.out key i)
  | .auto k writable =>
    [.scopedSlot k,.bind k (.storage k)] ++
      (if writable then [] else [.bind k (.locked k.1)]) ++
      (if os.all (· == .fresh) then [] else [.conflict])
  | .bind k (.native "string") _ | .bind k (.dynamic _) false => (os.map captured).map (Fact.bind k)
  | .bind k (.aggregate "soa[]" _) mutable =>
    ((if mutable then [] else [Origin.locked k.1]) ++ os).map (Fact.bind k)
  | .bind k (.slice _) false => (Origin.locked k.1 :: os.map captured).map (Fact.bind k)
  | .bind k (.slice _) true | .bind k (.dynamic _) true => (os.map captured).map (Fact.bind k) ++ requireAccess p os
  | .bind k (.declared _) false => .inlineLock k :: (os.map captured).map (Fact.bind k)
  | .bind k (.pointer ..) _ | .bind k (.declared _) true => (os.map captured).map (Fact.bind k)
  | .replace k => .replacement k :: (os.map captured).map (Fact.bind k) ++ requireAccess p os
  | .bind k (.fixed ..) false => [.bind k (.locked k.1)]
  | .bind .. => []

variable {s : Universe} {cmd : Argv.Command}
abbrev Rows (s : Universe) (cmd : Argv.Command) := List (Body.Routine s cmd)

-- Check a fixed provider at conversion, even if the callback is never
-- called. A compatible interface alone cannot vouch for an inferred
-- reader. Resolve the body, then consult its transitive obligations.
def portDuty (fs : Facts) (pos : Site) (key : Callee)
    (p : Parameter Ground) (f : Linking.Formal Ground) : Facts :=
  if p.permission != .readOnly then [] else
  let k := (f.binder,key.2)
  if needsWrite fs k f.param.permission || fs.contains (.free k)
  then [.denied pos f.binder] else []

theorem readerOnly {fs pos key} {p : Parameter Ground} {f : Linking.Formal Ground} (ro : p.permission = Calls.Permission.readOnly)
    (no : Fact.denied pos f.binder ∉ portDuty fs pos key p f) :
    f.param.permission ≠ .writable ∧
    Fact.write (f.binder,key.2) ∉ fs ∧ Fact.free (f.binder,key.2) ∉ fs := by
  simpa [portDuty,ro,needsWrite,List.contains_iff_mem,and_assoc] using no

def portNeeds (rs : Rows s cmd) (fs : Facts) (pos : Site) (key : Callee)
    (ps : List (Parameter Ground)) : Facts :=
  if !ps.any (·.permission == .readOnly) then [] else
  match rs.find? (fun r => r.proc.head.key == key) with
  | none => [.conflict]
  | some row =>
    let hs := row.proc.head.inputs
    if ps.length != hs.length then [.conflict] else
    (ps.zip hs).flatMap fun (p,f) => portDuty fs pos key p f

-- A requested permission was not supplied by the source interface.
-- Only a fixed declaration can discharge it using the checked body.
-- Local storage and returned values have no such declaration evidence.
def proofAt (rs : Rows s cmd) (fs : Facts) (t : Equations.Layout.Transfer) : Facts :=
  match t.origin with
  | .declaration k => portNeeds rs fs t.atUse k t.requested.arguments
  | .localSlot k => [.denied t.atUse k.1]
  | .result p => [.denied t.atUse p]

def writtenAt (c : Direct) (args : List (Site → Facts)) : Facts :=
  if args.length != c.written.length then [.conflict] else
  (args.zip c.written).flatMap fun (read,p,_) => read p

def conversions (rs : Rows s cmd) (fs : Facts) (pos : Site) : Operand → Facts
  | .exact (.typed (.callable _ _ ps _) (.callback (some key))) => portNeeds rs fs pos key ps
  | .call c xs => writtenAt c (xs.map fun x p => conversions rs fs p x)
  | .dispatch _ c _ x xs =>
    conversions rs fs c.atName x ++ writtenAt c (xs.map fun y p => conversions rs fs p y)
  | .unwrap _ x xs => conversions rs fs pos x ++ xs.flatMap (conversions rs fs pos)
  | .directive _ _ x => conversions rs fs pos x
  | .series _ _ xs | .compute _ _ xs | .choice _ xs _ =>
    xs.flatMap (conversions rs fs pos)
  | _ => []

-- Collect allocator operations on the selected operands. As with
-- execution, a fixed length never evaluates its subject. Runtime
-- alternatives all participate in the static obligation.
-- The static ownership pass examines the complete term. Runtime
-- policy follows runtime calls. The typed destination in Wiring.Form
-- accounts for reconstruction after a forced host job.
abbrev ReadCharge := Site → Operand → List Policy.Operation

def collectFrom (picks : Option Body.Providers.Table) (readAt : ReadCharge) (runtime : Bool) : Operand → List Policy.Operation
  | .series op _ xs =>
    let sub := xs.flatMap (collectFrom picks readAt runtime)
    match op.form with
    | .service (.console ..) => sub ++ [⟨op.pos,.unresolved⟩]
    | .service (.helper ..) | .format _ | .buffer (.grow .resize) | .buffer (.grow .reserve)
    | .buffer (.grow (.append _)) | .buffer (.make ..) | .buffer (.grow .make) =>
      sub ++ [⟨op.pos,.allocate⟩]
    | .buffer .freeText | .buffer (.destroyNumber _) | .buffer (.release _) | .buffer .freeDynamic =>
      -- Even a free can call an allocator that acquires storage.
      sub ++ [⟨op.pos,.mayAllocate⟩]
    | .length .. => []
    | .element .. | .view (.item ..) | .deref .. =>
      sub ++ xs.head?.toList.flatMap (readAt op.pos)
    | _ => sub
  | .dispatch _ c possible target xs =>
    collectFrom picks readAt runtime target ++ xs.flatMap (collectFrom picks readAt runtime) ++
      (if !runtime then [] else
       match picks with
       | none => possible.map fun h => ⟨c.atCall,.target h.key⟩
       | some table => match Body.Providers.atSite table c.atCall with
         | some k => [⟨c.atCall,.target k.provider⟩]
         | none => [⟨c.atCall,.unresolved⟩])
  | .call c xs =>
    xs.flatMap (collectFrom picks readAt runtime) ++
      (if runtime then [⟨c.atCall,.target c.head.key⟩] else [])
  | .choice _ xs _ | .compute _ _ xs => xs.flatMap (collectFrom picks readAt runtime)
  | .unwrap _ x xs => collectFrom picks readAt runtime x ++ xs.flatMap (collectFrom picks readAt runtime)
  | .directive _ forced x =>
    if runtime && forced then [] else collectFrom picks readAt runtime x
  | _ => []

def collect := collectFrom none

def operations (runtime : Bool) : Operand → List Policy.Operation :=
  collect (fun _ _ => []) runtime
def charges := operations false

-- A fresh owner bound directly to a scoped slot has a release
-- continuation. Other explicit heap effects on paths reached by fn
-- still need the full checked-body judgment before we can close them.
def pending (u : Use) : Bool :=
  -- A named ordinary numeric copy retains storage at the destination.
  -- Only the scoped form has a cleanup witness from the binding itself.
  if u.sinks.any (fun d => match d with | .bind _ t _ => (numberKind t).isSome | _ => false)
    then true else
  match u.operand,u.sinks with
  | .series ⟨_,.format _,_⟩ _ args,[.auto ..]
  | .series ⟨_,.buffer (.grow .make),_⟩ _ args,[.auto ..]
  | .series ⟨_,.buffer (.make ..),_⟩ _ args,[.auto ..] => !(args.flatMap charges).isEmpty
  | x,_ => !(charges x).isEmpty

-- Projected helpers and stdout use Odin's implicit context. A native
-- operation has no retained call edge for the usual convention check.
def needsContext : Operand → Bool
  | .series ⟨_,.service _,_⟩ .. => true
  | .unwrap _ x xs => needsContext x || xs.any needsContext
  | .directive _ _ x => needsContext x
  | .dispatch _ _ _ x xs => needsContext x || xs.any needsContext
  | .choice _ xs _ | .series _ _ xs | .call _ xs | .compute _ _ xs => xs.any needsContext
  | _ => false

def initial (r : Body.Routine s cmd) : Facts :=
  let h := r.proc.head
  let ins := h.inputs.flatMap fun f =>
    let k := (f.binder,h.key.2)
    match f.param.type with
    | .native "string" | .pointer .. | .declared _ => [Fact.bind k (.arg k)]
    | .fixed .. => [Fact.bind k (.locked k.1)]
    | .slice _ | .dynamic _ => Fact.bind k (.arg k) ::
        (if h.pureFn || f.param.permission == .readOnly then [Fact.bind k (.locked k.1)] else [])
    | _ => []
  (if (h.pureFn || h.convention == "contextless") && r.uses.any (needsContext ·.operand)
    then [Fact.conflict] else []) ++
    (if r.uses.any pending then [Fact.openDebt h.key] else []) ++ ins ++
    (r.uses.flatMap Use.sinks).filterMap fun
    | .reference (some k) => some (.ref k)
    | _ => none

def propagateWith (possibleEdges : Bool) (rs : Rows s cmd) (fs : Facts) : Facts := rs.flatMap fun r =>
  let h := r.proc.head
  let results := h.outputs.zipIdx.flatMap fun (y,i) =>
    match y.type,y.binder with
    | .native "string",some (_,p) | .slice _,some (_,p) | .dynamic _,some (_,p)
    | .pointer ..,some (_,p) | .declared _,some (_,p) => (bound fs (p,h.key.2)).map (Fact.out h.key i)
    | _,_ => []
  let pendingDebt := r.calls.any (fun key => fs.contains (.openDebt key))
  let openEffects := if pendingDebt then [Fact.openDebt h.key] else []
  let unresolved := if h.pureFn && fs.contains (.openDebt h.key) then [Fact.conflict] else []
  let picks := Body.Providers.summary r
  openEffects ++ unresolved ++ results ++ r.occurrences.flatMap fun u =>
    let checks := u.transfers.flatMap (proofAt rs fs) ++ conversions rs fs u.atUse u.operand
    if u.typeOnly then checks else
    let writing := u.sinks.any fun d => match d with | .write => true | _ => false
    let info := traceFrom picks possibleEdges fs u.operand writing
    checks ++ info.needs ++ (u.sinks.zip info.slots).flatMap fun (dest,os) => route h.key u.atUse os dest

def propagate (rs : Rows s cmd) := propagateWith true rs

-- A lexical array cannot escape its enclosing block through a longer
-- lived header. Follow the original owner across re-slicing and calls.
def spans (key : Callee) (ts : ThorIndexRoute.Span) :=
  ts.1 <= key.1.2.1 && key.1.2.2 <= ts.2

def fits (s : Universe) (src dst : Callee) : Bool :=
  src.1.1 == dst.1.1 && src.2 == dst.2 && s.files.any fun (u,t) =>
    path u == src.1.1 && spans src t.span && spans dst t.span &&
      fold (fun n xs =>
        let scope := ["Block","Case","For","Range","If","Switch"].contains (header n).kind
        (!scope || !spans src n.span || spans dst n.span) && xs.all Prod.snd) t

def permitted (s : Universe) (fs : Facts) : Fact → Bool
  | .denied .. | .conflict | .out _ _ (.storage _) | .out _ _ (.column ..) => false
  | .write k => !fs.contains (.bind k (.locked k.1))
  | .replacement k => !fs.contains (.scopedSlot k)
  | .bind dst (.storage src) | .bind dst (.column _ (.storage src)) =>
    fits s src dst && (!fs.contains (.scopedSlot src) || src.1.2.1 <= dst.1.2.1)
  | _ => true

-- Each nonterminal round adds a new fact. Count possible producers
-- (formal or inline storage), slots and per-name flags from the graph.
-- Even a miscount could only leave the interpretation unavailable.
def capacity (rs : Rows s cmd) :=
  let n := rs.foldl (fun i r => i + r.proc.head.inputs.length + r.proc.head.outputs.length +
    (r.uses.flatMap Use.sinks).length) 0
  (2*n+7)*(n+2) + rs.length

def close (step : Facts → Facts) (fs : Facts) : Nat → Option Facts
  | 0 => none
  | n+1 =>
    let more := (step fs).filter fun x => !fs.contains x
    if more.isEmpty then some fs else close step (more.eraseDups ++ fs) n

theorem stable {step fs n out} (ok : close step fs n = some out) :
    (step out).all out.contains := by
  induction n generalizing fs with
  | zero => simp [close] at ok
  | succ n ih =>
    simp only [close] at ok
    split at ok
    · cases ok
      rename_i h
      apply List.all_eq_true.mpr
      intro v mem
      cases bad : out.contains v <;> try rfl
      have found : v ∈ (step out).filter (fun x => !out.contains x) :=
        List.mem_filter.mpr ⟨mem,by simp only [bad,Bool.not_false]⟩
      rw [List.isEmpty_iff.mp h] at found
      contradiction
    · exact ih ok

-- Lack of an origin during propagation is not evidence of freshness.
-- Check existence only after the positive facts have stabilized.
def initialized (fs : Facts) (u : Use) :=
  if u.sinks.any (fun d => match d with | .auto .. => true | _ => false) then
    let slots := (analyze fs u.operand).slots
    slots.length == u.sinks.length && (u.sinks.zip slots).all fun (d,os) =>
      match d with | .auto .. => os.contains .fresh | _ => true
  else true

def valid (rs : Rows s cmd) : Bool :=
  rs.all (fun r => !r.proc.head.pureFn || r.proc.head.outputs.all fun y =>
    match y.type with | .native "string" | .slice _ | .dynamic _ => false | _ => true) &&
  (close (propagate rs) (rs.flatMap initial) (capacity rs)).any fun fs =>
    fs.all (permitted s fs) && rs.all fun r => r.uses.all (initialized fs)

theorem certified {rs : Rows s cmd} (h : valid rs) :
    ∃ fs, (propagate rs fs).all fs.contains ∧ fs.all (permitted s fs) := by
  have ready := (Bool.and_eq_true_iff.mp h).2
  cases eq : close (propagate rs) (rs.flatMap initial) (capacity rs) with
  | none => simp [eq] at ready
  | some fs =>
    rw [eq] at ready
    exact ⟨fs,stable eq,(Bool.and_eq_true_iff.mp ready).1⟩

-- A positive denial requires both a written use and an actual
-- restricted origin. An unknown parameter does not supply either.
theorem demanded {use origin position os} :
    Fact.denied use origin ∈ requireAccess position os ↔
      use = position ∧ Origin.locked origin ∈ os := by
  constructor
  · intro h
    obtain ⟨o,member,made⟩ := List.mem_filterMap.mp h
    cases o <;> simp at made
    obtain ⟨rfl,rfl⟩ := made
    exact ⟨rfl,member⟩
  · rintro ⟨rfl,mem⟩
    exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩

def accessCause : Fact → Option Cause
  | .denied pos origin => some ⟨"check","binding-slice",pos,[origin]⟩
  | _ => none

-- Replay just the final round in source order. Neither a failed
-- fixed point search nor a different lifetime obligation supplies
-- a read-only error. The same closed table governs admission.
def issue (rs : Rows s cmd) : Option Cause := do
  -- Admission includes every possible target. A reported write must
  -- still be derivable when the candidate-only edges are omitted.
  let fs ← close (propagate rs) (rs.flatMap initial) (capacity rs)
  let seen := propagate rs fs
  guard (seen.any fun f => (accessCause f).isSome)
  let sure ← close (propagateWith false rs) (rs.flatMap initial) (capacity rs)
  (seen.filter sure.contains).findSome? accessCause

theorem located {rs : Rows s cmd} {e} (hit : issue rs = some e) :
    ∃ fs pos origin, close (propagate rs) (rs.flatMap initial) (capacity rs) = some fs ∧
      .denied pos origin ∈ propagate rs fs ∧ .denied pos origin ∈ fs ∧
      e = ⟨"check","binding-slice",pos,[origin]⟩ ∧ valid rs = false := by
  obtain ⟨fs,closed,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨sure,_,found⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨left,f,right,eq,why,_⟩ := List.findSome?_eq_some_iff.mp found
  have mem : f ∈ (propagate rs fs).filter sure.contains := by rw [eq]; simp
  have used := (List.mem_filter.mp mem).1
  have inside : f ∈ fs := List.contains_iff_mem.mp (List.all_eq_true.mp (stable closed) f used)
  cases f <;> try contradiction
  case denied p k =>
    cases why
    refine ⟨fs,p,k,closed,used,inside,rfl,?_⟩
    have bad : fs.all (permitted s fs) = false := by
      cases h : fs.all (permitted s fs) with
      | false => rfl
      | true => exact absurd (List.all_eq_true.mp h _ inside) (by simp [permitted])
    simp [valid,closed,bad]


end Production.Standard.General.Source.Raw.Views
