import P3GeneralSourceProtocol
import P3DeclSyntax
import P3GeneralSourceInstances
import P3GeneralChecking
import P3GeneralAllocation

/- Check source declarations before throwing away procedures absent
   from the entry graph. An unanswered check is distinct from a use
   which is known to violate the declaration's policy. -/
namespace Production.Standard.General.Source.Raw.Check
open PartC (Site Callee)
open Sequence.Fold Resolved.Core
open ThorFrontParse (Tree)
set_option autoImplicit false

inductive Hook where
  | init | fini
  deriving DecidableEq

structure Tags extends Attributes.Parsed where
  hooks : List Hook := []

-- Use the attribute group's own delimiters and raw source positions.
-- Visibility has already been decided by fileScope. Retain contracts
-- separately. An unknown attribute cannot disappear from this pass.
def annotation (u : Frontend.Unit) (acc : Tags) (t : Tree) :
    Option Tags := do
  let ts := (ThorFrontParse.join u.pieces).filter fun token =>
    t.span.1 ≤ token.pos && ThorFrontParse.finish token ≤ t.span.2
  let ([],[form,atSign]) ← ts.foldlM (Calls.group (path u) u.file.raw) ([],[]) | none
  guard (atSign.text == "@")
  let parts := if form.text == "(" then Attributes.items form else [[form]]
  guard (!parts.isEmpty)
  parts.foldlM (fun acc xs =>
    let one (name : String) := xs.length == 1 && xs.head?.any (·.text == name)
    if one "init" then some {acc with hooks := acc.hooks ++ [.init]}
    else if one "fini" then some {acc with hooks := acc.hooks ++ [.fini]}
    else if xs.head?.any (·.text == "private") then some acc
    else (Attributes.add atSign form acc.toParsed xs).map (fun p => {acc with toParsed := p})) acc

-- The tag tokens come from the active prologue. Ignore occurrences
-- in comments, literals, longer option names and ordinary Odin files.
def filePromise (u : Frontend.Unit) : Option Site := do
  guard (ThorFrontParse.thorMode u.file.name false)
  u.prologue.tags.findSome? fun t => do
    let text ← ThorFrontLex.decode t.text
    let chars := Delivery.Child.Decl.untag text.toList
    let name :: rest := (chars.splitOnP Delivery.Child.whitespace).filter (!·.isEmpty) | none
    guard (name == "vet".toList)
    guard (rest.any fun w => (w.splitOnP (· == ',')).contains "no_alloc".toList)
    return (path u,t.pos,t.pos + t.text.length)

def annotations (d : Decl) : Option Tags := do
  let groups ← if (header d.binder.declaration).kind == "Procedure" then some []
    else group d.binder.declaration "attributes"
  let tags ← groups.foldlM (annotation d.unit) {}
  -- A file policy applies to procedures in this file only. An explicit
  -- declaration policy supplies the nearer site for the same obligation.
  if (header d.value).kind != "Procedure" then return tags
  let pos := filePromise d.unit
  return {tags with policy := {tags.policy with free := tags.policy.free <|> pos}}

-- Selection includes file-private and unused binders. The catalog is
-- ordered by package. Use the files themselves for diagnostic order.
def active (s : Universe) (a : Catalog.Answers) : Option (List Site) := do
  let byFile ← s.userFiles.mapM fun (u,t) => do
    let xs ← items u [] t []
    let names ← subjects u xs
    guard (names.all fun d => (Catalog.active a d.path).isSome)
    return (Catalog.present a names).map (·.entry.site)
  return byFile.flatten

structure Member (s : Universe) (cmd : Argv.Command) where
  key : Site
  tags : Tags
  code : Option (Body.Routine s cmd)
  more : Body.Instances s cmd

variable {s : Universe} {a : Catalog.Answers} {cmd : Argv.Command}
abbrev Members (s : Universe) (cmd : Argv.Command) := List (Member s cmd)

def Member.base (m : Member s cmd) := {m with more := []}
def allRows (ms : Members s cmd) : Body.Rows s cmd :=
  ms.filterMap Member.code ++ (ms.flatMap Member.more).map Prod.snd

-- A queried result pack has a structural interface before any of its
-- values need storage. Storage checks remain at the point of use.
def described : Ground → Bool
  | .aggregate "struct" fields => fields.all fun field => described field.2
  | t => (Slot.ofType t).isSome
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    rename_i mem
    have h := List.sizeOf_lt_of_mem mem
    have : sizeOf field.2 < sizeOf field := by cases field; simp; omega
    omega

-- Type formation is independent of how many values an executable
-- callback slot can deliver. Traverse the entire signature. Apply the
-- scalar-slot restriction only when actual storage is requested.
def callbackName (h : Linking.Head Ground) : Option String := do
  guard (h.convention == "odin")
  let label := fun (n ty : String) => if n == "_" then ty else n ++ ":" ++ ty
  let ins ← h.inputs.mapM fun f => do
    guard (f.param.supplied.isNone && !f.param.variadic)
    let permission := match f.param.permission with
      | .inferred => ""
      | .readOnly => "#ro "
      | .writable => "#mut "
    guard (permission.isEmpty || f.param.type == .slice (.native "int"))
    return permission ++ label f.name (← Slot.port f.param.type).name
  let out ← h.outputs.mapM fun r => do
    return label ((r.binder.map Prod.fst).getD "_") (← Slot.port r.type).name
  return (if h.pureFn then "fn(" else "proc(") ++ String.intercalate "," ins ++ ")" ++
    (if out.isEmpty then "" else "->(" ++ String.intercalate "," out ++ ")")

-- Describing an alias does not allocate the table. Preserve the
-- callback interface, even when the only use is a type query.
def tablePrefix (t : Ground) (h : Types.Prototype) : Option String := do
  let (label,element) ← match t with
    | .fixed n e => some ("[" ++ toString n ++ "]",e)
    | .slice e => some ("[]",e)
    | .dynamic e => some ("[dynamic]",e)
    | _ => none
  guard (element == h.head.signature.key && (callbackName h.head).isSome)
  return label

def isAlias : Types.Part → Bool
  | .tableType t h => (tablePrefix t h).isSome
  | .record _ layout => ((Types.admitted layout).bind Types.Row.layout).isSome
  | x@(.procedure h) => (callbackName h.head).isSome && x.ground.isSome
  | .query | .family .. | .mixed .. | .target .. => true
  | x => x.ground.any described

def delayed : Types.Part → Bool
  | .generic _ => true
  | .target h => Types.receivesCallback h.head
  | _ => false

-- Constants and type aliases are checked separately from procedures.
-- A variable requires initialization and does not count as a constant.
-- A nominal identity alone cannot check the definition of a type.
def member (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (k : Site) :
    Option (Member s cmd) := do
  let d ← declared s a k
  let tags ← annotations d
  guard (!variableGroup d.binder.declaration)
  if (header d.value).kind == "Procedure" then
    if let some body := Body.routine s a cmd k then return ⟨k,tags,some body,[]⟩
    let eligible ← (if (header d.binder.declaration).kind == "Procedure" then
        some (Types.inlineParent s a d).isSome
      else (Types.definitions s a k).map delayed)
    guard (eligible && tags.hooks.isEmpty)
    return ⟨k,tags,none,[]⟩
  guard (tags.policy.unused.isNone && tags.policy.free.isNone && tags.contract.isEmpty && tags.hooks.isEmpty)
  guard ((constants s a a k).isSome || (Types.definitions s a k).any isAlias ||
    nativeAlias s a k == some "soa_zip")
  return ⟨k,tags,none,[]⟩

def primary (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) := do
  let keys ← active s a
  guard keys.Nodup
  keys.mapM (member s a cmd)

theorem exactKey {k row} (ok : member s a cmd k = some row) :
    row.key = k ∧ row.more = [] ∧ ∃ d, declared s a k = some d ∧ annotations d = some row.tags ∧
      ((header d.value).kind = "Procedure" → row.code = Body.routine s a cmd k) ∧
      (∀ r, row.code = some r → Body.routine s a cmd k = some r) := by
  simp only [member,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,source,t,found,_,_,ok⟩ := ok
  split at ok
  · split at ok
    · rename_i r hit
      cases ok
      exact ⟨rfl,rfl,d,source,found,fun _ => hit.symm,fun _ same => hit.trans same⟩
    · rename_i absent
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,ok⟩ := ok
      cases ok
      refine ⟨rfl,rfl,d,source,found,fun _ => ?_,fun _ same => by contradiction⟩
      cases h : Body.routine s a cmd k with
      | none => rfl
      | some r => exact False.elim (absent r h)
  · rename_i other
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,hit⟩ := ok
    cases hit
    exact ⟨rfl,rfl,d,source,found,fun eq => False.elim (other (beq_iff_eq.mpr eq)),
      fun _ same => by contradiction⟩

theorem allPrimary {ms} (ok : primary s a cmd = some ms) :
    active s a = some (ms.map Member.key) ∧ (ms.map Member.key).Nodup ∧
      ∀ m ∈ ms, member s a cmd m.key = some m := by
  simp only [primary,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ks,source,_,unique,derived⟩ := ok
  have keep : ms.map Member.key = ks ∧ ∀ m ∈ ms, member s a cmd m.key = some m := by
    clear source unique
    induction ks generalizing ms with
    | nil => cases derived; exact ⟨rfl,by simp⟩
    | cons k rest ih =>
      simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at derived
      obtain ⟨m,one,tail,hit,rfl⟩ := derived
      obtain ⟨eq,all⟩ := ih hit
      have h := (exactKey one).1
      exact ⟨by rw [List.map_cons,h,eq],by
        intro x mem
        rcases List.mem_cons.mp mem with rfl|inside
        · rw [h]; exact one
        · exact all _ inside⟩
  rw [keep.1]
  exact ⟨source,by simpa [guard] using unique,keep.2⟩


def extendMember (xs : Body.Instances s cmd) (m : Member s cmd) :=
  {m with more := xs.filter fun x => x.1.head.key.1 == m.key}

-- Global aliases and procedure headers have no enclosing activation.
-- Check their source reads even if the declaration is never invoked.
-- Their only new effects can be obligations on callback providers.
def declarationNotes (s : Universe) (a : Catalog.Answers) (d : Decl) : List Types.Mention :=
  let t := match d.routine with
    | some (sig,_) => if Types.hasPoly sig then none else some sig
    | none => if (constants s a a d.binder.entry.site).isSome then none else some d.value
  match t with
  | none => []
  | some x =>
    if fold (α := Bool) (fun t xs => (header t).kind == "Call" || xs.any Prod.snd) x then
      (Types.formation s a d.unit [] (Types.definitions s a) (constants s a a) x).evidence
    else []

def declaredNotes (a : Catalog.Answers) (ms : Members s cmd) :=
  ms.flatMap fun m => ((declared s a m.key).map (declarationNotes s a)).getD []

def seeds (a : Catalog.Answers) (ms : Members s cmd) :=
  (ms.filterMap Member.code).flatMap Body.Routine.required ++
    (declaredNotes a ms).filterMap (·.request)

-- One row per source declaration for visibility and startup order.
-- Retain a separate activation for every checked substitution on it.
def populate (a : Catalog.Answers) (ms : Members s cmd) (uses : List Direct)
    (rounds : Nat) : Option (Members s cmd) := do
  let more ← Body.sweep (s := s) (cmd := cmd) a uses rounds []
  guard (more.all fun x => ms.any fun m => m.key == x.1.head.key.1 &&
    (m.code.isNone || Types.receivesCallback x.1.head))
  return ms.map (extendMember more)

-- No unchecked ordinary body, even when its result is never used.
-- A proc alias has no signature at its own declaration site.
def covered (a : Catalog.Answers) (ms : Members s cmd) :=
  ms.all fun m => m.code.isSome || !m.more.isEmpty ||
    !(Types.signature s a m.key).any Types.receivesCallback

def entriesAt (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command)
    (rounds : Nat) := do
  let ms ← primary s a cmd
  let rows ← populate a ms (seeds a ms) rounds
  guard (covered a rows)
  return rows

-- One breadth expansion per declaration suffices for paths without
-- polymorphic recursion. The unbounded judgment is Body.Generated.
-- Failure to close within these rounds remains incomplete.
def entries (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) :=
  entriesAt s a cmd ((declarations s).length + 1)

theorem complete {ms} (ok : entries s a cmd = some ms) :
    active s a = some (ms.map Member.key) ∧ (ms.map Member.key).Nodup ∧
      ∀ m ∈ ms, member s a cmd m.key = some m.base ∧ Body.genuine a m.more := by
  simp only [entries,entriesAt,populate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨base,derived,rows,⟨more,step,_,_,rfl⟩,_,_,rfl⟩ := ok
  obtain ⟨keys,nodup,all⟩ := allPrimary derived
  have same : (base.map (extendMember more)).map Member.key = base.map Member.key := by
    rw [List.map_map]; rfl
  rw [same]
  refine ⟨keys,nodup,?_⟩
  intro m mem
  obtain ⟨item,present,rfl⟩ := List.mem_map.mp mem
  have h := all _ present
  have eq : (extendMember more item).base = item := by
    have empty := (exactKey h).2.1
    cases item
    simp_all only [Member.base,extendMember]
  refine ⟨by rw [eq]; exact h,?_⟩
  intro x inside
  exact (Body.checked step (by simp [Body.genuine])).1 x (List.mem_filter.mp inside).1

theorem receiverChecked {ms : Members s cmd} {n} (ok : entriesAt s a cmd n = some ms)
    {m} (mem : m ∈ ms) {h} (head : Types.signature s a m.key = some h)
    (accepts : Types.receivesCallback h) : m.code.isSome ∨ m.more ≠ [] := by
  simp only [entriesAt,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,rows,_,_,check,rfl⟩ := ok
  have every : covered a rows := by simpa [guard] using check
  simpa [head,accepts] using List.all_eq_true.mp every _ mem

theorem regular {ms : Members s cmd} (derived : entries s a cmd = some ms)
    {m r} (mem : m ∈ ms) (code : m.code = some r) :
    Body.routine s a cmd r.proc.head.key.1 = some r := by
  obtain ⟨_,_,d,_,_,_,made⟩ := exactKey ((complete derived).2.2 m mem).1
  have actual := made r code
  rw [(Body.origin actual).2.1]
  exact actual
end Production.Standard.General.Source.Raw.Check
