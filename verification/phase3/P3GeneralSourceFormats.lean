import P3GeneralSourceChoose

namespace Production.Standard.General.Source.Raw
open Reference.Surface
open ThorShipReads (World)
set_option autoImplicit false

-- This is the interface judgment, given that an installed library has
-- its specified native denotation. It is separate from collect. The
-- latter still needs full discovery of the runtime implementation.
def nativeHeader (w : World) (c : Packages.Context) (fs : Files) (lib : Library.Package) :
    Option Header := do
  let name := "thor:" ++ lib.key
  let m ← Opened.unique (Opened.available c) (·.path == name)
  let dir := Origins.absolute c.lib.win (← c.lib.installed) lib.key
  guard (fs.all fun p => p.1.file.dir != dir)
  let root := match c.lib.entry with | .package r _ | .single r _ => r
  guard (root != dir)
  let some (.resolved actual) := w (.binding dir) | none
  guard (actual == dir)
  return ⟨dir,m.contents.name,m.contents.identity⟩

theorem nativeIdentity {w c fs lib h} (ok : nativeHeader w c fs lib = some h) :
    Opened.authorized c ("thor:" ++ lib.key) ∧ w (.binding h.dir) = some (.resolved h.dir) ∧
      ∀ p ∈ fs, p.1.file.dir ≠ h.dir := by
  simp only [nativeHeader,Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨m,found,rt,_,_,free,_,_,last⟩ := ok
  have mem : m ∈ (Opened.available c).filter (·.path == "thor:" ++ lib.key) := by
    unfold Opened.unique at found
    split at found
    · cases found
      simp_all only [List.mem_singleton]
    · contradiction
  obtain ⟨inside,name⟩ := List.mem_filter.mp mem
  have auth := (Opened.provenance inside).2
  rw [beq_iff_eq.mp name] at auth
  simp [guard] at free
  split at last
  · rename_i actual reply
    by_cases eq : actual = Origins.absolute c.lib.win rt lib.key
    · subst actual
      simp [guard] at last
      subst h
      exact ⟨auth,reply,by simpa using free⟩
    · simp [guard,eq] at last
      contradiction
  · contradiction

-- A selector on the implicit context is a pure allocator read. A
-- similarly named field, local alias or factory needs its own rule.
def Regional.ambient (t : ThorFrontParse.Tree) : Bool := (do
  guard ((header t).kind == "Selector" && (header t).op == ".")
  let base ← child t "expr"
  let f ← child t "field"
  guard ((header base).kind == "Implicit" && (header base).name == "context")
  guard ((header f).kind == "Ident" && (header f).name == "allocator")) |>.isSome

namespace Operand
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold Reference.Surface
set_option autoImplicit false

-- A qualifier is not a capability. Start at the resolved entry, require
-- the external projection with its exact site and exclude retained code.
def external (s : Universe) (e : Names.Entry) : Option String := do
  guard (!(declarations s).contains e.site)
  let m ← Opened.unique s.project.libraries fun m =>
    m.contents.active.contains e && m.contents.identity == (m.path,0,0)
  let key := m.path ++ "/" ++ e.name
  guard (e.visibility == .external && e.site == (key,0,0))
  return key

theorem retained {s : Universe} {e : Names.Entry} (body : e.site ∈ declarations s) :
    external s e = none := by
  simp [external,body,guard]

def serviceKey (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (bs : Frames) (t : Tree) : Option String := do
  let .inr e ← binding s a u (← child t "callee") bs | none
  external s e

theorem boundService {s a u bs t key} (ok : serviceKey s a u bs t = some key) :
    ∃ f e, child t "callee" = some f ∧ binding s a u f bs = some (.inr e) ∧
      e.site ∉ declarations s ∧ e.site = (key,0,0) := by
  simp only [serviceKey,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,callee,(_|e),bound,h⟩ := ok
  · contradiction
  change external s e = some key at h
  refine ⟨f,e,callee,bound,fun mem => ?_,?_⟩
  · rw [retained mem] at h
    contradiction
  · simp [external,guard,Option.bind_eq_some_iff] at h
    grind

namespace Formats

def inferredOne (op : Operand) : Option Ground := do
  let [ty] ← op.inferred | none
  return ty

def sdk (key : String) (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) :
    Option (Slot.Print.Service × List Site × List Operand) := do
  let mut plan ← Slot.Print.Console.select key
  let raw ← group t "args"
  let args ← named t xs "args"
  guard (raw.length == args.length)
  let mut sites := []
  for (x,arg) in raw.zip args do
    let (p,actual) ← Direct.argument u x arg.width
    plan ← plan.argument actual.label (← arg.inferred)
    sites := p :: sites
  return (.console plan,sites.reverse,args)

-- The token grammar reads options such as .Left and rune literals.
-- Bind the value of every option back to its own expression tree before
-- consulting constant information. A runtime bool cannot select grouping.
def syntaxOf (u : Frontend.Unit) (x : Tree) : Option (Site × Choice.Terms) := do
  let ts ← Interpolation.term (path u,0,0) u.file.raw x.span.1 x.span.2
  let (p,_) ← Direct.argument u x 1
  let payload ← if (header x).kind == "FieldValue" then do
      let label::eq::rest := ts | none
      guard (eq.text == "=" && label.text == (header (← child x "field")).name)
      pure rest
    else pure ts
  guard (Calls.region payload == some p)
  return (p,ts)

abbrev Arguments := List (Site × Option Operand)

def optionValue (ops : Arguments) : Choice.Evaluate := fun ts => do
  let v ← (← (← ops.lookup (← Calls.region ts))).scalar
  if let some b := v.flag? then return .flag b
  return .integer (← v.integer?)

def ambientAt (bound : List (Site × Tree)) (ts : Choice.Terms) : Bool := (do
  let x ← bound.lookup (← Calls.region ts)
  let v ← if (header x).kind == "FieldValue" then child x "value" else pure x
  guard (Regional.ambient (Opt.ungroup v))) |>.isSome

def helper (key : String) (u : Frontend.Unit) (t : Tree) (xs : Parts (Option Operand)) :
    Option (Slot.Print.Service × List Site × List Operand) := do
  guard (key.startsWith "thor:format/")
  let raw ← group t "args"
  let syntaxParts ← raw.mapM (syntaxOf u)
  let payloads ← raw.mapM (fun x => part xs x.span)
  let ops := (syntaxParts.map Prod.fst).zip payloads
  guard ((ops.map Prod.fst).Nodup)
  let bound := (syntaxParts.map Prod.fst).zip raw
  let sel ← FormatCall.resolveWith (ambientAt bound) (optionValue ops) key (syntaxParts.map Prod.snd)
  let v ← Calls.region sel.value
  let w ← match sel.width with
    | some ts => do pure (some (← Calls.region ts))
    | none => pure none
  let f : Slot.Print.Field := ⟨v,w,sel.spec,sel.widthFirst⟩
  let runtime := ops.filter (fun x => f.sites.contains x.1)
  guard (runtime.map Prod.fst == f.sites)
  let args ← runtime.mapM Prod.snd
  let ty ← inferredOne (← (← ops.lookup v))
  guard (FormatCall.admissible sel (← Slot.Print.abi ty))
  return (.helper f ty,f.sites,args)

end Formats

def nativeCall (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (t : Tree) (xs : Parts (Option Operand)) : Option (Slot.Op × List Site × List Operand) := do
  let key ← serviceKey s a u bs t
  let (op,sites,args) ← Formats.sdk key u t xs <|> Formats.helper key u t xs
  return (⟨site u t,.service op,some op.output⟩,sites,args)

end Operand
end Production.Standard.General.Source.Raw
