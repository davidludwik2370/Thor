import P3GeneralSourceSDK

namespace Production.Standard.General.Source.Raw
open PartC (Platform Site)
open Reference.Surface Sequence.Fold
open ThorShipReads (World)
set_option autoImplicit false

-- Declaration identity is the original identifier. Package identity
-- is the package token in the first selected file of its directory.
structure Header where
  dir : String
  name : String
  identity : Site

def packageHeader (fs : Files) (dir : String) : Option Header := do
  let pages := fs.filter (·.1.file.dir == dir)
  let page :: _ := pages | none
  let r := header page.2
  guard (pages.all fun f => (header f.2).name == r.name)
  return ⟨dir,r.name,(path page.1,← r.wire.roles.lookup "package")⟩

def headers (fs : Files) :=
  (fs.map (·.1.file.dir)).eraseDups.mapM (packageHeader fs)

-- Resolve the written import path in its own directory. Keep SDK
-- identities disjoint from directories reached through custom roots.
def provider (w : World) (c : Packages.Context) (hs : List Header)
    (dir name : String) : Option Site := do
  match ← Imports.resolve c.lib c.roots dir name with
  | .sdk _ _ =>
    let m ← Opened.unique (Opened.available c) (·.path == name)
    return m.contents.identity
  | .project (.package target _) =>
    let some (.resolved actual) := w (.binding target) | none
    return (← Opened.unique hs (·.dir == actual)).identity
  | .project (.single ..) => none

theorem canonical {w c hs dir name target view id}
    (route : Imports.resolve c.lib c.roots dir name = some (.project (.package target view)))
    (found : provider w c hs dir name = some id) :
    ∃ actual h, w (.binding target) = some (.resolved actual) ∧
      Opened.unique hs (·.dir == actual) = some h ∧ h.identity = id := by
  simp only [provider,route,bind,Option.bind_some] at found
  split at found
  · rename_i actual read
    obtain ⟨h,hit,identity⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨actual,h,read,hit,Option.some.inj identity⟩
  · contradiction

def writtenImport (c : Packages.Context) (u : Frontend.Unit) (t : ThorFrontParse.Tree)
    (name : String) (owner : Site) : Option Catalog.Import := do
  let r ← request t
  let basename ← match r with
    | .qualified (some n) | .selected (some n) .. => some n
    | _ => Packages.base c u.file.dir name <|> do
      let (_,tail) ← Argv.split ':' name
      (Packages.components tail).head?
  let .node row _ _ info := t
  let tokenAt := fun (offset : String) => do
    let pos ← offset.toNat?
    u.pieces.find? (·.pos == pos)
  let offsets := info.attributes.filterMap fun (k,v) => if k == "offset" then some v else none
  let picks ← offsets.mapM fun off => do
    let tk ← tokenAt off
    return (path u,tk.pos,ThorFrontParse.finish tk)
  let loc ← match info.attributes.lookup "wildcard" with
    | some off => do
      let tk ← tokenAt off
      pure (tk.pos,ThorFrontParse.finish tk)
    | none => row.wire.roles.lookup "alias" <|> row.wire.roles.lookup "path" <|> some t.span
  return ⟨owner,basename,r,(path u,loc),picks⟩

def fileScope (w : World) (c : Packages.Context) (hs : List Header) (page : Page) :
    Option Catalog.File := do
  let (u,t) := page
  let xs ← items u [] t []
  let names ← globals u xs
  let uses ← (xs.filter fun x => (header x.item).kind == "Import").mapM fun x => do
    let name ← Literal.unquote (header x.item).op
    let owner ← provider w c hs u.file.dir name
    return Catalog.Guarded.mk x.path (← writtenImport c u x.item name owner)
  return ⟨path u,names.map (fun n => ⟨n.path,n.item.entry⟩),uses⟩

-- Installed Thor packages are discovered as real project files.
-- The type-query stub has no startup, exports, or runtime body to
-- execute. Keep its real sites for lookup. Only the installed
-- directory with the declaration-only stub can have this role.
def typeService (c : Packages.Context) (dir : String) : Bool :=
  Opened.authorized c "thor:intrinsics" && c.lib.installed.any fun rt =>
    Origins.absolute c.lib.win rt "intrinsics" == dir &&
    (match c.lib.entry with
     | .package root _ => root != dir
     | .single root _ => root != dir)

def stub (u : Frontend.Unit) :=
  match u.pieces.map ThorFrontParse.txt with
  | ["package","thor_intrinsics",";","result_type_of",":",":","proc","(",arg,":","$",ty,")",
      "-",">","typeid","{","#","assert","(","false",",",msg,")",";","return",out,";","}",";"] =>
    arg == "call" && ty == "T" && out == ty && (Literal.unquote msg).isSome
  | _ => false

def classify (c : Packages.Context) (fs : Files) (units : List Catalog.Unit) :
    Option Catalog.Project := do
  let libs := Opened.available c
  let (support,user) := units.partition fun e => typeService c e.path
  if support.isEmpty then return ⟨libs,user⟩
  let [pkg] := support | none
  let [(u,_)] := fs.filter (·.1.file.dir == pkg.path) | none
  guard (u.file.name == "intrinsics.thor" && stub u)
  let [file] := pkg.files | none
  let [⟨[],e⟩] := file.entries | none
  guard (file.imports.isEmpty && e.visibility == .external && e.name == "result_type_of")
  let service : Opened.Module := ⟨"thor:intrinsics",⟨"intrinsics",pkg.identity,[e]⟩,true⟩
  return ⟨service :: libs.filter (·.path != service.path),user⟩

-- External library headers are only inputs to import resolution. A
-- retained project unit always requires its own files and declarations.
def catalogWith (native : List Header) (w : World) (c : Packages.Context) (fs : Files) :
    Option Catalog.Project := do
  let hs ← headers fs
  let packages ← hs.mapM fun h => do
    let pages := fs.filter (·.1.file.dir == h.dir)
    return Catalog.Unit.mk h.dir h.name h.identity (← pages.mapM (fileScope w c (hs ++ native)))
  classify c fs packages

-- Ordinary discovery never assumes a native implementation.
def catalog := catalogWith []

-- Keep a missing static condition distinct from a negative answer,
-- even if omitting the declaration would reveal a different name.
def ready (p : Catalog.Project) (a : Catalog.Answers) :=
  decide (((Catalog.modules p a).map (·.contents.identity)).Nodup) &&
  decide (((p.units.flatMap (·.files)).map (·.path)).Nodup) &&
  p.units.all fun u => u.files.all fun f =>
    f.entries.all (fun e => e.item.site.1 == f.path && (Catalog.active a e.path).isSome) &&
    f.imports.all (fun i => (Catalog.active a i.path).isSome) &&
    (Catalog.scope p a u f).isSome

theorem complete {p a} {env : Origin.Environment} (fixed : env.modules = Catalog.modules p a) :
    ready p a = true ↔ Catalog.Complete p a env := by
  simp [ready,Catalog.Complete,fixed,and_assoc]

-- A file initializer can be the only use of a template. Keep the
-- checked host graph identities with its value, so an initializer can
-- consume a private template without exporting or re-running it.
structure Computed where
  value : PartC.Value
  checked : List PartC.Callee

-- A decision is local to the caller instance and the enclosing call.
-- A retained argument has an entry with no image. An absent entry
-- leaves its eligibility undecided.
abbrev ArgumentImages := List (Nat × Option PartC.Value)

-- The type and body passes need the same original trees, including
-- declarations with no active names and imported packages.
structure Universe where
  files : Files
  project : Catalog.Project
  -- Only the host continuation can extend this table. Use the original
  -- file and expression span so identity survives scope refinement.
  computed : List (Site × Computed)
  stagedArgs : List ((PartC.Callee × Site) × ArgumentImages)

def assembled (fs : Files) (b : SDK.Bundle) (w : World) : Option Universe := do
  let pages := fs ++ b.extra
  return ⟨pages,← catalog (SDK.bindings b w) b.context pages,[],[]⟩

def assemble (p : Platform) (i : Origins.Prepared) (fs : Files) (w : World) : Option Universe :=
  (SDK.bundle p (Requests.key i) fs).bind (fun b => assembled fs b w)

noncomputable def collect (w : World) (p : Platform) (i : Origins.Prepared) :
    Option Universe :=
  (read w p i).bind fun fs => assemble p i fs w

-- Keep the original packet list intact for syntax/position proofs.
-- User declaration checks range over the units admitted by classify.
def Universe.userFiles (s : Universe) :=
  s.files.filter fun page => s.project.units.any (·.path == page.1.file.dir)

theorem initial {w p i s} (found : collect w p i = some s) : s.computed = [] := by
  simp only [collect,assemble,assembled,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨_,_,_,_,_,_,rfl⟩ := found
  rfl

theorem unselected {w p i s} (found : collect w p i = some s) : s.stagedArgs = [] := by
  simp only [collect,assemble,assembled,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨_,_,_,_,_,_,rfl⟩ := found
  rfl

def resolve (s : Universe) (a : Catalog.Answers) (x : Catalog.UseSite) :=
  if ready s.project a then Catalog.resolve s.project a x else none

theorem located {s a x d} {env : Origin.Environment}
    (hit : resolve s a x = some d) (same : env.modules = Catalog.modules s.project a) :
    Catalog.Complete s.project a env ∧
    ∃ y, Catalog.locate s.project a x = some y ∧ Origin.lookup env y = some (.original d) := by
  unfold resolve at hit
  split at hit
  · rename_i ok
    exact ⟨(complete same).mp ok,Catalog.bound ((complete same).mp ok) hit⟩
  · contradiction

theorem fromRequest {p : Platform} {x : PartC.Input} {i s}
    (prepared : ThorShipReads.run (Physical.effective x)
      (Origins.prepare p (Origins.request x)) = some i)
    (hit : collect (Physical.effective x) p i = some s) :
    ∃ fs b, Syntax.Project p x (packets fs) ∧ SDK.bundle p (Requests.key i) fs = some b ∧
      s.files = fs ++ b.extra ∧
      catalog (SDK.bindings b (Physical.effective x)) b.context s.files = some s.project := by
  simp only [collect,assemble,assembled,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨fs,ok,b,added,pr,cfg,rfl⟩ := hit
  exact ⟨fs,b,(project prepared).mp (by rw [ok]; rfl),added,rfl,cfg⟩

theorem abstractRequest {p : Platform} {x : PartC.Input} {i s}
    (empty : p.sdk = [])
    (prepared : ThorShipReads.run (Physical.effective x)
      (Origins.prepare p (Origins.request x)) = some i)
    (hit : collect (Physical.effective x) p i = some s) :
    Syntax.Project p x (packets s.files) ∧
      catalog (Physical.effective x) (Packages.context p i) s.files = some s.project := by
  obtain ⟨fs,b,exactFs,cfg,pages,pr⟩ := fromRequest prepared hit
  rw [SDK.abstractOnly empty] at cfg
  cases cfg
  simp only [List.append_nil] at pages
  have eq : SDK.bindings ⟨Packages.context p (Requests.key i),[],[]⟩ (Physical.effective x) =
      Physical.effective x := by funext q; cases q <;> simp [SDK.bindings]
  rw [eq] at pr
  refine ⟨pages.symm ▸ exactFs,?_⟩
  unfold Requests.key at pr
  split at pr <;> exact pr

end Production.Standard.General.Source.Raw
