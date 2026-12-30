import P3GeneralSourceProgram
import P3GeneralSourceSelection
import P3VetConfigDelivery

namespace Practical.Verdicts.Selection
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open General General.Source General.Source.Sequence.Fold
open ThorShipReads (World)

-- This is the selected source *before* considering any analysis result.
-- A successful lookup consumes a closed import graph. Undecided guards
-- are not interpreted as inactive declarations.
structure Input where
  request : Origins.Prepared
  files : Raw.Universe
  answers : Catalog.Answers
  host : String × String

def declarations (s : Input) : List Site :=
  s.files.project.units.flatMap fun u => u.files.flatMap fun f =>
    (Catalog.present s.answers f.entries).map (·.site)

-- Switching a guarded import can change the provider without changing
-- a single declaration site. Bind the import as well as the pages.
abbrev ImportKey := Site × Site × List Site
def reference (d : Catalog.Import) : ImportKey := (d.atUse,d.owner,d.selected)
def dependencies (s : Input) : List ImportKey :=
  s.files.project.units.flatMap fun u => u.files.flatMap fun f =>
    (Catalog.present s.answers f.imports).map reference

structure Key where
  host : String × String
  root : Physical.Request
  cmd : Argv.Command
  pages : List ThorFrontDiscovery.Entry
  globals : List Site
  imports : List ImportKey
  main : Callee
  deriving DecidableEq

def select (s : Input) : Option Key := do
  let key ← Raw.entry s.request s.files s.answers
  return ⟨s.host,s.request.root,Requests.project s.request.command,
    s.files.files.map (·.1.file),declarations s,dependencies s,key⟩

-- Discovery reads only the effective snapshot, including overlays. A
-- different set of flags must be interpreted on its own snapshot.
noncomputable def load (w : World) (p : Platform) (i : Origins.Prepared)
    (a : Catalog.Answers) : Option Input :=
  (Raw.collect w p i).map fun fs => ⟨i,fs,a,p.host⟩

variable {s : Input} {key : Key}
theorem selected {w p i a} (hit : load w p i a = some s) :
    s.request = i ∧ s.host = p.host ∧
    ∃ img q pages, Raw.config p i = some img ∧
      Physical.Walked w (Raw.follow p i img) i.root q ∧ q.pending = [] ∧
      Raw.parse {img with disk := q.sources} q.sources = some pages ∧
      Raw.assemble p i pages w = some s.files ∧
      ∀ u, u ∈ pages.map Prod.fst ↔ u.file ∈ q.sources ∧
        Frontend.select {img with disk := q.sources} u.file = some (some u) := by
  obtain ⟨u,got,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨pages,read,assembled⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨img,q,cfg,ran,done,parsed⟩ := Raw.closed read
  exact ⟨rfl,rfl,_,_,_,cfg,ran,done,parsed,assembled,
    FileRules.selected (Raw.filesExact parsed)⟩

theorem exactKey (ok : select s = some key) :
    key.globals = declarations s ∧ key.pages = s.files.files.map (·.1.file) ∧
    key.cmd = Requests.project s.request.command ∧ key.host = s.host ∧
    key.root = s.request.root ∧ Raw.entry s.request s.files s.answers = some key.main := by
  unfold select at ok
  cases h : Raw.entry s.request s.files s.answers with
  | none => rw [h] at ok; contradiction
  | some k => rw [h] at ok; cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem origin (ok : select s = some key) :
    Raw.ready s.files.project s.answers ∧
    ∃ e, s.request.entries.head? = some e ∧
      Raw.mainKey s.files s.answers e.dir = some key.main ∧
      Raw.Types.signature s.files s.answers key.main.1 =
        some ⟨key.main,false,"odin",[],[]⟩ := by
  have found := (exactKey ok).2.2.2.2.2
  obtain ⟨_,_,e,first,main⟩ := (by
    simpa only [Raw.entry,bind,Option.bind_eq_some_iff] using found :
      ∃ z, guard (Requests.executable s.request.command) = some z ∧
        ∃ e, s.request.entries.head? = some e ∧
          Raw.executable s.files s.answers e.dir = some key.main)
  obtain ⟨decl,sig⟩ := Raw.mainOrigin main
  refine ⟨?_,e,first,decl,sig⟩
  cases eq : Raw.ready s.files.project s.answers with
  | true => rfl
  | false => simp [Raw.mainKey,eq,guard,failure] at decl

theorem active (ok : select s = some key) {site} :
    site ∈ key.globals ↔ ∃ u ∈ s.files.project.units, ∃ f ∈ u.files, ∃ d ∈ f.entries,
      Catalog.active s.answers d.path = some true ∧ d.item.site = site := by
  rw [(exactKey ok).1]
  simp only [declarations,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,hu,f,hf,d,hd,eq⟩
    obtain ⟨p,hp,yes⟩ := Catalog.available hd
    exact ⟨_,hu,_,hf,_,hp,yes,eq⟩
  · rintro ⟨u,hu,f,hf,d,hd,yes,eq⟩
    exact ⟨_,hu,_,hf,d.item,List.mem_filterMap.mpr ⟨_,hd,by simp [yes]⟩,eq⟩

theorem provider (ok : select s = some key) {ref} :
    ref ∈ key.imports ↔ ∃ u ∈ s.files.project.units, ∃ f ∈ u.files, ∃ d ∈ f.imports,
      Catalog.active s.answers d.path = some true ∧ reference d.item = ref := by
  have eq : key.imports = dependencies s := by
    simp only [select,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,hit⟩ := ok
    cases hit; rfl
  rw [eq]
  simp only [dependencies,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,hu,f,hf,d,hd,eq⟩
    obtain ⟨p,hp,yes⟩ := Catalog.available hd
    exact ⟨_,hu,_,hf,_,hp,yes,eq⟩
  · rintro ⟨u,hu,f,hf,d,hd,yes,eq⟩
    exact ⟨_,hu,_,hf,d.item,List.mem_filterMap.mpr ⟨_,hd,by simp [yes]⟩,eq⟩

theorem same {w p i j} (same : Requests.Same i j) (a) :
    (load w p i a).bind select = (load w p j a).bind select := by
  unfold load
  rw [Raw.sameCollection w p same]
  have cmd := congrArg Origins.Prepared.command same.2.2
  have root := congrArg Origins.Prepared.root same.2.2
  change Requests.project i.command = Requests.project j.command at cmd
  change i.root = j.root at root
  cases Raw.collect w p j <;> simp [select,declarations,dependencies,cmd,root,Raw.sameEntry same]

end Practical.Verdicts.Selection
