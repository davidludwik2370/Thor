import P3Load
import ThorFrontProject

/- Build one project from the actual walk. Parse each active body once.
   Keep the inactive file's ordinal without installing declarations for
   it. A missing packet or an unresolved cell is never proof of validity. -/
namespace Production.Project
open ThorFrontDiscovery (Image Entry Header)
open ThorFrontCatalog (World Catalog)
open ThorFrontFiles (Location Flags)
open ThorFrontBodies (Nodes roots walk Reached)
open PartC (Snapshot Site)
set_option autoImplicit false

structure File where
  header : Header
  packet : Option ThorFrontParse.Packet

def build (img : Image) (e : Entry) : Option File := do
  let some u ← Frontend.select img e |
    return ⟨{ source := e, active := false },none⟩
  let kw::name::semi::tail := u.pieces | none
  guard (ThorFrontParse.txt kw == "package" && ThorFrontParse.isName name &&
    ThorFrontParse.txt semi == ";")
  let (edges,body) ← ThorFrontDiscovery.edges img e.dir (tail.length+1) tail
  let p ← Frontend.packet u false
  guard (ThorFrontResolve.valid e.raw (ThorFrontResolve.rows p.input))
  return ⟨⟨e,true,u.tags.visibility == some true,edges,body⟩,some p⟩

theorem source {img e f} (ok : build img e = some f) :
    f.header.source = e ∧ f.header.active = f.packet.isSome ∧
    (∀ p, f.packet = some p → ∃ u, Frontend.select img e = some (some u) ∧
      Frontend.packet u false = some p ∧ ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input)) ∧
    Frontend.imports img e = some (f.header.imports.map (fun edge => .package edge.dir .entry)) := by
  simp only [build,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_|u,chosen,next⟩ := ok
  · cases next
    simp [Frontend.imports,chosen]
  simp only at next
  split at next
  · rename_i kw name semi tail tokens
    simp only [Option.bind_eq_some_iff] at next
    obtain ⟨_,check,⟨edges,body⟩,read,p,parsed,_,_,eq⟩ := next
    cases eq
    refine ⟨rfl,rfl,?_,?_⟩
    · intro p' same
      cases same; exact ⟨u,chosen,parsed,Frontend.nodesBeforeChildren parsed⟩
    · have fromFile := (Frontend.original chosen).1
      simp [guard] at check
      simp [Frontend.imports,chosen,Frontend.Unit.dependencies,tokens,fromFile,read,check,guard]
  · contradiction

structure Table where
  files : List File
  catalog : Catalog
  indices : ThorFrontProject.Project

def index (c : Catalog) (items : List File) :=
  items.zipIdx.map fun (f,i) => f.packet.map (ThorFrontProject.index c i)

def register (s : Snapshot) (flags : Flags) : Option Table := do
  let files ← s.image.disk.mapM (build s.image)
  let c ← ThorFrontCatalog.read (files.map File.header) flags
  return ⟨files,c,index c files⟩

theorem fromDisk {driver a x s flags t} (loaded : PartC.execute (Load.loader driver) a x = .done s)
    (ok : register s flags = some t) (f) (member : f ∈ t.files) :
    Load.observed (Physical.effective x) f.header.source ∧
    build s.image f.header.source = some f := by
  simp only [register,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨files,read,c,_,eq⟩ := ok
  cases eq
  obtain ⟨e,mem,built⟩ := (ThorFrontPackage.image read _).mp member
  rw [(source built).1]
  exact ⟨(Load.collected loaded).2.2.2.2.2 e mem,built⟩

def reference (t : Table) (k : Location) : Option Site := do
  let h ← t.catalog.hs[k.1]?
  guard h.active
  let i ← ThorFrontProject.fetch t.indices k.1
  let row ← i.wire[k.2]?
  guard (row.span.1 ≤ row.span.2 ∧ row.span.2 ≤ h.source.raw.length)
  return (Origins.key h.source.dir h.source.name,row.span)

structure Link where
  occurrence : Site
  declaration : Site
  slot : Site
  deriving DecidableEq

def locate (t : Table) (use : Location) : Option Link := do
  let (file,decl,name) ← ThorFrontProject.resolve t.catalog t.indices use
  return ⟨← reference t use,← reference t (file,decl),← reference t (file,name)⟩

theorem namedSlot {t use resolved} (ok : locate t use = some resolved) :
    ∃ f decl name, ThorFrontProject.resolve t.catalog t.indices use = some (f,decl,name) ∧
      reference t use = some resolved.occurrence ∧
      reference t (f,decl) = some resolved.declaration ∧
      reference t (f,name) = some resolved.slot := by
  simp only [locate,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨f,d,n⟩,hit,_,a,_,b,_,c,eq⟩ := ok
  cases eq; exact ⟨f,d,n,hit,a,b,c⟩

-- Existence of a finite derivation, never a user-supplied search limit.
-- Unknown calls or a disagreeing declaration invalidate the relation.
def linked (t : Table) (ns : Nodes) :=
  ∀ k tr, (k,tr) ∈ ns →
    ∃ links, ThorFrontProject.bodyLinks t.indices
      (ThorFrontProject.replay t.catalog t.indices) k.proc = some links ∧
      (∀ off ref, (off,ref) ∈ tr.refs → links.filter (fun x => x.1 == off) = [(off,ref)]) ∧
      (∀ ref ∈ links, ref ∈ tr.refs)

def reachable (t : Table) (w : World) (ns : Nodes) :=
  ThorFrontCatalog.assemble t.catalog = some w ∧
    (∃ n, walk w n (roots w) [] = some ns) ∧ linked t ns

theorem complete {t w ns} (correct : reachable t w ns) :
    (ns.map Prod.fst).Nodup ∧
    (∀ k, k ∈ ns.map Prod.fst ↔ Reached w k) ∧
    walk w (ns.length+1) (roots w) [] = some ns := by
  obtain ⟨_,⟨_,h⟩,_⟩ := correct
  have entire := ThorFrontBodies.exactKeys h
  exact ⟨entire.1,entire.2.2,ThorFrontClosure.tight h⟩

theorem unique {t w ns w' ns'} (one : reachable t w ns) (two : reachable t w' ns') :
    w = w' ∧ ns = ns' := by
  obtain ⟨eq,⟨n,h⟩,_⟩ := one
  obtain ⟨eq',⟨m,g⟩,_⟩ := two
  rw [eq] at eq'
  cases eq'
  have left := ThorFrontClosure.extend h (n+m) (by omega)
  have right := ThorFrontClosure.extend g (n+m) (by omega)
  exact ⟨rfl,Option.some.inj (left.symm.trans right)⟩

end Production.Project
