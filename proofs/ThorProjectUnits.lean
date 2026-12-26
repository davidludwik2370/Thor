import ThorProjectChoice
import ThorProjectGraph
import ThorElabCall

/- Snapshot rows carry file identities and positions, never a caller
   supplied binding table. Keep failures attached to the source file
   until dependency discovery decides whether it matters. -/
namespace ThorProjectUnits
open ThorProjectConfig ThorProjectChoice ThorProjectPaths
open ThorLocalTyping (Meaning Site)
set_option maxHeartbeats 2000000

inductive Privacy where
  | world | packageOnly | fileOnly
  deriving DecidableEq

structure Decl where
  name : String
  pos : Nat
  meaning : Meaning
  templates : List ThorElabRank.Template := []
  privacy : Option Privacy := none
  deriving DecidableEq

structure File where
  id : Nat
  dir : Dir
  packageName : String
  header : Header := {}
  privacy : Privacy := .world
  imports : List Import := []
  items : Tree Decl := .rows []
  deriving DecidableEq

structure Entry where
  decl : Decl
  file : Nat
  protection : Privacy
  deriving DecidableEq

def Entry.site (x : Entry) : Site := (⟨x.file,0⟩,x.decl.pos)
def Entry.name (x : Entry) := x.decl.name
def Entry.visible (x : Entry) := x.protection == .world
def Entry.shared (x : Entry) := x.protection != .fileOnly

def bindDecl (f : File) (d : Decl) : Entry :=
  ⟨d,f.id,d.privacy.getD f.privacy⟩

structure Packet where
  id : Nat
  dir : Dir
  packageName : String
  imports : List Edge
  active : List Entry
  possible : List Entry
  valid : Bool
  deriving DecidableEq

def pack (f : File) (im : Option (List Edge)) (ds : Option (List Decl))
    (ps : List Decl) : Packet :=
  ⟨f.id,f.dir,f.packageName,im.getD [],(ds.getD []).map (bindDecl f),
   ps.map (bindDecl f),im.isSome && ds.isSome⟩

def source (c r) (f : File) := pack f (f.imports.mapM (direct r f.dir))
  (chosen c f.items) (potential f.items)

def compileFile (c r) (f : File) := pack f (f.imports.mapM (qualify r f.dir))
  (scan c (flatten f.items)) ((flatten f.items).flatMap Prod.snd)

theorem file (c r f) : compileFile c r f = source c r f := by
  simp only [compileFile,source,destination,branches,reservations]

def read (c r) (fs : List File) :=
  (fs.filter (fun f => select c f.header)).map (source c r)

def load (c r) (fs : List File) :=
  fs.filterMap fun f => if select c f.header then some (compileFile c r f) else none

theorem snapshot (c r) : load c r = read c r := by
  funext fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold load read at *
    simp only [file] at ih
    cases h : select c f.header <;> simp only [List.filterMap_cons,List.filter_cons,h,file] <;>
      simp [ih]

theorem included (c r fs u) :
    u ∈ load c r fs ↔ ∃ f ∈ fs, Enabled c f.header ∧ source c r f = u := by
  simp [snapshot,read,selection,and_assoc]

theorem valid_file {c r f} (ok : (compileFile c r f).valid) :
    ∃ es ds, f.imports.mapM (direct r f.dir) = some es ∧
      chosen c f.items = some ds ∧
      (compileFile c r f).imports = es ∧
      (compileFile c r f).active = ds.map (bindDecl f) := by
  simp only [file,source,pack] at *
  cases h : f.imports.mapM (direct r f.dir) <;> cases k : chosen c f.items <;>
    simp [h,k] at ok ⊢

def members (ps : List Packet) (d : Dir) := ps.filter fun u => u.dir == d

def graph (ps : List Packet) : ThorProjectGraph.Graph :=
  ps.map fun u => (u.dir,u.imports.map Edge.dest)

theorem dependency (ps d e) :
    e ∈ ThorProjectGraph.next (graph ps) d ↔
      ∃ p ∈ members ps d, ∃ i ∈ p.imports, i.dest = e := by
  simp [graph,ThorProjectGraph.next,members,List.flatMap_map,and_assoc]


theorem accounted {c r fs p} (hp : p ∈ load c r fs) :
    p.active ⊆ p.possible := by
  obtain ⟨f,_,_,rfl⟩ := (included ..).mp hp
  simp only [source,pack]
  cases h : chosen c f.items with
  | none => simp
  | some xs =>
    intro d m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨x,potential_member h hx,rfl⟩

end ThorProjectUnits
