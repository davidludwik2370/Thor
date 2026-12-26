import P3Project
import P3Origins
import P3Syntax

/- The walk contains the effective disk entries actually fetched, in
   their logical order. Overlays for unrelated open files are available
   to the walk but are not additional roots. Account for every active
   entry. An incomplete independent parse leaves this obligation open. -/
namespace Production.Inventory
open PartC
open ThorFrontDiscovery (Entry)
open ThorFrontParse (Packet)
open ThorFrontResolve (valid rows)
set_option autoImplicit false

def active (s : Snapshot) (e : Entry) :=
  choose (ThorC1ScanBoundary.Physical.config s.image) s.image.testing e

def selected (s : Snapshot) := s.image.disk.filter fun e => active s e == some true

structure Packets (s : Snapshot) (t : Typed) : Prop where
  snapshot : t.snapshot = s
  classified : ∀ e ∈ s.image.disk, ∃ enabled, active s e = some enabled
  order : t.packets.map Prod.fst = selected s
  unique : (t.packets.map (fun pair => pair.1.key)).Nodup
  checked : ∀ e packet, (e,packet) ∈ t.packets → valid e.raw (rows packet.input)
  parsed : Syntax.trees s.image s.image.disk = some t.packets

variable {s : Snapshot} {t : Typed} {e : Entry} {p : Packet}

theorem present (ok : Packets s t) (file : e ∈ s.image.disk) (on : active s e = some true) :
    ∃ packet, (e,packet) ∈ t.packets := by
  have h : e ∈ selected s := List.mem_filter.mpr ⟨file,beq_iff_eq.mpr on⟩
  rw [← ok.order] at h
  obtain ⟨⟨_,packet⟩,hit,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨packet,hit⟩

theorem needed (ok : Packets s t) (hit : (e,p) ∈ t.packets) :
    e ∈ s.image.disk ∧ active s e = some true := by
  have h : e ∈ t.packets.map Prod.fst := List.mem_map_of_mem hit
  rw [ok.order] at h
  exact ⟨(List.mem_filter.mp h).1,beq_iff_eq.mp (List.mem_filter.mp h).2⟩

theorem uniqueKey (ok : Packets s t) {f q} (one : (e,p) ∈ t.packets)
    (two : (f,q) ∈ t.packets) (key : e.key = f.key) : e = f ∧ p = q := by
  have nd := ok.unique
  generalize t.packets = ps at nd one two
  induction ps with
  | nil => contradiction
  | cons head rest ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp one with rfl|here <;>
      rcases List.mem_cons.mp two with eq|there
    · exact Prod.mk.inj eq.symm
    · exact (nd.1 (List.mem_map.mpr ⟨_,there,key.symm⟩)).elim
    · subst head
      exact (nd.1 (List.mem_map.mpr ⟨_,here,key⟩)).elim
    · exact ih nd.2 here there

theorem parsedFile (ok : Packets s t) (hit : (e,p) ∈ t.packets) :
    ∃ u, Frontend.select s.image e = some (some u) ∧ Frontend.packet u false = some p :=
  (Syntax.atFile ((Syntax.members ok.parsed _).mp hit).2).2

theorem sameParser (ok : Packets s t) (hit : (e,p) ∈ t.packets)
    {f q} (chosen : Frontend.select s.image e = some (some f))
    (parsed : Frontend.packet f false = some q) : p = q := by
  obtain ⟨u,read,identified⟩ := parsedFile ok hit
  rw [chosen] at read
  cases read
  exact Option.some.inj (identified.symm.trans parsed)

theorem fromSource {d a x} (loaded : execute (Load.loader d) a x = .done s)
    (ok : Packets s t) (hit : (e,p) ∈ t.packets) :
    Load.observed (Physical.effective x) e ∧
    ThorFrontRoles.Ordered (rows p.input) ∧
    ∃ u, Frontend.select s.image e = some (some u) ∧ Located e.raw 0 u.prologue := by
  obtain ⟨u,read,_⟩ := parsedFile ok hit
  exact ⟨(Load.collected loaded).2.2.2.2.2 e (needed ok hit).1,
    ThorFrontResolve.ordered (ok.checked e p hit),u,read,(Frontend.original read).2.2.1⟩

theorem sourceProject {d a x} (loaded : execute (Load.loader d) a x = .done s)
    (ok : Packets s t) : Syntax.Project a.platform x t.packets := by
  obtain ⟨q,settings,trace,⟨start,walked,_⟩,ended,_,rfl⟩ := (Load.collected loaded).1
  obtain ⟨src,prepared,root,_,flags,collections,_⟩ := Load.sameEntry start
  obtain ⟨input,_,cmd,_⟩ := Load.configured start
  have parsed : Argv.parse x.argv = some src.command := (Origins.prepared prepared).1
  have same : q.session.job.action = src.command.action := by
    have named := Option.some.inj (cmd.symm.trans (Argv.action parsed))
    generalize q.session.job.action = left at *
    generalize src.command.action = right at *
    cases left <;> cases right <;> first | rfl | contradiction
  have cfg : Syntax.config a.platform x src = some q.session.config := by
    unfold Syntax.config
    rw [← same,← flags,← collections]
    simp only [Load.readOptions,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at start
    obtain ⟨⟨_,_⟩,_,req,requested,img,config,session⟩ := start
    rw [← session]
    have policy := Load.selected requested
    rw [← policy.2.1,← policy.2.2.1]
    exact config
  have lib : q.session.library = Imports.library a.platform q.session.root := by
    simp only [Load.readOptions,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at start
    obtain ⟨⟨_,_⟩,_,_,_,_,_,session⟩ := start
    rw [← session]
  rw [input,lib,root] at walked
  exact ⟨src,q.session.config,q.walk,prepared,cfg,walked,ended,ok.parsed⟩

theorem noOmission (file : e ∈ s.image.disk) (on : active s e = some true)
    (lost : ∀ packet, (e,packet) ∉ t.packets) : ¬Packets s t := by
  intro ok
  obtain ⟨packet,hit⟩ := present ok file on
  exact lost packet hit

theorem noGhost (hit : (e,p) ∈ t.packets) (off : active s e ≠ some true) :
    ¬Packets s t := fun ok => off (needed ok hit).2

theorem notReached (hit : (e,p) ∈ t.packets) (unused : e ∉ s.image.disk) :
    ¬Packets s t := fun ok => unused (needed ok hit).1

-- Having a well-spelled tree is insufficient if the independent reader
-- never saw its source. Do not permit an SDK fallback for project bytes.
def InReading (files : Tree) (checked : Typed) :=
  ∀ e p, (e,p) ∈ checked.packets → files.lookup (Origins.key e.dir e.name) = some e.raw

theorem mustRead {source platform input} (packets : Packets s t)
    (read : InReading (Origins.originals source platform input) t)
    (file : e ∈ s.image.disk) (on : active s e = some true) :
    ∃ response events dir name,
      Origins.observe source platform input = some (response,events) ∧
      Origins.key dir name = Origins.key e.dir e.name ∧
      (ThorShipReads.Query.file dir name,ThorShipReads.Value.data e.raw) ∈ events ∧
      Physical.effective input (.file dir name) = some (.data e.raw) := by
  obtain ⟨p,mem⟩ := present packets file on
  have original := read e p mem
  unfold Origins.originals at original
  cases obs : Origins.observe source platform input with
  | none => rw [obs] at original; contradiction
  | some pair =>
    obtain ⟨response,log⟩ := pair
    rw [obs] at original
    obtain ⟨dir,name,eq,entry⟩ := Origins.contains (Origins.resolves original)
    have ok := ThorShipReads.observed.mp (Origins.validLog obs)
    exact ⟨response,log,dir,name,rfl,eq,entry,ok _ _ entry⟩

theorem noStale {files} (member : (e,p) ∈ t.packets)
    (diff : List.lookup (Origins.key e.dir e.name) files ≠ some e.raw) :
    ¬InReading files t := fun h => diff (h e p member)

theorem noConflictingBodies {files other q} (read : InReading files t)
    (first : (e,p) ∈ t.packets) (second : (other,q) ∈ t.packets)
    (same : Origins.key e.dir e.name = Origins.key other.dir other.name) :
    e.raw = other.raw := by
  have seen := read _ _ first
  rw [same,read _ _ second] at seen
  exact Option.some.inj seen.symm

-- Only an exact slice may use the direct origin policy. Same-sized
-- substitutions must carry a rewritten origin.
def Copied (files : Tree) (piece : Piece) :=
  piece.path = .direct → ∃ raw, files.lookup piece.origin.1 = some raw ∧
    piece.origin.2.1 ≤ piece.origin.2.2 ∧ piece.origin.2.2 ≤ raw.length ∧
    piece.raw = (raw.drop piece.origin.2.1).take (piece.origin.2.2 - piece.origin.2.1)

theorem width {files piece} (ok : Copied files piece) (exactCopy : piece.path = .direct) :
    piece.raw.length = piece.origin.2.2 - piece.origin.2.1 := by
  obtain ⟨_,_,_,_,eq⟩ := ok exactCopy
  rw [eq,List.length_take,List.length_drop]; omega

private def copy : Piece := ⟨.direct,"out",(0,1),("source",1,2),none,[66]⟩
example : Copied [("source",[65,66])] copy := fun _ => ⟨_,rfl,by decide,by decide,rfl⟩
example : ¬Copied [("source",[65,67])] copy := by
  intro ok
  obtain ⟨_,eq,_,_,bad⟩ := ok rfl
  cases eq
  contradiction

end Production.Inventory
