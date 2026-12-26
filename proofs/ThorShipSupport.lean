import ThorShipRecords
import ThorShipPublish

namespace ThorShipSupport
open ThorShipPublish (emit image names path Tree)
open ThorShipInput (Job directory support)
open ThorShipStore (Key fetch fresh)
open ThorShipReads (run chain)
open ThorFrontDiscovery (Entry)
open ThorInput (Bytes)
open ThorIndexPublish (publish)

-- A file link and an ordinary copy expose the same bytes in a stable
-- snapshot. Only Odin in the tab-policy view receives a leading directive.
def tabs := ThorPrintSyntax.bytes "#+vet !tabs\n"
def shift (policy : Bool) (name : String) : Bytes :=
  if policy && name.endsWith ".odin" then tabs else []

def view (root : String) (policy : Bool) (xs : List Entry) : Tree :=
  xs.map fun e => (path root e.name,shift policy e.name ++ e.raw)

def supportFiles (root : String) (policy : Bool) (dir : String) : Job Tree :=
  ThorShipReads.bind (directory support dir) fun xs => .done (view root policy xs)

theorem contents {k es i w dir target policy tree}
    (built : fetch (fun _ => supportFiles target policy dir) es i k w = some tree) :
    ∃ d ns, w (.binding dir) = some (.resolved d) ∧ w (.listing d) = some (.members ns) ∧
      ∀ p b, (p,b) ∈ tree ↔ ∃ name raw, name ∈ ns ∧ support name = true ∧
        w (.file d name) = some (.data raw) ∧
        p = path target name ∧ b = shift policy name ++ raw := by
  rw [fresh] at built
  simp only [supportFiles,chain,run,Option.bind_eq_some_iff,Option.some.injEq] at built
  obtain ⟨xs,got,rfl⟩ := built
  obtain ⟨d,ns,hd,hn,members⟩ := ThorShipInput.listing got
  refine ⟨d,ns,hd,hn,fun p b => ?_⟩
  rw [view,List.mem_map]
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨eq,mem,valid,file⟩ := (members e).mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨e.name,e.raw,mem,valid,file,rfl,rfl⟩
  · rintro ⟨n,raw,mem,ok,file,rfl,rfl⟩
    exact ⟨⟨d,n,raw⟩,(members _).mpr ⟨rfl,mem,ok,file⟩,rfl⟩

-- Check the physical entry against the bytes selected by the cached
-- read, including every byte following the optional offset.
theorem materialized {k es i w dir target policy tree origin fs}
    (built : fetch (fun _ => supportFiles target policy dir) es i k w = some tree)
    (nd : (names (emit origin fs ++ tree)).Nodup) (disk) :
    ∃ d ns, w (.binding dir) = some (.resolved d) ∧ w (.listing d) = some (.members ns) ∧
      ∀ name ∈ ns, support name = true → ∀ raw, w (.file d name) = some (.data raw) →
      ∃ bytes, (publish disk (image (emit origin fs ++ tree))).files (path target name) =
        some bytes ∧ bytes.drop (shift policy name).length = raw := by
  obtain ⟨d,ns,hd,hn,h⟩ := contents built
  refine ⟨d,ns,hd,hn,fun n mem ok raw found => ?_⟩
  have row := (h _ _).mpr ⟨n,raw,mem,ok,found,rfl,rfl⟩
  exact ⟨_,ThorShipPublish.auxiliary nd row,by simp⟩

-- Discovery order is not execution order. An admissible package
-- schedule must list exactly the reached packages and put all direct
-- dependencies strictly before their importers.
def schedule (edges : ThorFrontWalk.Edges) (found order : List String) :=
  decide order.Nodup && found.all order.contains && order.all fun p =>
    found.contains p && (edges p).any (fun ds =>
      ds.all fun q => decide (order.idxOf q < order.idxOf p))

theorem initialization {req dirs es i k w img root fuel found order}
    (built : fetch (ThorShipRecords.source req dirs) es i k w = some img)
    (walk : ThorFrontWalk.discover (ThorFrontDiscovery.graph img) root fuel = some found)
    (checked : schedule (ThorFrontDiscovery.graph img) found order = true) :
    run w (ThorShipInput.snapshot (req k) (dirs k)) = some img ∧ order.Nodup ∧
    (∀ p, p ∈ order ↔ ThorFrontWalk.Reached (ThorFrontDiscovery.graph img) root p) ∧
    (∀ p ∈ order, ∃ ds, ThorFrontDiscovery.graph img p = some ds ∧
      ∀ q ∈ ds, q ∈ order ∧ order.idxOf q < order.idxOf p) := by
  have snap := ThorShipRecords.restored built
  obtain ⟨_,all,_⟩ := ThorShipInput.closure snap walk
  simp only [schedule,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,Option.any_eq_true] at checked
  obtain ⟨⟨nd,covers⟩,deps⟩ := checked
  refine ⟨snap,nd,fun p => (Iff.intro (fun h => (deps p h).1) (covers p)).trans (all p),?_⟩
  intro p hp
  obtain ⟨mem,ds,eq,prec⟩ := deps p hp
  exact ⟨ds,eq,fun q h => ⟨covers q ((all q).mpr
    (.follow ((all p).mp mem) eq h)),prec q h⟩⟩

end ThorShipSupport
