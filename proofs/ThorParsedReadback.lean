import ThorParsedRecipe

/- The target reader takes an on-disk Odin image. It has no manifest,
   provenance marks, source bytes, saved bindings or host history.
   Fresh discovery must consume the entire image. -/
namespace ThorParsedReadback
open ThorFrontDiscovery (Image Header)
open ThorOccurrenceProject (project)
open ThorParsedPublication (physical output Manifest emit)
open ThorParsedRecipe (Plan plan program linked)
open ThorParsedLink (Session session)
open ThorParsedHost (cold)
open ThorParsedInvocation (load)
set_option synthInstance.maxSize 2400
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

-- Only the shared Odin grammar. In particular, source indexing supports
-- negative relative indices. An unchanged runtime index in Odin does
-- not implement this. Accept only direct decimal indices here.
def ordinary (a : ThorOccurrenceProject.File) : Bool :=
  let d := a.packet.2
  let l := ThorFrontResolve.links a.packet.1.input
  a.packet.1.edits.isEmpty && a.packet.1.input.features.isEmpty &&
  d.scopeMarks.isEmpty && d.immutables.isEmpty && d.muts.isEmpty && d.auto.isEmpty &&
  a.nodes.all fun n =>
    n.row.op != "**" && n.row.op != "**=" &&
    (n.row.kind != "Index" || (ThorFrontResolve.edge l n.site.2 "index").any fun j =>
      a.nodes[j]?.any fun k => k.row.kind == "Literal" && k.row.op == "integer")

def accepted : ThorParsedPublication.Slot → Bool
  | (_,e,.inactive) => e.name.endsWith ".odin"
  | (_,e,.parsed a) => e.name.endsWith ".odin" && ordinary a
  | _ => false

def entire (img : Image) (s : Session) : Bool :=
  img.overlay.isEmpty && decide (img.disk.map ThorFrontDiscovery.Entry.key).Nodup &&
  img.disk == s.world.catalog.hs.map Header.source &&
  (project s.world.catalog).all accepted

def decode (img : Image) (root : String) (flags : ThorFrontFiles.Flags) (fuel limit : Nat)
    (o : ThorParsedJobs.Settings) (name : String) := do
  let s ← session false img root flags fuel limit o cold
  guard (entire img s)
  plan s root name

theorem fresh {img root flags fuel limit o name p}
    (ok : decode img root flags fuel limit o name = some p) :
    img.overlay = [] ∧ (img.disk.map ThorFrontDiscovery.Entry.key).Nodup ∧
    ∃ s, session false img root flags fuel limit o cold = some s ∧
      img.disk = s.world.catalog.hs.map Header.source ∧
      (∀ x ∈ project s.world.catalog, accepted x) ∧ plan s root name = some p ∧
      program p = load false img root flags fuel limit o cold name := by
  simp only [decode,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨s,t,⟨⟩,g,h⟩ := ok
  have pass : entire img s := by simpa [guard] using g
  clear g
  have g := pass
  simp [entire] at g
  refine ⟨g.1.1.1,g.1.1.2,s,t,g.1.2,fun ⟨a,b,c⟩ => g.2 a b c,h,?_⟩
  have yes := ThorParsedRecipe.assembly s root name
  rw [h] at yes
  simp only [load,t]
  exact yes

-- Finite structural test. No execution, sample values, or equality
-- assumption over functions is involved.
def align (s : Session) (img root flags fuel limit o name) (m : Manifest) :=
  match plan s root name, decode (physical img m.2) root flags fuel limit o name with
  | some p, some q => decide (p = q)
  | _,_ => false

theorem aligned {s img root flags fuel limit o name m}
    (yes : align s img root flags fuel limit o name m) :
    ∃ p, plan s root name = some p ∧ decode (physical img m.2) root flags fuel limit o name = some p ∧
      linked s root name = program p ∧
      linked s root name = load false (physical img m.2) root flags fuel limit o cold name := by
  unfold align at yes
  split at yes
  · next p q a b =>
    have e : p = q := of_decide_eq_true yes
    subst q
    have h := ThorParsedRecipe.assembly s root name
    rw [a] at h
    obtain ⟨_,_,_,_,_,_,_,t⟩ := fresh b
    exact ⟨p,a,b,h.symm,h.symm.trans t⟩
  · contradiction

def execute (img root flags fuel limit o name rt lib w) :=
  (decode img root flags fuel limit o name >>= program).map fun (ds,c) =>
    ThorInvokeHistory.run (ThorHelperProgram.target rt lib) lib
      (ThorInvokeProgram.compile ThorHelperProgram.emit ds) (ThorInvokeProgram.prepare c) [] w

theorem execution {s img root flags fuel limit o name m}
    (ok : align s img root flags fuel limit o name m) (rt lib w) :
    execute (physical img m.2) root flags fuel limit o name rt lib w =
      (linked s root name).map (fun (ds,c) =>
        ThorInvokeHistory.observe (ThorHelperProgram.source rt lib) lib ds c [] w) := by
  obtain ⟨p,_,b,h,_⟩ := aligned ok
  simp only [execute,b,h,ThorInvokeHistory.histories (ThorHelperProgram.supported rt lib)]
  rfl

end ThorParsedReadback
