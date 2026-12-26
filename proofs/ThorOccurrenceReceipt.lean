import ThorOccurrenceProject

/- B1. Recovering an entire file also reconstructs the inputs of the
   resolver. The ledger is independent of how many names are accessible,
   which procedures are later called, and whether a file can be lowered. -/
namespace ThorOccurrenceReceipt
open ThorOccurrenceProject
open ThorIndexFrontend
open ThorFrontCatalog (Catalog)
open ThorFrontResolve (rows)
open ThorGrammarClosure (Use plan specified)
open ThorOccurrenceRoles (Site)
open ThorOccurrenceChoice (State Trace)
open ThorSemanticScope (load cold)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Record := Site × (Nat × Nat) × Trace × State × Use × ThorGrammarTables.Sheet
def records (n : Node) : List Record :=
  n.uses.map fun u => (n.site,n.row.span,n.tests,n.state,u,plan u)

def active (x : Record) := x.2.2.2.1 == .enabled

theorem onlyLive (a : File) :
    (a.nodes.flatMap records).filter active = a.live.flatMap records := by
  unfold File.live
  induction a.nodes with
  | nil => rfl
  | cons n ns ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
    have h : (records n).filter active = if n.state == .enabled then records n else [] := by
      unfold records
      induction n.uses with
      | nil => simp
      | cons u us ih =>
        simp only [List.map_cons,List.filter_cons,active,ih]
        split <;> rfl
    rw [h]
    split <;> simp

-- Every individual use can be recovered at its own index, even when
-- the spelling, location, and use occur more than once.
theorem recover (n : Node) (i : Nat) :
    (records n)[i]? = n.uses[i]?.map
      (fun u => (n.site,n.row.span,n.tests,n.state,u,plan u)) := by
  simp [records]

theorem admitted {a : File} (ok : a.routed) {x} (hit : x ∈ a.nodes.flatMap records) :
    let u := x.2.2.2.2.1
    specified u ∧ x.2.2.2.2.2 = plan u ∧ plan u ≠ [] ∧
      ∀ p ∈ plan u, p ∈ ThorGrammarTables.judgments ∧ p.2 ≠ [] := by
  obtain ⟨n,m,k⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,q,rfl⟩ := List.mem_map.mp k
  have hu := (obligations ok m u q).1
  exact ⟨hu,rfl,(ThorGrammarClosure.complete _).mp hu⟩

def proc (r : Row) := r.kind == "Procedure" || r.kind == "ComprehensionBody"
def home (a : File) (n : Node) :=
  if proc n.row then some n.site.2 else
    n.owners.find? fun j => a.nodes[j]?.any (fun t => proc t.row)

-- Deliberately retain the top-level bucket. Moving to the first
-- procedure in a file would lose initializers and dormant alternatives.
def sectionOf (a : File) (k : Option Nat) :=
  a.nodes.filter fun n => home a n == k

theorem uniqueHome {a n} (h : n ∈ a.nodes) :
    ∃ k, n ∈ sectionOf a k ∧ ∀ j, n ∈ sectionOf a j → j = k := by
  simp [sectionOf,h]

def contexts (a : File) := a.nodes.filter fun n => proc n.row

-- The remaining inputs to a composite declaration are the typed
-- specialization, stage and executable procedure, never the use list.
-- The composite API supplies the ordinary Procedure header itself.
def procedureUses (a : File) (i : Nat) :=
  (sectionOf a (some i)).flatMap fun n =>
    if n.site.2 == i && n.row.kind == "Procedure" then n.uses.drop 1 else n.uses

def attach {n : Nat} (a : File) (i : Nat) (k : ThorTyped.Key)
    (jobs : ThorCompositeSelection.Demand)
    (make : ThorCompositeSelection.Values → ThorInvokeProgram.Procedure (ThorCompositeMachine.Inputs n)) :
    ThorCompositeSelection.Row n :=
  (a.source.name,a.dialect,⟨k,i,procedureUses a i,jobs,make⟩)

theorem annotation {n : Nat} (a i k jobs make) :
    ThorCompositeSelection.annotations (attach (n := n) a i k jobs make) =
      [.contextual "policy/language" a.dialect,.syntaxForm .packet "Procedure"] ++
      procedureUses a i := rfl

theorem indexed {c : Catalog} {f : Nat} {h a} (slot : c.hs[f]? = some h)
    (seen : (project c)[f]? = some (f,h.source,.parsed a)) :
    ThorSemanticScope.loadFile cold c f h =
      some (some (ThorFrontProject.index c f a.packet.1,a.packet.2)) ∧
    a.nodes.map Node.row = (ThorFrontProject.index c f a.packet.1).wire ∧
    a.nodes.map Node.site = (List.range (rows a.packet.1.input).length).map (f,·) ∧
    a.decls.map Node.event = ThorOccurrenceScope.declarationsAt f (rows a.packet.1.input) := by
  obtain ⟨on,pr,ps,v,eq⟩ := parsed slot seen
  have det := ThorFrontGrammar.positionsExact.mpr ps
  have rd : ThorSemanticScope.readFile h.source.name h.source.raw = some a.packet := by
    simp [ThorSemanticScope.readFile,pr,det]
  have b := positions f h.source c.flags a.packet
  refine ⟨?_,?_,?_,?_⟩
  · simp [ThorSemanticScope.loadFile,cold,on,rd,ThorSyntaxPacket.assemble,v,guard,
      ThorSemanticScope.restore,ThorFrontProject.index]
  · exact (congrArg (fun z => z.nodes.map Node.row) eq).trans b.2.1
  · exact (congrArg (fun z => z.nodes.map Node.site) eq).trans b.1
  · exact (congrArg (fun z => z.decls.map Node.event) eq).trans b.2.2.2.2.2

theorem occurrence {c : Catalog} {f i : Nat} {h a r} (slot : c.hs[f]? = some h)
    (seen : (project c)[f]? = some (f,h.source,.parsed a))
    (atRow : (rows a.packet.1.input)[i]? = some r) :
    let w := rows a.packet.1.input
    ∃ n ∈ a.nodes, n.site = (f,i) ∧ n.row = r ∧
      (n ∈ a.live ↔ ∀ t ∈ n.tests, ThorOccurrenceChoice.step c.flags t = .enabled) ∧
      (n ∈ a.decls ↔ ThorOccurrenceScope.declares w r = true) ∧
      (∀ j, j ∈ n.children ↔ ThorFrontRoles.Parent w j i) ∧
      (∀ j, j ∈ n.owners ↔ ThorFrontRoles.Below w j i ∧
        ∃ b, w[j]? = some b ∧ ThorOccurrenceScope.declares w b) ∧
      (n.tests.map (fun t => t.1.1)).Nodup ∧
      (∀ j, (∃ t ∈ n.tests, t.1.1 = j) ↔ ThorFrontRoles.Below w j i) := by
  obtain ⟨_,_,_,v,eq⟩ := parsed slot seen
  have order := ThorFrontResolve.ordered v
  have hi := (List.getElem?_eq_some_iff.mp atRow).choose
  obtain ⟨m,l,d,k⟩ := enabled (f := f) (e := h.source) (c := c.flags) atRow
  obtain ⟨u,b⟩ := ThorOccurrenceChoice.exactly order hi
  generalize a.packet = p at *
  subst a
  refine ⟨_,m,rfl,rfl,l,d,k,ThorOccurrenceScope.containers order hi,?_,?_⟩
  · simp only [annotate,ThorOccurrenceChoice.trace,List.map_map,Function.comp_def]; exact u
  · intro j
    simp only [annotate,ThorOccurrenceChoice.trace,List.mem_map]
    rw [← b]
    grind

end ThorOccurrenceReceipt
