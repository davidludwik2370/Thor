import ThorParsedTransfer
import ThorParsedSurface

/- Mandatory checks are collected independently of type-graph success.
   An unsupported construct, including an unresolved selection, must
   neither authorize a build nor hide a definitive error later on. -/
namespace ThorParsedReview
open ThorParsedChecks
open ThorParsedPermission
open ThorSemanticSites
open ThorSemanticProgram (Phase Diagnostic Verdict selected marked controlling implementation)
open ThorFrontProject (resolve Project)
open ThorFrontCatalog (Catalog)
open ThorOccurrenceProject (Node)
open ThorOccurrenceChoice (State)
set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

def lift (f : Nat) : Option Verdict → Decision
  | none => .unknown
  | some (.error (phase,e)) => .reject (phase,issue f e)
  | some (.ok ()) => .allow

def reference (c : Catalog) (p : Project) (f : Nat) (u : File) (i : Nat) : List Decision := Id.run do
  if !(["Ident","Selector"].contains (kind u i)) then return []
  let some (j,d,x) := resolve c p (f,i) | return []
  if (j,x) == (f,i) then return []
  let some v := sheet c p j | return [.unknown]
  if !marked v d then return []
  let some stmt := controlling u i | return [.unknown]
  return [((ThorParsedTransfer.transfer c p f u stmt).getD .unknown)]

def fnAt (u : File) (i : Nat) :=
  kind u i == "Procedure" && (bytesAt u i).take 2 == ThorInput.word "fn"

def row (c : Catalog) (p : Project) (f : Nat) (u : File) (i : Nat) : List Decision :=
  (if kind u i == "Assignment" then destinations c p f u i ++ replaceAt f u i else []) ++
  (if kind u i == "Declaration" then aliases f u i else []) ++
  (if fnAt u i then [lift f (selected u (.pureBody i))] else []) ++
  (if marked u i then [lift f (implementation u i)] else []) ++
  reference c p f u i

def enabled (s : State) (ds : Unit → List Decision) : List Decision :=
  match s with
  | .enabled => ds ()
  | .disabled _ => []
  | _ => [.unknown]

def obligations (c p f) (u : File) (n : Node) :=
  enabled n.state fun _ => row c p f u n.site.2

def file (c : Catalog) (p : Project) (slot : ThorParsedIndex.Unit) : List Decision :=
  match slot.2.2 with
  | .parsed a => a.nodes.flatMap (obligations c p slot.1 (view c p slot.1 a))
  | .inactive => []
  | _ => [.unknown]

def checks (c : Catalog) (p : Project) :=
  (ThorOccurrenceProject.project c).flatMap (file c p)

def problem : Decision → Option Diagnostic
  | .reject d => some d
  | _ => none

def decideAll (ds : List Decision) : Decision :=
  match ds.findSome? problem with
  | some d => .reject d
  | none => if ds.contains .unknown then .unknown else .allow

theorem noErrors (ds : List Decision) : ds.findSome? problem = none ↔
    ∀ d, .reject d ∉ ds := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.findSome?_cons,problem,ih,List.mem_cons] <;> simp
    grind

theorem complete (ds) : decideAll ds = .allow ↔ ∀ x ∈ ds, x = .allow := by
  unfold decideAll
  cases h : ds.findSome? problem with
  | some d =>
    constructor
    · intro a; cases a
    · intro good
      have z := (noErrors ds).mpr fun d mem => by cases good _ mem
      simp [h] at z
  | none =>
    have z := (noErrors ds).mp h
    simp only [List.contains_iff_mem]
    constructor
    · intro a x mem
      split at a
      · cases a
      · cases x with
        | allow => rfl
        | reject d => exact (z d mem).elim
        | unknown => contradiction
    · intro good
      split
      · rename_i bad; cases good _ bad
      · rfl

theorem mandatory {d ds} (hit : .reject d ∈ ds) :
    ∃ e, decideAll ds = .reject e := by
  have ne : List.findSome? problem ds ≠ none := fun h => (noErrors ds).mp h d hit
  cases found : ds.findSome? problem with
  | none => contradiction
  | some e => exact ⟨e,by simp [decideAll,found]⟩

theorem every {c p f src a n x}
    (fileAt : (f,src,.parsed a) ∈ ThorOccurrenceProject.project c)
    (node : n ∈ a.nodes) (on : n.state = .enabled)
    (need : x ∈ row c p f (view c p f a) n.site.2) :
    x ∈ checks c p := by
  apply List.mem_flatMap.mpr
  refine ⟨_,fileAt,?_⟩
  simp only [file]
  exact List.mem_flatMap.mpr ⟨n,node,by simpa [obligations,on,enabled] using need⟩

def check (c : Catalog) : Decision :=
  match ThorParsedIndex.files c with
  | none => .unknown
  | some fs => decideAll (checks c (ThorSemanticScope.project fs))

def discover (img : ThorFrontDiscovery.Image) (root : String) (flags : ThorFrontFiles.Flags) := do
  guard (ThorFrontDiscovery.valid img)
  let dirs ← ThorFrontGraph.packages img root
  let hs ← ThorFrontGraph.headers img dirs
  ThorParsedSurface.catalog hs flags

def report (img root flags) := (discover img root flags).map check

theorem agreement {img root flags fuel limit w fs es}
    (ok : ThorParsedTargets.derive img root flags fuel limit = some (w,fs,es)) :
    report img root flags = some (decideAll (checks w.catalog (ThorSemanticScope.project fs))) := by
  obtain ⟨infer,read,_⟩ := ThorParsedGraph.inputs (ThorParsedTargets.derived.mp ok).1
  obtain ⟨comp,_⟩ := ThorSemanticCalls.inputs infer
  simp only [ThorFrontClosure.compute,Bind.bind,Option.bind_eq_some_iff] at comp
  obtain ⟨_,g,dirs,pkg,hs,headers,c,r,w',build,_,_,eq⟩ := comp
  cases eq
  have same : w.catalog = c := by
    simp only [ThorFrontCatalog.assemble,Bind.bind,Option.bind_eq_some_iff] at build
    grind
  simp [report,discover,g,pkg,headers,ThorParsedSurface.unchanged r,check,← same,read]
end ThorParsedReview
