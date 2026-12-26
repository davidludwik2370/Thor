import ThorOccurrenceChoice

/- B1. One source of indices for both the high level role inventory and
   the body builder. Construction takes no declarations, use lists, guard
   choices, or role links as arguments. Failed reads keep their file slot. -/
namespace ThorOccurrenceProject
open ThorIndexFrontend ThorFrontDiscovery
open ThorFrontCatalog (Catalog)
open ThorFrontResolve (rows links valid)
open ThorFrontFiles (Flags)
open ThorGrammarClosure (Use)
open ThorOccurrenceRoles
open ThorOccurrenceScope (childIds introduces container ancestry)
open ThorOccurrenceChoice (State Trace step)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Node where
  event : Event
  declaration : Bool
  trivia : Bool
  method : Bool
  children : List Nat
  owners : List Nat
  tests : Trace
  state : State
  overlays : List Use
  deriving DecidableEq

def Node.site (x : Node) := x.event.1
def Node.row (x : Node) := x.event.2.1
def Node.uses (x : Node) :=
  (if x.trivia then [Use.syntaxForm .packet "Comment"]
   else if x.method then [Use.syntaxForm .packet "SelectorCall"]
   else x.event.2.2) ++ x.overlays

-- Both grouped comments and selector-call wrappers arrive as Other.
-- Reclassify only on positive evidence from the bytes or child roles.
def documented (src : ThorInput.Bytes) (r : Row) (kids : List Nat) :=
  r.kind == "Other" && r.op == "" && kids.isEmpty && r.span.2 ≤ src.length &&
    let bs := ThorIndexRoute.field src r.span
    (ThorFrontGrammar.trivia r.span.2 bs.length bs).any (fun spans => !spans.isEmpty)

theorem comment {src r kids} (h : documented src r kids) :
    r.kind = "Other" ∧ kids = [] ∧
    ∃ spans, spans ≠ [] ∧ ThorFrontGrammar.TriviaBytes r.span.2
      (ThorIndexRoute.field src r.span) spans := by
  simp [documented] at h
  obtain ⟨⟨⟨⟨k,_⟩,nil⟩,_⟩,a⟩ := h
  refine ⟨k,nil,?_⟩
  cases test : ThorFrontGrammar.trivia r.span.2 (ThorIndexRoute.field src r.span).length
      (ThorIndexRoute.field src r.span) with
  | none => simp [test] at a
  | some xs =>
    exact ⟨xs,by simpa [test] using a,(ThorFrontGrammar.triviaExact (Nat.le_refl _)).mp test⟩

def methodWrapper (w : Wire) (r : Row) (kids : List Nat) : Bool := Id.run do
  if r.kind != "Other" || r.op != "" then return false
  let [s,c] := kids | return false
  let some sel := w[s]? | return false
  let some call := w[c]? | return false
  let copy::_ := childIds w c | return false
  return sel.kind == "Selector" && sel.op == "->" && call.kind == "Call" &&
    r.span == call.span && call.wire.roles.lookup "callee" == some sel.span &&
    w[copy]? == some {sel with parent := some c}


structure File where
  ordinal : Nat
  source : Entry
  config : Flags
  packet : ThorSyntaxPacket.Raw
  dialect : String
  raw : List Event
  nodes : List Node
  features : List Flag
  edits : List (ThorFrontParse.Edit × Use)
  deriving DecidableEq

def afterPackage (e : Entry) (w : Wire) : Option ThorInput.Bytes := do
  let r ← w.head?
  let s ← r.wire.roles.lookup "package"
  return e.raw.drop s.2

def annotate (e : Entry) (cfg : Flags) (w : Wire) (fs : List Flag) (ev : Event) : Node :=
  let i := ev.1.2
  let tests := ThorOccurrenceChoice.trace e.raw w i
  let kids := childIds w i
  ⟨ev,ThorOccurrenceScope.declares w ev.2.1,documented e.raw ev.2.1 kids,
   methodWrapper w ev.2.1 kids,kids,ancestry w i,tests,ThorOccurrenceChoice.select cfg tests,
   (fs.filter (fun x => x.2.1 == some i)).map (·.2.2)⟩

def build (f : Nat) (e : Entry) (cfg : Flags) (p : ThorSyntaxPacket.Raw) : File :=
  let a := p.1.input
  let w := rows a
  let fs := flags a.raw a.features
  ⟨f,e,cfg,p,ThorGrammarProject.language e.name false (afterPackage e w),
   events f a.raw, (events f w).map (annotate e cfg w fs),
   fs,p.1.edits.map (fun x => (x,editUse e.raw x))⟩

def File.decls (x : File) := x.nodes.filter Node.declaration
def File.live (x : File) := x.nodes.filter (fun n => n.state == .enabled)
def File.pending (x : File) := x.nodes.filter fun n =>
  match n.state with
  | .pending _ | .invalid _ => true
  | _ => false
def binderContext (x : File) (n : Node) :=
  n.row.kind != "Assignment" || n.row.op != "in" ||
    n.row.parent.any (fun i => x.nodes[i]?.any (·.row.kind == "TypeSwitch"))

def File.routed (x : File) :=
  x.nodes.all (binderContext x) &&
  x.features.all (fun f => f.2.1.isSome && ThorCompositeSelection.checked f.2.2) &&
  x.edits.all (fun e => ThorCompositeSelection.checked e.2) &&
  x.nodes.all (fun n => n.uses.all ThorCompositeSelection.checked)

theorem positions (f e c p) :
    let a := build f e c p
    let w := rows p.1.input
    a.nodes.map Node.site = (List.range w.length).map (f,·) ∧
    a.nodes.map Node.row = w ∧
    a.raw.map Prod.fst = a.nodes.map Node.site ∧
    a.features.map Prod.fst = p.1.input.features ∧
    a.edits.map Prod.fst = p.1.edits ∧
    a.decls.map Node.event = ThorOccurrenceScope.declarationsAt f w := by
  dsimp only
  have h := faithful f (rows p.1.input)
  have eq := congrArg (List.map Prod.fst)
    (samePositions f p.1.input.raw p.1.input.features)
  simp only [List.map_map,Function.comp_def] at eq
  refine ⟨?_,?_,?_,retained _ _,?_,?_⟩
  · simp only [build,Node.site,List.map_map,Function.comp_def,annotate]; exact h.2
  · simp only [build,Node.row,List.map_map,Function.comp_def,annotate]; exact h.1
  · simp only [build,Node.site,List.map_map,Function.comp_def,annotate]; exact eq.symm
  · simp [build,Function.comp_def]
  · simp only [File.decls,build,List.filter_map,List.map_map,Function.comp_def,
      annotate,ThorOccurrenceScope.declarationsAt]
    exact List.map_id _

theorem enabled {f e c p i r} (h : (rows p.1.input)[i]? = some r) :
    let a := build f e c p
    let w := rows p.1.input
    let x := annotate e c w a.features ((f,i),r,uses r)
    x ∈ a.nodes ∧
    (x ∈ a.live ↔ ∀ t ∈ x.tests, step c t = .enabled) ∧
    (x ∈ a.decls ↔ ThorOccurrenceScope.declares w r = true) ∧
    (∀ j, j ∈ x.children ↔ ThorFrontRoles.Parent w j i) := by
  dsimp only
  have m : annotate e c (rows p.1.input) (build f e c p).features ((f,i),r,uses r)
      ∈ (build f e c p).nodes :=
    List.mem_map.mpr ⟨_,atSite.mpr ⟨h,rfl⟩,rfl⟩
  refine ⟨m,?_,?_,fun _ => ThorOccurrenceScope.children⟩
  · rw [File.live,List.mem_filter,and_iff_right m,beq_iff_eq]
    exact ThorOccurrenceChoice.enabled _ _
  · rw [File.decls,List.mem_filter,and_iff_right m]; rfl

theorem obligations {x : File} (ok : x.routed) {n} (hit : n ∈ x.nodes) :
    ∀ u ∈ n.uses, ThorGrammarClosure.specified u ∧
      ∀ j ∈ ThorGrammarClosure.plan u, j ∈ ThorGrammarTables.judgments ∧ j.2 ≠ [] := by
  have yes := (Bool.and_eq_true_iff.mp ok).2
  exact fun _ hu => ThorCompositeSelection.reviewed
    (List.all_eq_true.mp (List.all_eq_true.mp yes _ hit) _ hu)

inductive Read where
  | inactive
  | unavailable
  | inconsistent (p : ThorSyntaxPacket.Raw)
  | parsed (a : File)
  deriving DecidableEq

def read (f : Nat) (cfg : Flags) (h : Header) : Read := Id.run do
  if !h.active then return .inactive
  let some p := ThorSemanticScope.readFile h.source.name h.source.raw | return .unavailable
  if !valid h.source.raw (rows p.1.input) then return .inconsistent p
  return .parsed (build f h.source cfg p)

def project (c : Catalog) := c.hs.zipIdx.map fun (h,f) => (f,h.source,read f c.flags h)

theorem byFile (c : Catalog) (f : Nat) : (project c)[f]? =
    c.hs[f]?.map (fun h => (f,h.source,read f c.flags h)) := by
  simp [project,List.getElem?_zipIdx,Function.comp_def]

theorem allFiles (c : Catalog) :
    (project c).map (·.2.1) = c.hs.map Header.source ∧
    (project c).length = c.hs.length := by
  exact ⟨List.ext_getElem? (fun i => by simp [byFile,Function.comp_def]), by simp [project]⟩

theorem parsed {c : Catalog} {f : Nat} {h a} (slot : c.hs[f]? = some h)
    (seen : (project c)[f]? = some (f,h.source,.parsed a)) :
    h.active ∧
    ThorFrontParse.forFile h.source.name false h.source.raw = some a.packet.1 ∧
    ThorFrontGrammar.PositionEvidence h.source.raw a.packet.1 a.packet.2 ∧
    valid h.source.raw (rows a.packet.1.input) ∧
    a = build f h.source c.flags a.packet := by
  rw [byFile,slot,Option.map_some] at seen
  have r : read f c.flags h = .parsed a := by simpa using seen
  cases on : h.active with
  | false => simp [read,on] at r
  | true =>
    cases got : ThorSemanticScope.readFile h.source.name h.source.raw with
    | none => simp [read,on,got] at r
    | some pair =>
      cases v : valid h.source.raw (rows pair.1.input) with
      | false => simp [read,on,got,v] at r
      | true =>
        simp [read,on,got,v] at r
        subst a
        simp [ThorSemanticScope.readFile,Option.bind_eq_some_iff] at got
        obtain ⟨p,pr,d,ps,rfl⟩ := got
        exact ⟨rfl,pr,ThorFrontGrammar.positionsExact.mp ps,v,rfl⟩

end ThorOccurrenceProject
