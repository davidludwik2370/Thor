import ThorParsedIndex
import ThorShipInput

/- C1. The native reader has more observable columns than the old
   unified report. Recover the scanner stream and position columns from
   the *same* files as the resolver, including holes for inactive files. -/
namespace ThorC1Files
open ThorInput (Bytes Tokens)
open ThorFrontBytes (Spelled)
open ThorFrontParse
open ThorFrontCatalog (Catalog)
open ThorFrontDiscovery (Header)
open ThorFrontProject (index shape)
open ThorOccurrenceProject (Node)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def start (src : Bytes) := fileStart src

-- Token positions remain absolute. Comments and the build preamble have
-- separate representations. Semicolon insertion precedes continuations.
def scan (src : Bytes) :=
  (ThorFrontLex.scan (src.drop (start src)) (start src)).map ThorFrontParse.join

def fromTokens (raw : Bytes) (ts : Tokens) : Option Packet := do
  let kw::pkg::semi::body := continuations raw ts | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  let ds ← decls body.length body
  return exportTree raw (fileTree raw (start raw) kw pkg ds)

def routeTokens (name : String) (raw : Bytes) (ts : Tokens) : Option Packet := do
  let p ← fromTokens raw ts
  if thorMode name false then return p
  guard (common p)
  return {p with separators := []}

theorem splitReader (raw) :
    derive raw = (do
      guard (raw.all (fun c => c < 256))
      guard (start raw ≤ raw.length)
      let ts ← scan raw
      fromTokens raw ts) := by
  simp only [derive,start,scan,fromTokens,bind,Option.bind_map,Function.comp_def]
  rfl


-- The scan is related to the relational grammar in both directions.
-- A parser match alone cannot justify an alternative tokenization.
open ThorFrontGrammar in
def Grammar (raw : Bytes) (ts : Tokens) :=
  ∃ words, Lexical (raw.drop (start raw)) (start raw) [] [] .code words ∧ Grouped words ts

open ThorFrontGrammar in
theorem scanner (raw ts) : scan raw = some ts ↔ Grammar raw ts := by
  constructor
  · intro ok
    obtain ⟨words,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨words,scanExact.mp h,groupedAll _⟩
  · rintro ⟨words,h,group⟩
    rw [scan, scanExact.mpr h, Option.map_some, groupRead group]

open ThorFrontGrammar in
def Syntax (name : String) (raw : Bytes) (ts : Tokens) (p : Packet) :=
  ∃ tokens packet, Lines raw 0 ts tokens ∧ FileSyntax LocalRead raw (start raw) tokens packet ∧
    Dialect name false packet p

open ThorFrontGrammar in
theorem syntaxOf {name raw ts p}
    (bytes : raw.all (fun c => c < 256) = true)
    (run : routeTokens name raw ts = some p) : Syntax name raw ts p := by
  obtain ⟨q,read,dialect⟩ := Option.bind_eq_some_iff.mp run
  refine ⟨_,q,linesAll raw 0 ts,?_,?_⟩
  · change FileSyntax _ _ _ (continuations raw ts) _
    unfold fromTokens at read
    split at read
    · next kw pkg semi rest eq =>
      simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
      obtain ⟨_,hdr,ds,assembled,rfl⟩ := read
      simp [guard] at hdr
      rw [eq]
      have proof := entriesComplete assembled
      exact .packageFile bytes hdr.1 hdr.2.1 hdr.2.2 proof.1 proof.2
    · contradiction
  · split at dialect
    · next thor => cases dialect; exact .thor thor
    · next odin =>
      simp [guard,Option.bind_eq_some_iff] at dialect
      exact dialect.2 ▸ Dialect.odin (by simpa using odin) dialect.1

theorem lexed {name raw packet} (p : forFile name false raw = some packet) :
    ∃ ts, scan raw = some ts ∧ routeTokens name raw ts = some packet ∧
      (∀ t ∈ ts, t.text ≠ [59] → Spelled raw t) ∧
      ThorFrontRoles.Ordered (ThorFrontResolve.rows packet.input) := by
  have ordered := fileOrdered p
  unfold forFile at p
  rw [splitReader] at p
  simp only [bind,Option.bind_eq_some_iff] at p
  obtain ⟨q,⟨_,_,_,h,ts,read,tree⟩,route⟩ := p
  refine ⟨ts,read,?_,?_,ordered⟩
  · simp only [routeTokens,tree,bind,Option.bind_some]
    exact route
  · have within : start raw ≤ raw.length := by simpa [guard] using h
    obtain ⟨xs,run,rfl⟩ := Option.map_eq_some_iff.mp read
    exact fun _ member real => afterHeader within run member real

abbrev Column := Tokens × ThorFrontGrammar.Details

def column (u : ThorParsedIndex.Unit) : Option Column := do
  let .parsed a := u.2.2 | none
  return (← scan u.2.1.raw, a.packet.2)

def columns (c : Catalog) := (ThorOccurrenceProject.project c).map column

theorem size (c) : (columns c).length = c.hs.length := by
  rw [columns,List.length_map,(ThorOccurrenceProject.allFiles c).2]

-- Retain node identity for ties, especially when several nested syntax
-- wrappers have exactly the same source interval.
open ThorIndexFrontend ThorFrontRoles in
def Priorities (w : Wire) :=
  ∀ owner span,
    (∀ before i after, candidates w owner span = before ++ i :: after →
      (∀ j ∈ before, ¬ Below w owner j) → Below w owner i →
      resolveSpan w owner span = some i) ∧
    ((∀ j ∈ candidates w owner span, ¬ Below w owner j) →
      resolveSpan w owner span = (candidates w owner span).head?)

open ThorIndexFrontend ThorFrontResolve ThorFrontFrames in
def Normalized (c : Catalog) (f : Nat) (h : Header) (a : ThorOccurrenceProject.File) : Prop :=
  let w := rows a.packet.1.input
  let idx := index c f a.packet.1
  let stored := ThorSyntaxPacket.assemble a.packet
  let raw := ThorSyntaxPacket.source
  let arena := ThorSyntaxPacket.normalized
  (ThorSyntaxCodec.decode raw (ThorSyntaxCodec.encode raw a.packet)).map ThorSyntaxPacket.assemble =
    some stored ∧
  ThorSyntaxCodec.decode arena (ThorSyntaxCodec.encode arena stored) = some stored ∧
  ThorSemanticScope.restore c f stored = idx ∧
  Priorities w ∧
  ∀ i r, w[i]? = some r →
    (r.kind = "Ident" → synthetic w i r = false →
      ThorIndexRoute.field h.source.raw r.span = spelling r.name) ∧
    (shape idx)[i]? = some (r.kind, lexical w w.length i, idx.edges[i]?.getD ⟨[],[]⟩) ∧
    ∃ n ∈ a.nodes, n.site = (f,i) ∧ n.row = r ∧
      (n ∈ a.live ↔ ∀ t ∈ n.tests, ThorOccurrenceChoice.step c.flags t = .enabled) ∧
      (n ∈ a.decls ↔ ThorOccurrenceScope.declares w r = true) ∧
      (∀ j, j ∈ n.children ↔ ThorFrontRoles.Parent w j i) ∧
      (∀ j, j ∈ n.owners ↔ ThorFrontRoles.Below w j i ∧
        ∃ b, w[j]? = some b ∧ ThorOccurrenceScope.declares w b) ∧
      (n.tests.map (fun t => t.1.1)).Nodup ∧
      (∀ j, (∃ t ∈ n.tests, t.1.1 = j) ↔ ThorFrontRoles.Below w j i)

theorem normalized {c : Catalog} {f h a} (slot : c.hs[f]? = some h)
    (seen : (ThorOccurrenceProject.project c)[f]? = some (f,h.source,.parsed a)) :
    Normalized c f h a := by
  obtain ⟨_,_,_,valid,_⟩ := ThorOccurrenceProject.parsed slot seen
  have order := ThorFrontResolve.ordered valid
  obtain ⟨first,second⟩ := ThorSyntaxPacket.both a.packet
  refine ⟨first,second,ThorSemanticScope.recovered ..,?_,?_⟩
  · intro o s
    exact ⟨fun _ _ _ => ThorFrontRoles.first order,ThorFrontRoles.fallback order⟩
  · intro i r row
    have hi := (List.getElem?_eq_some_iff.mp row).choose
    refine ⟨(ThorFrontResolve.validRow valid row).1,?_,ThorOccurrenceReceipt.occurrence slot seen row⟩
    simp [shape,index,List.getElem?_zipIdx,row,ThorFrontFrames.compressed order hi hi hi]


-- Discovery strips the same build preamble as the parser. In particular
-- the imported package graph uses the very same ungrouped tokens.
def Chosen (img : ThorFrontDiscovery.Image) (h : Header)
    (p : Packet) (ts : Tokens) : Prop :=
  let e := h.source
  let cfg : ThorPackage.Config := ⟨[],[],ThorInput.word img.system,ThorInput.word img.arch⟩
  (∃ tag : ThorPackage.FileTags, tag.offset = start e.raw ∧ (tag.visibility == some true) = h.localOnly ∧
    ThorFrontGrammar.FileEvidence ThorFrontGrammar.LocalRead cfg img.testing false
      e.name e.raw tag (some p)) ∧
  ∃ pkg name semi tail,
    ThorFrontLex.scan (e.raw.drop (start e.raw)) (start e.raw) = some (pkg::name::semi::tail) ∧
    join (pkg::name::semi::tail) = ts ∧
    ThorFrontDiscovery.edges img e.dir (tail.length+1) tail = some (h.imports,h.body)

theorem selection {img e h p ts} (view : ThorFrontDiscovery.inspect img e = some h)
    (active : h.active = true) (read : forFile h.source.name false h.source.raw = some p)
    (tokens : scan h.source.raw = some ts) : Chosen img h p ts := by
  obtain ⟨pkg,name,semi,tail,same,edges⟩ := ThorFrontOrigin.sharedTokens view active
  dsimp only [ThorFrontDiscovery.inspect] at view
  split at view
  · cases view; contradiction
  simp only [bind,Option.bind_eq_some_iff] at view
  obtain ⟨⟨on,priv,pos⟩,header,view⟩ := view
  cases on with
  | false => cases view; contradiction
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,Option.bind_eq_some_iff] at view
    obtain ⟨_,_,view⟩ := view
    split at view
    · simp only [Option.bind_eq_some_iff] at view
      obtain ⟨_,_,⟨_,_⟩,_,eq⟩ := view
      cases eq
      obtain ⟨tag,head,eq⟩ := Option.bind_eq_some_iff.mp header
      simp only [pure,Option.some.injEq,Prod.mk.injEq] at eq
      refine ⟨⟨tag,?_,eq.2.1,ThorFrontGrammar.selectionExact.mp ?_⟩,pkg,name,semi,tail,same,?_,edges⟩
      · exact (ThorFrontOrigin.tagOffset head).symm
      · simp [ThorFrontGrammar.selectedFile,ThorFrontGrammar.readFileTags,head,eq.1,read]
      · unfold scan at tokens
        unfold start at tokens
        simpa using (show some (join (pkg::name::semi::tail)) = some ts by
          rw [← tokens]; simp [same])
    · contradiction

def Row (img : ThorFrontDiscovery.Image) (c : Catalog) (fs : ThorSemanticScope.Files) (f : Nat) (h : Header)
    (wire : Option (Option ThorFrontProject.Export)) (pos : Option (Option Column)) : Prop :=
  if h.active then
    ∃ a ts, (ThorOccurrenceProject.project c)[f]? = some (f,h.source,.parsed a) ∧
      Chosen img h a.packet.1 ts ∧ Normalized c f h a ∧
      wire = some (some ⟨h.source.raw,a.packet.1,shape (index c f a.packet.1)⟩) ∧
      pos = some (some (ts,a.packet.2)) ∧
      scan h.source.raw = some ts ∧ routeTokens h.source.name h.source.raw ts = some a.packet.1 ∧
      Grammar h.source.raw ts ∧ Syntax h.source.name h.source.raw ts a.packet.1 ∧
      (∀ t ∈ ts, t.text ≠ [59] → Spelled h.source.raw t) ∧
      ThorFrontGrammar.PositionEvidence h.source.raw a.packet.1 a.packet.2 ∧
      ThorFrontRoles.Ordered (ThorFrontResolve.rows a.packet.1.input) ∧
      fs[f]? = some (some (index c f a.packet.1,a.packet.2)) ∧
      a.nodes.map Node.row = (index c f a.packet.1).wire ∧
      a.nodes.map Node.site = (List.range (ThorFrontResolve.rows a.packet.1.input).length).map (f,·) ∧
      a.decls.map Node.event = ThorOccurrenceScope.declarationsAt f (ThorFrontResolve.rows a.packet.1.input)
  else wire = some none ∧ pos = some none ∧ fs[f]? = some none

theorem correspondence {img e c fs f h} (ok : ThorParsedIndex.files c = some fs)
    (slot : c.hs[f]? = some h) (view : ThorFrontDiscovery.inspect img e = some h) :
    Row img c fs f h (ThorFrontProject.exportOf c (ThorSemanticScope.project fs))[f]? (columns c)[f]? := by
  have files := (ThorParsedIndex.projects c).symm.trans ok
  obtain ⟨x,loc,got⟩ := ThorSemanticScope.atFile files slot
  have built := ThorParsedIndex.loaded ok
  unfold Row
  split
  · rename_i active
    obtain ⟨p,src,_,idx,ex⟩ := ThorFrontProject.activeFile built slot active
    obtain ⟨hdr,a,head,seen,same⟩ := ThorParsedIndex.origin ok idx
    cases Option.some.inj (head.symm.trans slot)
    obtain ⟨_,pr,ps,_⟩ := ThorOccurrenceProject.parsed head seen
    cases Option.some.inj (src.symm.trans pr)
    obtain ⟨ts,read,parse,spell,ordered⟩ := lexed pr
    obtain ⟨loaded,rows,sites,decls⟩ := ThorOccurrenceReceipt.indexed head seen
    cases Option.some.inj (got.symm.trans loaded)
    have bytes : h.source.raw.all (fun c => c < 256) = true := by
      unfold forFile at pr
      rw [splitReader] at pr
      simp only [bind,Option.bind_eq_some_iff] at pr
      obtain ⟨_,⟨_,good,_⟩,_⟩ := pr
      simpa [guard] using good
    refine ⟨a,ts,seen,selection view active pr read,normalized head seen,ex,?_,read,parse,(scanner ..).mp read,syntaxOf bytes parse,spell,ps,ordered,loc,rows,sites,decls⟩
    simp [columns,seen,column,read]
  · rename_i off
    have inactive : h.active = false := by simpa using off
    simp [ThorSemanticScope.loadFile,inactive] at got
    subst x
    refine ⟨?_,?_,loc⟩
    · simp [ThorFrontProject.exportOf,ThorSemanticScope.project,List.getElem?_zipIdx,loc]
    · simp [columns,ThorOccurrenceProject.byFile,slot,ThorOccurrenceProject.read,inactive,column]

end ThorC1Files
