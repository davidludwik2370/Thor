import P3FrontendDeclarations

/- Join physical selection and the packet reader. Only the file prologue
   decides whether the body must be scanned. The legacy consecutive-tag
   offset is deliberately absent, including for attached documentation. -/
namespace Production.Frontend
open PartC (listedName choose Located)
open ThorInput (Bytes Token Tokens word)
open ThorFrontDiscovery (Entry Image)
open ThorC1ScanBoundary.Prologue (Events read)
open ThorFrontParse
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

structure Unit where
  file : Entry
  prologue : Events
  tags : ThorPackage.FileTags
  pieces : Tokens

def select (img : Image) (e : Entry) : Option (Option Unit) := do
  let cfg := ThorC1ScanBoundary.Physical.config img
  unless listedName cfg e do return none
  let (events,tags) ← read cfg img.testing e.raw
  unless tags.active do return none
  let ts ← ThorFrontLex.scan (e.raw.drop tags.offset) tags.offset
  return some ⟨e,events,tags,ts⟩

theorem skip (img : Image) (e : Entry)
    (off : choose (ThorC1ScanBoundary.Physical.config img) img.testing e = some false) :
    select img e = some none := by
  cases named : listedName (ThorC1ScanBoundary.Physical.config img) e with
  | false => simp [select,named]
  | true =>
    cases seen : read (ThorC1ScanBoundary.Physical.config img) img.testing e.raw with
    | none => simp [choose,named,seen] at off
    | some pair =>
      obtain ⟨events,tags⟩ := pair
      simp [choose,named,seen] at off
      simp [select,named,seen,off]

theorem original {img e u} (ok : select img e = some (some u)) :
    u.file = e ∧ choose (ThorC1ScanBoundary.Physical.config img) img.testing e = some true ∧
    Located e.raw 0 u.prologue ∧ u.tags.offset = u.prologue.packageAt ∧
    (∀ t ∈ join u.pieces, t.text ≠ [59] → ThorFrontBytes.Spelled e.raw t) := by
  cases named : listedName (ThorC1ScanBoundary.Physical.config img) e with
  | false => simp [select,named] at ok
  | true =>
    cases seen : read (ThorC1ScanBoundary.Physical.config img) img.testing e.raw with
    | none => simp [select,named,seen] at ok
    | some pair =>
      obtain ⟨events,tags⟩ := pair
      cases a : tags.active with
      | false => simp [select,named,seen,a] at ok
      | true =>
        simp [select,named,seen,a,Option.bind_eq_some_iff] at ok
        obtain ⟨ts,lex,rfl⟩ := ok
        have saved := PartC.headerRecovery _ _ _ _ _ seen
        have within := (ThorC1ScanBoundary.Prologue.original seen).2.2.1
        exact ⟨rfl,by simp [choose,named,seen,a],saved.1,saved.2.1,
          fun t h real => afterHeader within lex h real⟩

def Unit.dependencies (u : Unit) (img : Image) : Option (List Physical.Request) := do
  let kw::pkg::semi::rest := u.pieces | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  let (edges,_) ← ThorFrontDiscovery.edges img u.file.dir (rest.length+1) rest
  return edges.map fun edge => .package edge.dir .entry

def imports (img : Image) : Physical.Imports := fun e => do
  match ← select img e with
  | none => return []
  | some unit => unit.dependencies img

theorem noEdges {img e} (off : choose (ThorC1ScanBoundary.Physical.config img) img.testing e =
    some false) : imports img e = some [] := by simp [imports,skip img e off]

-- Odin captures lead docs before it consumes any file tags. Stop at
-- the first tag, not at the package token after intervening comments.
def stopDocs (u : Unit) (kw : Token) :=
  ((u.prologue.tags.head?).map Token.pos).getD kw.pos

def fileNode (u : Unit) (kw pkg : Token) (ds : List Item) :=
  let raw := u.file.raw
  let docs := docsAt raw (ThorFrontLex.bomWidth raw) (stopDocs u kw)
  let children := docs ++ documented raw (finish pkg) raw.length (ds.map Item.tree)
  build "File" (0,raw.length) children [("package",extent pkg)] [] "" (txt pkg)

def packet (u : Unit) (forced : Bool) : Option Packet := do
  let kw::pkg::semi::body := continuations u.file.raw (join u.pieces) | none
  guard (txt kw == "package" && isName pkg && txt semi == ";")
  let ds ← Declarations.parse body
  let p := exportTree u.file.raw (fileNode u kw pkg ds)
  if thorMode u.file.name forced then return p
  guard (common p)
  return {p with separators := []}

theorem nodesBeforeChildren {u forced p} (ok : packet u forced = some p) :
    ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) := by
  unfold packet at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ds,_,rest⟩ := ok
    split at rest
    · cases rest; apply ThorFrontOverlay.order; exact emitOrdered _
    · rw [Option.bind_eq_some_iff] at rest
      obtain ⟨_,_,rest⟩ := rest
      cases rest; apply ThorFrontOverlay.order; exact emitOrdered _
  · contradiction

abbrev Observations := List ThorFrontResolve.Observation

def checked (img : Image) (e : Entry) (forced : Bool) :
    Option (Option (Packet × Observations)) := do
  let some u ← select img e | return none
  let p ← packet u forced
  let names ← ThorFrontGrammar.configured e.raw p.input
  return some (p,names)

theorem sameInput {img e forced p names} (ok : checked img e forced = some (some (p,names))) :
    (∃ u, select img e = some (some u) ∧ u.file = e ∧ Located e.raw 0 u.prologue ∧
      packet u forced = some p) ∧ ThorFrontRoles.Ordered (ThorFrontResolve.rows p.input) ∧
      ThorFrontGrammar.configured e.raw p.input = some names := by
  simp only [checked,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_|u,seen,rest⟩ := ok
  · simp at rest
  · simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨p',parsed,_,resolved,eq⟩ := rest
    cases eq
    exact ⟨⟨_,seen,(original seen).1,(original seen).2.2.1,parsed⟩,
      nodesBeforeChildren parsed,resolved⟩

end Production.Frontend
