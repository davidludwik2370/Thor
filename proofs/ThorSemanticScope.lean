import ThorSyntaxInput
import ThorFrontUnified

/- Selection has already read the file header. Recover the remainder of
   the packet without a second, possibly different, build configuration. -/
namespace ThorSemanticScope
open ThorFrontCatalog ThorFrontDiscovery ThorFrontProject
open ThorSyntaxPacket (Raw Arena assemble)
open ThorFrontResolve (rows links)
open ThorIndexCache (Request Fits Digest ValidAction)

def readFile (name : String) (raw : List Nat) : Option ThorSyntaxPacket.Raw := do
  let p ← ThorFrontParse.forFile name false raw
  let d ← ThorFrontGrammar.details raw p
  return (p,d)

def restore (c : Catalog) (f : Nat) (a : Arena) : Index :=
  let table := ThorFrontFrames.build a.2.1 a.2.1.length
  ⟨a.1.1,a.2.1,table,a.2.2,(ThorFrontResolve.bindings a.2.1 table a.2.2
    a.1.1.input.promoted).filter (enabled c f a.2.1)⟩

theorem recovered (c f p d) : restore c f (assemble (p,d)) = index c f p := rfl

abbrev Reader := String → List Nat → Option Arena
def cold : Reader := fun name raw => (readFile name raw).map assemble

theorem cached (name key) (fits : Fits key) (d : Digest) (bucket : Request → Nat)
    (enable arena : Bool) {actions} (ok : ∀ a ∈ actions, ValidAction a) :
    ThorSyntaxInput.routeCache (readFile name) key fits d bucket enable arena actions =
      cold name key.source :=
  ThorSyntaxInput.anyHistory _ _ fits _ _ _ _ ok

def loadFile (read : Reader) (c : Catalog) (f : Nat) (h : Header) :
    Option (Option (Index × ThorFrontGrammar.Details)) := do
  if !h.active then return none
  let a ← read h.source.name h.source.raw
  guard (ThorFrontResolve.valid h.source.raw a.2.1)
  return some (restore c f a,a.1.2)

abbrev Files := List (Option (Index × ThorFrontGrammar.Details))
def project (files : Files) : Project := files.map (Option.map Prod.fst)
def load (read : Reader) (c : Catalog) : Option Files :=
  c.hs.zipIdx.mapM fun (h,f) => loadFile read c f h

theorem transparent {read : Reader} (same : ∀ name bs, read name bs = cold name bs) :
    load read = load cold := by rw [show read = cold from funext fun name => funext (same name)]

theorem entry {c f h x} (ok : loadFile cold c f h = some x) :
    build c f h = some (x.map Prod.fst) := by
  by_cases on : h.active
  · simp [loadFile,on,cold,readFile,guard,ThorSyntaxPacket.assemble,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,⟨p,parsed,d,_,⟨rfl,rfl⟩,rfl,rfl⟩,valid,rfl⟩ := ok
    simp [build,on,parsed,valid,guard,restore,index]
  · simp [loadFile,on] at ok
    simp [build,on,← ok]

theorem indexed {c files} (ok : load cold c = some files) :
    collect c = some (project files) := by
  unfold collect
  unfold load at ok
  generalize c.hs.zipIdx = xs at ok ⊢
  induction xs generalizing files with
  | nil => simp at ok; subst files; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,vs,rest,eq⟩ := ok
    cases eq
    simp [entry h,ih rest,project]

theorem atFile {c files f h} (ok : load cold c = some files) (pos : c.hs[f]? = some h) :
    ∃ x, files[f]? = some x ∧ loadFile cold c f h = some x := by
  have start : c.hs.zipIdx[f]? = some (h,f) := by simp [List.getElem?_zipIdx,pos]
  unfold load at ok
  generalize c.hs.zipIdx = xs at ok start
  suffices ∀ j, xs[j]? = some (h,f) → ∃ x, files[j]? = some x ∧ loadFile cold c f h = some x
    from this f start
  clear start
  induction xs generalizing files with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,vs,rest,eq⟩ := ok
    cases eq
    intro j
    cases j with
    | zero => intro same; simp at same; subst y; exact ⟨_,rfl,hv⟩
    | succ j => exact ih rest j

theorem active {c files f h} (ok : load cold c = some files)
    (pos : c.hs[f]? = some h) (on : h.active = true) :
    ∃ p d, ThorFrontParse.forFile h.source.name false h.source.raw = some p ∧
      ThorFrontGrammar.PositionEvidence h.source.raw p d ∧
      ThorFrontRoles.Ordered (rows p.input) ∧
      files[f]? = some (some (index c f p,d)) ∧
      fetch (project files) f = some (index c f p) := by
  obtain ⟨x,hit,r⟩ := atFile ok pos
  simp [loadFile,on,cold,readFile,guard,ThorSyntaxPacket.assemble,Option.bind_eq_some_iff] at r
  obtain ⟨_,_,_,_,⟨p,parsed,d,det,⟨rfl,rfl⟩,rfl,rfl⟩,_,rfl⟩ := r
  exact ⟨p,d,parsed,ThorFrontGrammar.positionsExact.mp det,ThorFrontParse.fileOrdered parsed,
    hit,by simp [fetch,project,hit,restore,index]⟩

theorem disabled {c files f h} (ok : load cold c = some files)
    (pos : c.hs[f]? = some h) (off : h.active = false) :
    files[f]? = some none ∧ fetch (project files) f = none := by
  obtain ⟨x,hit,r⟩ := atFile ok pos
  simp [loadFile,off] at r
  subst x
  exact ⟨hit,by simp [fetch,project,hit]⟩

end ThorSemanticScope
