import P3GeneralSurface
import P3GeneralPolicy

/- Cite a failure of the source machine using the same prepared input
   that selected and executed the program. A diagnostic from a different
   file snapshot, a helper name, or an exhausted replay is not evidence. -/
namespace Production.Standard.General.Reference.Surface.Reporting
open PartC
set_option autoImplicit false

structure Span where
  site : Site
  left : Nat × Nat
  right : Nat × Nat
  text : String
  deriving DecidableEq, Repr

def path (u : Selection.Unit) := Origins.key u.original.dir u.original.name

-- Coordinates are zero-based and the end is exclusive. Use the unmasked
-- original, including non-ASCII trivia preceding the package declaration.
def locate (utf16 : Bool) (files : List Selection.Unit) (s : Site) : Option Span := do
  let [u] ← pure (files.filter (fun f => path f == s.1)) | none
  let raw := u.original.raw
  let (a,b) := s.2
  guard (a < b && b ≤ raw.length)
  let left ← Policy.position utf16 raw a
  let right ← Policy.position utf16 raw b
  let text ← ThorFrontLex.decode ((raw.drop a).take (b-a))
  return ⟨s,left,right,text⟩

-- The same selected document supplies the path, both coordinates and
-- every byte of the excerpt. A stale copy cannot supply just the text.
theorem exactFile {utf16 files s pin} (ok : locate utf16 files s = some pin) :
    pin.site = s ∧ ∃ u ∈ files, path u = s.1 ∧
      let raw := u.original.raw
      s.2.1 < s.2.2 ∧ s.2.2 ≤ raw.length ∧
      Policy.position utf16 raw s.2.1 = some pin.left ∧
      Policy.position utf16 raw s.2.2 = some pin.right ∧
      ThorFrontLex.decode ((raw.drop s.2.1).take (s.2.2-s.2.1)) = some pin.text := by
  cases hits : files.filter (fun f => path f == s.1) with
  | nil => simp [locate,hits] at ok
  | cons u us =>
    cases us with
    | cons => simp [locate,hits] at ok
    | nil =>
      have hit : u ∈ files.filter (fun f => path f == s.1) := by simp [hits]
      obtain ⟨member,matched⟩ := List.mem_filter.mp hit
      simp [locate,hits,guard] at ok
      split at ok
      · rename_i range
        simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨_,_,a,first,b,last,c,body,rfl⟩ := ok
        exact ⟨rfl,u,member,eq_of_beq matched,range.1,range.2,first,last,body⟩
      · contradiction

structure Report where
  primary : Span
  history : List Span
  deriving DecidableEq, Repr

def describe (utf16 : Bool) (files : List Selection.Unit) (trace : List Site) : Option Report := do
  let site ← trace.getLast?
  let pin ← locate utf16 files site
  let refs ← trace.dropLast.mapM (locate utf16 files)
  return ⟨pin,refs⟩

-- Keep chronological order and repeated sites. The final failing step
-- remains primary even if a previous successful step had the same span.
theorem chronology {utf16 files trace r} (got : describe utf16 files trace = some r) :
    trace.getLast? = some r.primary.site ∧
    locate utf16 files r.primary.site = some r.primary ∧
    r.history.map Span.site = trace.dropLast ∧
    ∀ pin ∈ r.history, locate utf16 files pin.site = some pin := by
  unfold describe at got
  obtain ⟨last,atEnd,lastRead⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨pin,read,rest⟩ := Option.bind_eq_some_iff.mp lastRead
  obtain ⟨refs,earlier,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have pos := (exactFile read).1
  refine ⟨by simpa only [pos] using atEnd, by simpa only [pos] using read,?_⟩
  change refs.map Span.site = trace.dropLast ∧
    ∀ v ∈ refs, locate utf16 files v.site = some v
  generalize trace.dropLast = xs at earlier ⊢
  clear got lastRead rest
  induction xs generalizing refs with
  | nil =>
    simp at earlier
    simp [earlier]
  | cons p xs ih =>
    rw [List.mapM_cons] at earlier
    obtain ⟨v,h,rest'⟩ := Option.bind_eq_some_iff.mp earlier
    obtain ⟨t,k,e⟩ := Option.bind_eq_some_iff.mp rest'
    have e := Option.some.inj e
    subst refs
    obtain ⟨rest,all⟩ := ih t k
    have src := (exactFile h).1
    simp [src,rest,h]
    exact all

def witness (api : Public) (required : Context → Observation → Prop)
    (host : Platform) (input : Origins.Prepared) (fuel : Nat) (utf16 : Bool) : Option Report := do
  let m ← project api required host input
  let files ← Selection.sources host input
  let trace ← Flow.violation fuel (start m) []
  describe utf16 files trace

theorem genuine {api required host input fuel utf16 r}
    (ok : witness api required host input fuel utf16 = some r) :
    ∃ m files trace, project api required host input = some m ∧
      Selection.sources host input = some files ∧
      describe utf16 files trace = some r ∧
      trace.getLast? = some r.primary.site ∧
      Vetting.Failure (Flow.memory m.project.machine) trace ∧
      ¬ Vetting.Safe (Flow.memory m.project.machine) := by
  unfold witness at ok
  obtain ⟨m,proj,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨files,sel,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨trace,bad,reported⟩ := Option.bind_eq_some_iff.mp rest
  have entered : Vetting.Reach (Flow.memory m.project.machine) (start m) [] :=
    .start ⟨[],[],Flow.emptyInput,inputs m [] []⟩
  have failAt := Flow.failed entered bad
  exact ⟨m,files,trace,proj,sel,reported,(chronology reported).1,failAt,
    fun safe => Vetting.incompatible safe failAt⟩

-- Start from a request including any unsaved buffers. Never accept a
-- trace supplied separately from the run or a caller-provided file map.
def current (api : Public) (required : Context → Observation → Prop)
    (host : Platform) (request : Input) (fuel : Nat) (utf16 : Bool) : Option Report := do
  let input ← ThorShipReads.run (Physical.effective request)
    (Origins.prepare host (Origins.request request))
  witness api required host input fuel utf16

private theorem origin {cfg directory e u}
    (h : Selection.document cfg directory e = some (some u)) : u.original = e := by
  unfold Selection.document at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rfl
    · cases h
  · cases h

private theorem selected {host input files u}
    (good : Selection.sources host input = some files) (inside : u ∈ files) :
    u.original ∈ input.entries := by
  unfold Selection.sources at good
  obtain ⟨_,_,start⟩ := Option.bind_eq_some_iff.mp good
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨rows,parsed,check⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,nonempty,ret⟩ := Option.bind_eq_some_iff.mp check
  cases ret
  obtain ⟨q,mem,eq⟩ := List.mem_filterMap.mp inside
  change q = some u at eq
  subst q
  clear good start more check nonempty inside
  generalize input.entries = es at parsed ⊢
  induction es generalizing rows with
  | nil =>
    simp at parsed
    simp [parsed] at mem
  | cons e es ih =>
    rw [List.mapM_cons] at parsed
    obtain ⟨head,a,more⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨tail,b,built⟩ := Option.bind_eq_some_iff.mp more
    cases built
    rcases List.mem_cons.mp mem with first | later
    · subst head
      exact List.mem_cons.mpr (.inl (origin a))
    · exact List.mem_cons.mpr (.inr (ih _ later b))

private theorem observed {w input host request}
    (ok : ThorShipReads.run w (Origins.prepare host request) = some input)
    {e} (mem : e ∈ input.entries) :
    w (.file e.dir e.name) = some (.data e.raw) := by
  have files := (Origins.prepared ok).2.2.2.2.1
  cases root : input.root with
  | single d f =>
    rw [root] at files
    simp [Physical.files,ThorShipReads.chain,ThorShipReads.run,
      Option.bind_eq_some_iff,ThorShipInput.bytes] at files
    obtain ⟨bytes,atFile,eq⟩ := files
    simp [← eq] at mem
    subst e
    rw [atFile.1,atFile.2.1]
    exact atFile.2.2
  | package p v =>
    rw [root] at files
    obtain ⟨d,_,_,_,_,spec⟩ := Physical.exactPackage files
    obtain ⟨same,_,got⟩ := (spec e).mp mem
    rw [same]
    exact got

-- A failure in a helper file and every note in the history use the
-- current file response, even when the physical file differs or is absent.
theorem currentBytes {api required host request fuel utf16 r}
    (ok : current api required host request fuel utf16 = some r)
    {pin} (member : pin ∈ r.primary :: r.history) :
    ∃ dir file raw, Origins.key dir file = pin.site.1 ∧
      Physical.effective request (.file dir file) = some (.data raw) ∧
      Policy.position utf16 raw pin.site.2.1 = some pin.left ∧
      Policy.position utf16 raw pin.site.2.2 = some pin.right ∧
      ThorFrontLex.decode ((raw.drop pin.site.2.1).take (pin.site.2.2-pin.site.2.1)) =
        some pin.text := by
  obtain ⟨input,loaded,report⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,files,_,_,sel,reported,_⟩ := genuine report
  obtain ⟨_,primary,_,related⟩ := chronology reported
  have found : locate utf16 files pin.site = some pin := by
    rcases List.mem_cons.mp member with rfl | prior
    · exact primary
    · exact related pin prior
  obtain ⟨_,u,used,idPath,_,_,left,right,text⟩ := exactFile found
  exact ⟨u.original.dir,u.original.name,u.original.raw,idPath,
    observed loaded (selected sel used),left,right,text⟩

end Production.Standard.General.Reference.Surface.Reporting
