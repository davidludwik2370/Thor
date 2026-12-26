import P3GeneralSourceCatalog

namespace Production.Standard.General.Source.Raw.SDK
open PartC (Platform)
open ThorShipReads (World)
set_option autoImplicit false

-- Recover the exact source of a page in the joined graph. A directory
-- match alone cannot justify a page, a signature or an executable body.
def InSnapshot (p : Platform) (i : Origins.Prepared) (page : Page) : Prop :=
  p.sdk.lookup (path page.1) = some page.1.file.raw ∧
  ∃ img, config p i = some img ∧
    Frontend.select img page.1.file = some (some page.1) ∧
    root page.1 = some page.2

private theorem parsed {img es ps u t} (h : parse img es = some ps)
    (mem : (u,t) ∈ ps) :
    u.file ∈ es ∧ Frontend.select img u.file = some (some u) ∧ root u = some t := by
  induction es generalizing ps with
  | nil => cases h; contradiction
  | cons e tail ih =>
    rw [parse] at h
    cases he : Frontend.select img e with
    | none => rw [he] at h; contradiction
    | some opt =>
      rw [he] at h
      cases opt with
      | none =>
        have v := ih h mem
        exact ⟨List.mem_cons_of_mem _ v.1,v.2⟩
      | some v =>
        simp only [Bind.bind,Option.bind_some,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at h
        obtain ⟨a,ha,bs,hb,rfl⟩ := h
        rcases List.mem_cons.mp mem with first | later
        · cases first
          rw [(Frontend.original he).1]
          exact ⟨List.mem_cons_self,he,ha⟩
        · have more := ih hb later
          exact ⟨List.mem_cons_of_mem _ more.1,more.2⟩

private theorem loaded {sdk win dir es e} (h : directory sdk win dir = some es)
    (mem : e ∈ es) : sdk.lookup (Origins.key e.dir e.name) = some e.raw := by
  unfold directory at h
  simp only [Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  generalize Physical.names false _ = ns at h
  induction ns generalizing es with
  | nil => cases h; contradiction
  | cons n ns ih =>
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a,⟨bytes,hb,rfl⟩,more,hm,rfl⟩ := h
    rcases List.mem_cons.mp mem with first | later
    · subst e; exact hb
    · exact ih later hm

private theorem traced {p : Platform} {i img c rs fs todo paths seen extra b page}
    (cfg : config p i = some img)
    (h : visit img p.sdk c rs fs todo paths seen extra = some b)
    (mem : page ∈ b.extra) : page ∈ extra ∨ InSnapshot p i page := by
  induction todo generalizing paths seen extra with
  | nil =>
    rw [visit] at h
    split at h
    · contradiction
    · simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,rfl⟩ := h
      exact .inl mem
  | cons _ _ ih =>
    rw [visit] at h
    split at h
    · simp only [Bind.bind,Option.bind_eq_some_iff] at h
      obtain ⟨es,entries,ps,hp,_,_,edgesFound,_,more⟩ := h
      rcases ih more with old | added
      · rcases List.mem_append.mp old with orig | new
        · exact .inl orig
        · have got := parsed hp new
          exact .inr ⟨loaded entries got.1, img,cfg,got.2.1,got.2.2⟩
      · exact .inr added
    · simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,_,rfl⟩ := h
      exact .inl mem

theorem selected {p i fs b page} (ok : bundle p i fs = some b)
    (inside : page ∈ b.extra) : InSnapshot p i page := by
  unfold bundle at ok
  split at ok
  · cases ok; contradiction
  · simp only [Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,cfg,done⟩ := ok
    exact (traced cfg done inside).resolve_left (by simp)

theorem origin {w p i s page} (got : collect w p i = some s) (inside : page ∈ s.files) :
    (Load.observed w page.1.file ∨ InSnapshot p (Requests.key i) page) ∧
    Frontend.packet page.1 false = some (packet page) := by
  simp only [collect,assemble,assembled,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at got
  obtain ⟨fs,read,b,joined,_,_,rfl⟩ := got
  rcases List.mem_append.mp inside with src | sdk
  · obtain ⟨bytes,packetOK,_⟩ := original read src
    exact ⟨.inl bytes,packetOK⟩
  · have sel := selected joined sdk
    obtain ⟨_,_,_,parsedOK⟩ := sel.2
    exact ⟨.inr sel,by rw [← exportExact,parsedOK]; rfl⟩

end Production.Standard.General.Source.Raw.SDK
