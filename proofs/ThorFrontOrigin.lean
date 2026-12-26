import ThorFrontCanonical

/- From a typed use back to its actual name slot. In particular a matching
   pair of byte offsets alone is not a witness of declaration identity. -/
namespace ThorFrontOrigin
open ThorFrontProject ThorFrontUnified ThorFrontFiles ThorFrontCatalog
open ThorFrontBodies ThorFrontApply

theorem tagOffset {config testing fuel pos raw tags}
    (accepted : ThorPackage.readTags config testing fuel pos raw = some tags) :
    pos + ThorFrontParse.headerBytes fuel raw = tags.offset := by
  induction fuel generalizing pos raw tags with
  | zero => contradiction
  | succ n ih =>
    rw [ThorPackage.readTags] at accepted
    rw [ThorFrontParse.headerBytes]
    by_cases tag : (ThorInput.word "#+").isPrefixOf raw = true
    · simp only [tag,Bool.not_true, Bool.false_eq_true,ite_false,ite_true] at accepted ⊢
      obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,next,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      rw [← Nat.add_assoc]
      have h := ih next; exact h
    · simp [tag] at accepted ⊢
      cases accepted
      rfl

theorem sameOffset {config testing fuel raw on priv offset}
    (accepted : ThorFrontDiscovery.tags config testing fuel raw = some (on,priv,offset)) :
    ThorFrontLex.initialOffset raw + ThorFrontParse.headerBytes fuel (ThorFrontLex.headerBody raw) = offset := by
  obtain ⟨_,read,eq⟩ := Option.bind_eq_some_iff.mp accepted
  cases eq
  exact tagOffset read

-- Active-file discovery and the syntax reader start with the same byte
-- stream. In particular the package reader cannot split an interpolation
-- or treat part of a quoted source path as code.
theorem sharedTokens {img e h} (read : ThorFrontDiscovery.inspect img e = some h)
    (on : h.active = true) :
    let offset := ThorFrontParse.fileStart e.raw
    ∃ pkg name semi ts,
      ThorFrontLex.scan (e.raw.drop offset) offset = some (pkg::name::semi::ts) ∧
      ThorFrontDiscovery.edges img e.dir (ts.length+1) ts = some (h.imports,h.body) := by
  dsimp only [ThorFrontDiscovery.inspect] at read
  split at read
  · cases read; contradiction
  simp only [bind,Option.bind_eq_some_iff] at read
  obtain ⟨⟨enabled,priv,pos⟩,header,read⟩ := read
  cases enabled with
  | false => cases read; contradiction
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,Option.bind_eq_some_iff] at read
    obtain ⟨tokens,scanned,read⟩ := read
    split at read
    · rename_i pkg name semi ts
      simp only [Option.bind_eq_some_iff] at read
      obtain ⟨_,_,⟨imports,body⟩,edges,eq⟩ := read
      cases eq
      rw [ThorFrontParse.fileStart,sameOffset header]
      exact ⟨pkg,name,semi,ts,scanned,edges⟩
    · contradiction

def Registered (p : Project) (t : Target) :=
  ∃ i, fetch p t.1 = some i ∧ ∃ b ∈ i.bindings,
    b.decl = t.2.1 ∧ b.nameId = t.2.2

theorem packageSlot {c p f dir name qual t}
    (hit : globalName c p f dir name qual = some t) : Registered p t := by
  obtain ⟨d,_,found,_⟩ := packageBinding hit
  simp only [target,bind,Option.bind_eq_some_iff] at found
  obtain ⟨i,atFile,b,selected,eq⟩ := found
  cases eq
  exact ⟨i,atFile,b,List.mem_of_find?_eq_some selected,rfl,rfl⟩

theorem lexicalSlot {p f i n name b}
    (atFile : fetch p f = some i) (hit : nearest i n name = some b) :
    Registered p (f,b.declaration,b.slot) := by
  unfold nearest ThorFrontFrames.query at hit
  obtain ⟨_,pre,post,eq,_⟩ := (ThorFrontLookup.first _ _ _).mp hit
  obtain ⟨bucket,member,inside⟩ := List.mem_flatten.mp (show b ∈ _ from eq.symm ▸
    (show b ∈ pre ++ b::post from by simp))
  obtain ⟨frame,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨src,mem,matchSlot⟩ := List.mem_filterMap.mp inside
  refine ⟨i,atFile,src,mem,?_⟩
  simp only [guard,bind,Option.bind_eq_some_iff] at matchSlot
  obtain ⟨_,_,eq'⟩ := matchSlot
  cases eq'
  exact ⟨rfl,rfl⟩

theorem plainSlot {c p f i n name t} (atFile : fetch p f = some i)
    (hit : base c p f i n name = some t) : Registered p t := by
  unfold base at hit
  split at hit
  · rename_i b found
    cases hit
    exact lexicalSlot atFile found
  · obtain ⟨h,_,choose⟩ := Option.bind_eq_some_iff.mp hit
    exact packageSlot choose

theorem resolvedSlot {c p k t} (hit : resolve c p k = some t) : Registered p t := by
  obtain ⟨f,n⟩ := k
  unfold resolve at hit
  obtain ⟨i,atFile,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨h,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · simp only [bind,Option.bind_eq_some_iff] at rest
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,choose⟩ := rest
    exact packageSlot choose
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i x choose
      cases rest
      exact plainSlot atFile choose
    · obtain ⟨_,_,_,_,choose,_⟩ := List.findSome?_eq_some_iff.mp rest
      split at choose
      · exact packageSlot choose
      · contradiction

-- A typed body link names an identifier below a body, has a positive
-- result in the replay (including the exact slot) and points to the
-- source byte of that slot. The parent walk is independently checked.
def Witness (p : Project) (rs : Answers) (f : Nat) (ref : Nat × Location) :=
  ∃ i n row body t, fetch p f = some i ∧ i.wire[n]? = some row ∧
    row.kind = "Ident" ∧ row.span.1 = ref.1 ∧ ThorFrontRoles.Below i.wire body n ∧
    rs.lookup (f,n) = some (some t) ∧ Registered p t ∧ address p t = some ref.2

theorem useOrigin {p c f i n b ref}
    (atFile : fetch p f = some i)
    (link : reference p f i b (replay c p) n = some ref) :
    Witness p (replay c p) f ref := by
  unfold reference at link
  obtain ⟨r,row,link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_,guarded,link⟩ := Option.bind_eq_some_iff.mp link
  simp [guard] at guarded
  have kind := guarded.1
  have below := ThorFrontRoles.sound guarded.2
  have site := siteOfRow atFile row (by simp [kind])
  obtain ⟨_,_,link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨answer,found,link⟩ := Option.bind_eq_some_iff.mp link
  cases answer with
  | none => contradiction
  | some hit =>
    obtain ⟨addr,pos,eq⟩ := Option.bind_eq_some_iff.mp link
    cases eq
    have answer := Option.some.inj ((answered (c := c) site).symm.trans found)
    exact ⟨i,n,r,b,hit,atFile,row,kind,rfl,below,found,resolvedSlot answer,pos⟩

theorem observedOrigin {p c proc links ref}
    (row : bodyLinks p (replay c p) proc = some links) (member : ref ∈ links) :
    Witness p (replay c p) proc.1 ref := by
  unfold bodyLinks at row
  obtain ⟨i,atFile,rest⟩ := Option.bind_eq_some_iff.mp row
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,inner⟩ := List.mem_flatMap.mp member
    obtain ⟨_,_,link⟩ := List.mem_filterMap.mp inner
    exact useOrigin atFile link
  · contradiction

theorem typedOrigin {img root flags a b w ns p k t ref}
    (ok : verify img root flags a b = some (w,ns,p)) (reach : Reached w k)
    (done : analyze w k = some t) (member : ref ∈ t.refs) :
    Witness p a.data.trace k.proc.1 ref ∧ Witness p b.data.trace k.proc.1 ref := by
  obtain ⟨trace,eq,reports⟩ := bindings ok reach
  cases Option.some.inj (eq.symm.trans done)
  obtain ⟨r,_,_,links,_,same,_⟩ := reports a.first (by simp [ThorFrontUnified.reports])
  obtain ⟨_,_,x,y,_⟩ := components ok
  rw [x] at links
  rw [x,y]
  exact ⟨observedOrigin links ((same ref).mpr member),observedOrigin links ((same ref).mpr member)⟩

end ThorFrontOrigin
