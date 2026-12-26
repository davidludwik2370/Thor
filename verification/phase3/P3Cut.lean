import PhaseTwo

/- A cut is an obligation on the continuation, not a second syntax
   model. Its inputs are the preceding language, the admissible domain
   and the actual prefix step. It cannot consult the continuation,
   compiler result, final target reader or a certificate.

   A representation used by several requests must serve them all.
   Keep every permitted entry and required choice, intersect allowed
   results on overlapping contexts, and carry every mandatory failure
   back to the relevant origin. Availability on the left of this cut
   is a separate, indispensable obligation. -/
namespace Production.Cut
open PartC
set_option autoImplicit false

variable {X Y Z : Type} (d : Domain X) (s : Language X) (f : Pass X Y)

def From (p : Platform) (y : Y) (x : X) :=
  ∃ a, a.platform = p ∧ d a x ∧ f a x = .done y

def Good (p : Platform) (y : Y) (x : X) := From d f p y x ∧ s.valid p x
def Bad (p : Platform) (y : Y) (x : X) := From d f p y x ∧ s.rejects p x
def Permit (p : Platform) (y : Y) (i : Context) :=
  ∃ x, Good d s f p y x ∧ s.permits p x i
def Common (p : Platform) (y : Y) (i : Context) (o : Observation) :=
  ∀ x, Good d s f p y x → s.permits p x i → s.observes p x i o
def Need (p : Platform) (y : Y) (i : Context) (o : Observation) :=
  ∃ x, Good d s f p y x ∧ s.permits p x i ∧ s.required p x i o
def Consistent (p : Platform) (y : Y) :=
  (∃ x, Good d s f p y x) ∧
  (¬ ∃ x, Bad d s f p y x) ∧
  (∀ x z, Good d s f p y x → Good d s f p y z → s.api p x = s.api p z) ∧
  (∀ i, Permit d s f p y i → ∃ o, Common d s f p y i o) ∧
  (∀ i o, Need d s f p y i o → Common d s f p y i o)

-- Choice is used only for extracting a uniquely determined ABI on
-- consistent states. No other component depends on an arbitrary origin.
noncomputable def signature (p : Platform) (y : Y) : Public := by
  classical
  exact if h : ∃ x, Good d s f p y x then s.api p (Classical.choose h) else ⟨[],[],[],[]⟩

noncomputable def language : Language Y where
  valid := Consistent d s f
  api := signature d s f
  permits := Permit d s f
  observes p y i o := Permit d s f p y i ∧ Common d s f p y i o
  required := Need d s f
  host p y h := ∀ x, Good d s f p y x → s.host p x h
  rejects p y := ∃ x, Bad d s f p y x
  diagnoses p y ds := ∀ x, Bad d s f p y x → s.diagnoses p x ds

variable {d s f} {p : Platform} {y : Y} {x : X}

theorem distinct (ok : (language d s f).valid p y) :
    ¬(language d s f).rejects p y := ok.2.1

theorem signatureAt (ok : Consistent d s f p y) (fromX : Good d s f p y x) :
    (language d s f).api p y = s.api p x := by
  change signature d s f p y = _
  unfold signature
  rw [dite_eq_left ok.1]
  exact ok.2.2.1 _ _ (Classical.choose_spec ok.1) fromX

theorem carries (ok : Consistent d s f p y) (fromX : Good d s f p y x) :
    Preserves s (language d s f) p x y where
  valid := ok
  interface_eq := signatureAt ok fromX
  accepts i h := ⟨x,fromX,h⟩
  progress i h := by
    have permitted : Permit d s f p y i := ⟨x,fromX,h⟩
    obtain ⟨o,all⟩ := ok.2.2.2.1 i permitted
    exact ⟨o,permitted,all⟩
  allowed i h o observed := observed.2 x fromX h
  required i h o required := ⟨x,fromX,h,required⟩
  host _ accepted := accepted x fromX

theorem allOrigins {t : Language Z} {z : Z} (ok : Consistent d s f p y) :
    Preserves (language d s f) t p y z ↔
      ∀ u, Good d s f p y u → Preserves s t p u z := by
  constructor
  · exact fun h _ good => composeSemantics (carries ok good) h
  intro each
  obtain ⟨u,h⟩ := ok.1
  have one := each u h
  constructor
  · constructor
    · exact one.valid
    · exact one.interface_eq.trans (signatureAt ok h).symm
    · rintro i ⟨v,hv,permit⟩
      exact (each v hv).accepts i permit
    · rintro i ⟨v,hv,permit⟩
      exact (each v hv).progress i permit
    · exact fun i permit o run =>
        ⟨permit,fun v hv used => (each v hv).allowed i used o run⟩
  · rintro i _ o ⟨v,hv,permit,need⟩
    exact (each v hv).required i permit o need
  · exact fun _ tr v hv => (each v hv).host _ tr

theorem forces {t : Language Target} {z : Target} (final : FinalLanguage t)
    (present : ∃ u, Good d s f p y u) (noError : ¬∃ u, Bad d s f p y u)
    (each : ∀ u, Good d s f p y u → Preserves s t p u z) :
    Consistent d s f p y := by
  refine ⟨present,noError,?_,?_,?_⟩
  · exact fun u v hu hv => (each u hu).interface_eq.symm.trans (each v hv).interface_eq
  · rintro i ⟨u,hu,permit⟩
    obtain ⟨o,h⟩ := (each u hu).progress i permit
    exact ⟨o,fun v hv ok => (each v hv).allowed i ok o h⟩
  · rintro i o ⟨u,hu,permit,needed⟩ v hv ok
    have step := each u hu
    exact (each v hv).allowed i ok o
      (final.2.2.2 p z i o step.valid (step.accepts i permit) (step.required i permit o needed))

-- Dropping a binding or distinction earlier than the last place it is
-- needed can make it impossible to interpret the common result.
theorem incompatibleABI {z : X} (left : Good d s f p y x) (right : Good d s f p y z)
    (different : s.api p x ≠ s.api p z) : ¬ (language d s f).valid p y :=
  fun h => different (h.2.2.1 _ _ left right)

theorem incompatibleChoice {z : X} {i o}
    (left : Good d s f p y x) (right : Good d s f p y z)
    (l : s.permits p x i) (r : s.permits p z i)
    (needed : s.required p x i o) (forbidden : ¬s.observes p z i o) :
    ¬ (language d s f).valid p y :=
  fun h => forbidden (h.2.2.2.2 i o ⟨x,left,l,needed⟩ z right r)

theorem incompatibleErrors {ds : List Notice} (bad : Bad d s f p y x)
    (wrong : ¬ s.diagnoses p x ds) : ¬ (language d s f).diagnoses p y ds :=
  fun h => wrong (h x bad)

theorem conflicting {z : X} (valid : Good d s f p y x) (bad : Bad d s f p y z) :
    ¬ Law d s (language d s f) f := by
  rintro rule
  obtain ⟨⟨a,rfl,allowed,ran⟩,ok⟩ := valid
  exact distinct (rule.behavior a x y allowed ok ran).valid ⟨z,bad⟩

theorem failed {a : Attempt} (allowed : d a x) (valid : s.valid a.platform x)
    (lost : ¬∃ z, f a x = .done z) : ¬Law d s (language d s f) f :=
  fun h => lost (h.available a x allowed valid)

-- Equivalent proof obligations for a prefix. The left-hand pass must
-- actually return on every valid request. In particular a failed or
-- looping pass cannot establish its own correctness by erasing its cut.
structure Obligations (d : Domain X) (s : Language X) (f : Pass X Y) : Prop where
  produces : ∀ a x, d a x → s.valid a.platform x →
    ∃ y, f a x = .done y ∧ Consistent d s f a.platform y
  rejects : ∀ a x, d a x → s.rejects a.platform x →
    match f a x with
    | .done _ => True
    | .refused ds => ds ≠ [] ∧ s.diagnoses a.platform x ds
    | _ => False

theorem exactLaw :
    Law d s (language d s f) f ↔ Obligations d s f := by
  constructor
  · intro law
    constructor
    · intro a x ok valid
      obtain ⟨v,ran⟩ := law.available a x ok valid
      exact ⟨v,ran,(law.behavior a x v ok valid ran).valid⟩
    · intro a x ok bad
      have out := law.refused a x ok bad
      cases h : f a x <;> rw [h] at out <;> first | trivial | exact out
  · intro spec
    constructor
    · intro a x ok valid
      obtain ⟨v,ran,_⟩ := spec.produces a x ok valid
      exact ⟨v,ran⟩
    · intro a x y ok valid ran
      obtain ⟨v,eq,consistent⟩ := spec.produces a x ok valid
      rw [ran] at eq
      cases eq
      exact carries consistent ⟨⟨a,rfl,ok,ran⟩,valid⟩
    · intro a x ok bad
      have out := spec.rejects a x ok bad
      cases h : f a x <;> rw [h] at out <;> try exact out
      have ref : Bad d s f a.platform _ x := ⟨⟨a,rfl,ok,h⟩,bad⟩
      exact ⟨⟨x,ref⟩,fun _ why => why x ref⟩

theorem liveAtCut (ok : (language d s f).valid p y) :
    ∃ a x, a.platform = p ∧ d a x ∧ s.valid p x ∧ f a x = .done y := by
  obtain ⟨x,⟨a,env,allowed,ran⟩,good⟩ := ok.1
  exact ⟨a,x,env,allowed,good,ran⟩

theorem disjointResults {z : X} {i}
    (left : Good d s f p y x) (right : Good d s f p y z)
    (l : s.permits p x i) (r : s.permits p z i)
    (separate : ∀ o, s.observes p x i o → ¬s.observes p z i o) :
    ¬ (language d s f).valid p y := by
  intro ok
  obtain ⟨o,all⟩ := ok.2.2.2.1 i ⟨x,left,l⟩
  exact separate o (all x left l) (all z right r)

theorem lostHost {trace : List Effect} (h : Good d s f p y x)
    (forbidden : ¬s.host p x trace) : ¬(language d s f).host p y trace :=
  fun offered => forbidden (offered x h)

end Production.Cut
