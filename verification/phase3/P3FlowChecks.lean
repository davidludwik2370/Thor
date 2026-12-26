import P3BlockSteps

/- Finite witnesses for examples, separate from source semantics. An
   exhausted witness says nothing. A successful witness for all initial
   states gives an invariant only for a deterministic machine. -/
namespace Production.Standard.Flow
open PartC Vetting
set_option autoImplicit false

def endable (h : Heap) (w : Window) : Bool :=
  w.base.offset == 0 && w.mutable &&
  (w.owner.any fun t => h.shared.owners.lookup w.base == some t) &&
  ((h.shared.objects.lookup w.base).any fun v => w.size == v.bits.length) &&
  decide (∀ t ∈ h.shared.loans, ¬sameAllocation t.1 w.base) &&
  decide (∀ t ∈ h.shared.pins, ¬sameAllocation t.1 w.base)

theorem endableIff {h w} : endable h w ↔ Authority.CanEnd h w := by
  unfold endable Authority.CanEnd Window.owns freeOfLoans
  cases w.owner <;> cases h.shared.objects.lookup w.base <;>
    simp [and_assoc]

def permitted (h : Heap) : Access → Bool
  | .read w i n => (readable h w i n).isSome
  | .write w i n => w.mutable && (readable h w i n).isSome
  | .release w | .relocate w | .transfer w => endable h w
  | .indirect target => target.isSome
  | .unsupported => false

theorem permittedIff {h a} : permitted h a ↔ legal h a := by
  cases a <;> simp [permitted,legal,endableIff,Option.isSome_iff_exists]

def passes (h : Heap) (a : Option Access) := a.all (permitted h)

theorem passesIff {h op} : passes h op ↔ ∀ a, op = some a → legal h a := by
  cases op <;> simp [passes,permittedIff]

variable {m : Machine}

def first (q : Config m) := perform m q.1 (m.next q.2 0)

structure Answer where
  output : List Effect
  result : Stop
  shared : Shared
  deriving DecidableEq

def finish : Nat → Config m → Option Answer
  | 0,_ => none
  | n+1,q =>
    match first q with
    | .inl result => some ⟨[],result,q.1.shared⟩
    | .inr e =>
      if passes q.1 e.access then (finish n e.after).map fun endState =>
        {endState with output := e.out.toList ++ endState.output}
      else none

theorem observed {n q ans} (hit : finish (m := m) n q = some ans) :
    Observed (motion m) q (.finite ans.output ans.result ans.shared) := by
  induction n generalizing q ans with
  | zero => contradiction
  | succ n ih =>
    rw [finish] at hit
    split at hit
    · rename_i eq
      cases hit
      exact ⟨_,.nil _,rfl,0,eq⟩
    · rename_i e eq
      split at hit
      · rename_i ok
        obtain ⟨answer,rest,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨r,path,done⟩ := ih rest
        refine ⟨r,Steps.cons (r := e.after) (out := e.out) ?_ path,done⟩
        exact ⟨e,⟨0,eq⟩,fun a act _ => passesIff.mp ok a act,rfl,rfl⟩
      · contradiction

def Fixed (d : Machine) := ∀ s choice, d.next s choice = d.next s 0

theorem invariantFrom {starts : Config m → Prop} (fixed : Fixed m)
    (nonempty : ∃ q, starts q)
    (complete : ∀ q, starts q → ∃ n result, finish n q = some result) :
    Safe (fromStarts m starts) := by
  apply byInvariant (inv := fun q => ∃ n result, finish (m := m) n q = some result)
  refine ⟨nonempty,complete,?_⟩
  rintro q ⟨n,result,hit⟩ site op r ⟨edge,⟨choice,tried⟩,rfl,rfl,rfl⟩
  change Config m at q
  rw [fixed] at tried
  cases n with
  | zero => contradiction
  | succ n =>
    rw [finish,first,tried] at hit
    simp only at hit
    split at hit
    · rename_i ok
      obtain ⟨ans,rest,_⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨passesIff.mp ok,n,ans,rest⟩
    · contradiction

theorem invariant (fixed : Fixed m) (nonempty : ∃ q, Entry m q)
    (complete : ∀ q, Entry m q → ∃ n result, finish n q = some result) :
    Safe (memory m) :=
  invariantFrom (starts := Entry m) fixed nonempty complete

def violation : Nat → Config m → List Site → Option (List Site)
  | 0,_,_ => none
  | n+1,q,hist =>
    match first q with
    | .inl _ => none
    | .inr e =>
      let trace := hist ++ e.site.toList
      if passes q.1 e.access then violation n e.after trace else
        match e.site,e.access with
        | some _,some .unsupported => none
        | some _,some _ => some trace
        | _,_ => none

theorem failed {n} {q : Config m} {trace hist} (path : Vetting.Reach (memory m) q hist)
    (bad : violation (m := m) n q hist = some trace) : Failure (memory m) trace := by
  induction n generalizing q hist with
  | zero => contradiction
  | succ n ih =>
    rw [violation] at bad
    split at bad
    · contradiction
    · rename_i e got
      have tried : Tried m q e := ⟨0,got⟩
      simp only at bad
      split at bad
      · rename_i ok
        exact ih (.next path (site := e.site) (op := e.access)
          ⟨e,tried,rfl,rfl,rfl⟩ (passesIff.mp ok)) bad
      · rename_i no
        cases site : e.site with
        | none => simp [site] at bad
        | some p =>
          cases op : e.access with
          | none => simp [op] at bad
          | some a =>
            have fault : ¬legal q.1 a := fun yes => no (by simp [passes,op,permittedIff,yes])
            refine ⟨q,hist,p,a,e.after,hist,path,⟨e,tried,site,op,rfl⟩,?_,fault,?_,.refl _⟩
            · cases a <;> first | trivial | simp [site,op] at bad
            · cases a <;> simp [site,op] at bad <;> exact bad.symm


-- Once a particular initial control has been selected, changing an
-- unobserved byte string in Shared cannot create a different execution.
-- Control (including the entry choice) itself can still depend on stdin.
def outside (bs : ThorInput.Bytes) (q : Config m) : Config m :=
  ({q.1 with shared.external := bs},q.2)

def adjust (bs : ThorInput.Bytes) (ans : Answer) : Answer :=
  {ans with shared.external := bs}

theorem writeOutside (bs : ThorInput.Bytes) (h : Heap) (w : Window) (i width rhs) :
    (writeWindow width {h with shared.external := bs} w i rhs).getD {h with shared.external := bs} =
    {((writeWindow width h w i rhs).getD h) with shared.external := bs} := by
  have eq : readable {h with shared.external := bs} w i rhs.bits.length =
      readable h w i rhs.bits.length := rfl
  unfold writeWindow
  simp only [eq]
  cases w.mutable <;> cases readable h w i rhs.bits.length <;> rfl

theorem changeStep (bs : ThorInput.Bytes) (q : Config m) :
    first (outside bs q) =
      (first q).map id (fun e => {e with after := outside bs e.after}) := by
  unfold first
  change perform m {q.1 with shared.external := bs} (m.next q.2 0) = _
  cases m.next q.2 0 <;> first | rfl | simp [perform,writeOutside,outside]

theorem changeInput (bs : ThorInput.Bytes) (n) (q : Config m) :
    finish n (outside bs q) = (finish n q).map (adjust bs) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [finish,finish,changeStep]
    cases first q with
    | inl => rfl
    | inr e =>
      have eq : passes (outside bs q).1 e.access = passes q.1 e.access := by
        unfold passes
        cases e.access with
        | none => rfl
        | some a => cases a <;> rfl
      simp only [Sum.map,Sum.elim,Function.comp_apply,eq]
      split
      · rw [ih]; cases finish n e.after <;> rfl
      · rfl


-- For deterministic control a completed path rules out other finite
-- results, silent divergence and infinite output. The proof for
-- infinite output uses a single longer prefix of a coherent run.
theorem deterministic (fixed : Fixed m) : Deterministic (motion m) := by
  have only {q : Config m} {e} (hit : Tried m q e) : first q = .inr e := by
    obtain ⟨n,h⟩ := hit
    rw [fixed] at h
    exact h
  intro q a b l r
  cases a <;> cases b
  · obtain ⟨_,hit,_,rfl,rfl⟩ := l
    obtain ⟨_,also,_,rfl,rfl⟩ := r
    cases Sum.inr.inj ((only hit).symm.trans (only also))
    rfl
  · obtain ⟨_,hit,_⟩ := l
    obtain ⟨_,_,stop⟩ := r
    rw [fixed] at stop
    have no := (only hit).symm.trans stop
    contradiction
  · obtain ⟨_,_,stop⟩ := l
    obtain ⟨_,hit,_⟩ := r
    rw [fixed] at stop
    have no := (only hit).symm.trans stop
    contradiction
  · obtain ⟨rfl,_,stop⟩ := l
    obtain ⟨rfl,_,stop'⟩ := r
    rw [fixed] at stop stop'
    cases Sum.inl.inj (stop.symm.trans stop')
    rfl

variable {S : Type} {sys : Dynamics S} {q r : S}
variable {es : List Effect} {reason : Stop} {shared : Shared}

theorem beforeHalt (unique : Deterministic sys) (path : Steps sys q es r)
    (stop : sys r (.halt reason shared)) {events last} (other : Steps sys q events last) :
    ∃ rest, es = events ++ rest ∧ Steps sys last rest r := by
  induction path generalizing events last with
  | nil =>
    cases other with
    | nil => exact ⟨[],rfl,.nil _⟩
    | cons moved _ => cases unique _ _ _ stop moved
  | cons first rest ih =>
    cases other with
    | nil => exact ⟨_,rfl,.cons first rest⟩
    | cons moved tail =>
      cases unique _ _ _ first moved
      obtain ⟨xs,eq,suffixPath⟩ := ih stop tail
      exact ⟨_,by rw [eq,List.append_assoc],suffixPath⟩

theorem onlyResult (unique : Deterministic sys) (path : Steps sys q es r)
    (stop : sys r (.halt reason shared)) {o} (actual : Observed sys q o) :
    o = .finite es reason shared := by
  cases o with
  | finite _ _ _ =>
    obtain ⟨_,other,done⟩ := actual
    obtain ⟨_,eq,rest⟩ := beforeHalt unique path stop other
    cases rest with
    | nil =>
      cases unique _ _ _ stop done
      rw [eq,List.append_nil]
    | cons moved _ => cases unique _ _ _ done moved
  | silent _ =>
    obtain ⟨_,other,silent⟩ := actual
    obtain ⟨_,_,rest⟩ := beforeHalt unique path stop other
    obtain ⟨_,eq,_⟩ := silentStep unique (silentSuffix unique silent rest).2 stop
    contradiction
  | infinite _ =>
    obtain ⟨_,every⟩ := coherentPrefixes actual
    obtain ⟨_,eq,_⟩ := beforeHalt unique path stop (every (es.length+1))
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_map,List.length_range] at len
    omega

theorem exclusive {n state ans o} (fixed : Fixed m)
    (hit : finish (m := m) n state = some ans)
    (actual : Allows m state o) :
    o = .finite ans.output ans.result ans.shared := by
  obtain ⟨_,steps,stop⟩ := observed hit
  -- A successful deterministic computation supplies its own invariant.
  -- It need not be a physically valid stdin to prove this local lemma.
  have safe := invariantFrom (starts := fun q => q = state) fixed ⟨_,rfl⟩
    (fun q eq => ⟨n,ans,eq.symm ▸ hit⟩)
  exact onlyResult (deterministic fixed) steps stop ((soundStartup m safe rfl).mp actual)

end Production.Standard.Flow
