import P3Reference

/- Runtime part of the source standard. Source instructions do not receive
   the heap. All heap traffic goes through the interpreter. The very same
   attempted instruction is used for runtime observations and vet. -/
namespace Production.Standard.Flow
open PartC Vetting
set_option autoImplicit false

-- Control can include arbitrary saved frames, suspended computations,
-- environments, scheduler state and closures. A choice is made afresh
-- at every step. An allocation failure is a separate control branch.
inductive Instruction (S : Type) where
  | stop (result : Stop)
  | advance (atSite : Option Site) (out : Option Effect) (next : S)
  | allocate (site : Site) (slot ticket : Nat) (contents : Value) (next : Window → S)
  | load (site : Site) (fromView : Window) (offset length : Nat) (ty : String) (next : Value → S)
  | store (site : Site) (toView : Window) (offset : Nat) (rhs : Value) (next : S)
  | release (site : Site) (owner : Window) (next : S)
  | relocate (site : Site) (owner : Window) (slot ticket : Nat) (contents : Value) (next : Window → S)
  | transfer (site : Site) (owner : Window) (next : Window → S)
  | indirect (site : Site) (target : Option Site) (next : S)
  -- The externally specified trace still applies on an opaque edge.
  -- It cannot earn a safety proof or witness a definite bad access.
  | opaque (site : Site) (out : Option Effect) (next : S)

structure Machine where
  Control : Type
  pointerBytes : Nat
  positive : 0 < pointerBytes
  start : Context → Option Control
  next : Control → Nat → Instruction Control

abbrev Config (m : Machine) := Heap × m.Control
structure Move (m : Machine) where
  site : Option Site
  access : Option Access
  out : Option Effect
  after : Config m

-- A transfer changes the ticket on the same object. The authorization
-- check is made before the successor can use the new ticket.
def reissue (h : Heap) (r : Ref) (ticket : Nat) : Heap :=
  {h with shared := {h.shared with owners := (r,ticket+1)::h.shared.owners.filter (·.1 != r)}}

def successor (w : Window) (ticket : Nat) := {w with owner := some (ticket+1)}

variable (m : Machine)

-- For an illegal read/write the successor is a dummy. No such edge
-- may advance a defined execution or a feasible vet prefix.
def perform (h : Heap) : Instruction m.Control → Stop ⊕ Move m
  | .stop result => .inl result
  | .advance site out next => .inr ⟨site,none,out,h,next⟩
  | .allocate p slot ticket v next =>
    let (w,k) := claim h slot ticket v
    .inr ⟨some p,none,none,k,next w⟩
  | .load p w i n ty next =>
    let v := match readable h w i n with
      | some (cell,j) => bytesAt m.pointerBytes cell j n ty
      | none => ⟨ty,[],[]⟩
    .inr ⟨some p,some (.read w i n),none,h,next v⟩
  | .store p w i v next =>
    .inr ⟨some p,some (.write w i v.bits.length),none,
      (writeWindow m.pointerBytes h w i v).getD h,next⟩
  | .release p w next =>
    .inr ⟨some p,some (.release w),none,retire h w.base,next⟩
  | .relocate p w slot ticket v next =>
    let (fresh,k) := replaceBlock h w.base slot ticket v
    .inr ⟨some p,some (.relocate w),none,k,next fresh⟩
  | .transfer p w next =>
    let old := w.owner.getD 0
    .inr ⟨some p,some (.transfer w),none,reissue h w.base old,next (successor w old)⟩
  | .indirect p target next => .inr ⟨some p,some (.indirect target),none,h,next⟩
  | .opaque p out next => .inr ⟨some p,some .unsupported,out,h,next⟩

def enter (i : Context) : Option (Config m) :=
  let heap := match i with
    | .start _ s => Authority.enter s []
    | .invoke _ args s => Authority.enter s args
  (m.start i).map (heap,·)

def initial (args : List String) (stdin : ThorInput.Bytes) : Context :=
  .start args ⟨[],[],[],[],[],stdin⟩

-- The mathematical byte type uses Nat. An unrepresentable stdin
-- cannot justify a verdict, even if the machine has a branch for it.
def Entry (q : Config m) :=
  ∃ args stdin, Scope.bytes stdin ∧ enter m (initial args stdin) = some q

theorem emptyInput : Scope.bytes [] := by simp [Scope.bytes]

def Tried (q : Config m) (e : Move m) :=
  ∃ n, perform m q.1 (m.next q.2 n) = .inr e

def fromStarts (starts : Config m → Prop) : Vetting.Source where
  State := Config m
  initial := starts
  heap := Prod.fst
  step q site access r := ∃ e, Tried m q e ∧ e.site = site ∧ e.access = access ∧ e.after = r

def memory := fromStarts m (Entry m)

def Allowed {d : Machine} (q : Config d) (e : Move d) :=
  ∀ a, e.access = some a → known a → legal q.1 a

def motion : Dynamics (Config m) := fun q action =>
  match action with
  | .halt result shared =>
    shared = q.1.shared ∧ ∃ n, perform m q.1 (m.next q.2 n) = .inl result
  | .advance out r =>
    ∃ e, Tried m q e ∧ Allowed q e ∧ e.out = out ∧ e.after = r

-- Undefined accesses impose no new result after the fault. They
-- cannot retroactively erase earlier observable actions.
def begins (es : List Effect) : Observation → Prop
  | .finite more _ _ | .silent more => es <+: more
  | .infinite events => (List.range es.length).map events = es

def Fault (q : Config m) := ∃ e, Tried m q e ∧ ¬Allowed q e

def Allows (q : Config m) (o : Observation) :=
  Observed (motion m) q o ∨
  ∃ r es, Steps (motion m) q es r ∧ Fault m r ∧ begins es o

-- Reachability is derived, never chosen in addition to the behavior.
def behavior (abi : Public) (required : Context → Observation → Prop)
    (host : List Effect) : Behavior where
  publicNames := abi
  permits i := (enter m i).isSome
  may i o := ∃ q, enter m i = some q ∧ Allows m q o
  must i o := required i o ∧ ∃ q, enter m i = some q ∧ Observed (motion m) q o
  host es := es = host
  memory := memory m

theorem mustAllowed {abi obligations es i o}
    (req : (behavior m abi obligations es).must i o) :
    (behavior m abi obligations es).may i o :=
  let ⟨_,q,entry,ran⟩ := req
  ⟨q,entry,.inl ran⟩

-- The trace tracked by vet comes from an actual run, with no
-- intervening invalid accesses. Silent transitions are preserved.
theorem prefixFeasible {q : (memory m).State} {trace}
    (reached : Vetting.Reach (memory m) q trace) :
    ∃ start es, Entry m start ∧ Steps (motion m) start es q := by
  induction reached with
  | start init => exact ⟨_,[],init,.nil _⟩
  | next prior step good ih =>
    obtain ⟨s,es,entry,past⟩ := ih
    obtain ⟨e,tried,rfl,rfl,rfl⟩ := step
    have last : Steps (motion m) _ (e.out.toList ++ []) e.after :=
      Steps.cons (out := e.out) (s := e.after) (r := e.after) (m := motion m)
        ⟨e,tried,fun a h _ => good a h,rfl,rfl⟩ (.nil _)
    exact ⟨s,_,entry,stepsTrans past last⟩

theorem actualFailure {trace} (bad : Failure (memory m) trace) :
    ∃ start es q, Entry m start ∧ Steps (motion m) start es q ∧ Fault m q := by
  obtain ⟨q,_,_,a,_,_,prior,⟨e,tried,_,act,_⟩,yes,no,_⟩ := bad
  obtain ⟨s,es,entry,past⟩ := prefixFeasible m prior
  exact ⟨s,es,q,entry,past,e,tried,fun h => no (h a act yes)⟩

-- Conversely, if vet claims safety it covers every defined startup
-- prefix, including opaque operations, skipped arms and finalizers.
variable {starts : Config m → Prop}

theorem covers {q r : Config m} {es trace} (safe : Safe (fromStarts m starts))
    (start : Vetting.Reach (fromStarts m starts) q trace) (steps : Steps (motion m) q es r) :
    ∃ more, Vetting.Reach (fromStarts m starts) r (trace ++ more) := by
  induction steps generalizing trace with
  | nil => exact ⟨[],by simpa⟩
  | cons edge _ ih =>
    obtain ⟨e,tried,_,rfl,rfl⟩ := edge
    have next := Vetting.Reach.next (s := fromStarts m starts) start
      (site := e.site) (op := e.access) (r := e.after) ⟨e,tried,rfl,rfl,rfl⟩
      (fun a eq => safe.2 _ _ start _ _ _ ⟨e,tried,rfl,eq,rfl⟩)
    obtain ⟨extra,ok⟩ := ih next
    exact ⟨e.site.toList ++ extra,by rwa [← List.append_assoc]⟩

theorem noFault {q r : Config m} {es} (safe : Safe (fromStarts m starts))
    (entry : starts q) (steps : Steps (motion m) q es r) : ¬Fault m r := by
  obtain ⟨_,path⟩ := covers m safe (.start entry) steps
  rintro ⟨e,tried,no⟩
  exact no fun a eq _ => safe.2 _ _ path _ _ _ ⟨e,tried,rfl,eq,rfl⟩

theorem soundStartup {q o} (safe : Safe (fromStarts m starts)) (entry : starts q) :
    Allows m q o ↔ Observed (motion m) q o := by
  refine ⟨fun h => ?_,Or.inl⟩
  rcases h with ok | ⟨_,_,past,bad,_⟩
  · exact ok
  · exact (noFault m safe entry past bad).elim

end Production.Standard.Flow
