import ThorIndexState

/- Per-path semantics of the Mac publisher under stable directory bindings
   and one publisher per destination. Account for interruptions between
   atomic operations, not a power-loss guarantee. Non-owned entries are
   preserved unless requested by the new build. -/
namespace ThorIndexPublish
open ThorInput ThorIndexProduction ThorIndexDelivery ThorIndexSource ThorIndexOdin ThorIndex
open ThorIndexBytes (Example raw returned)
open ThorEvaluation (Calls)

abbrev Files := Bytes → Option Bytes
abbrev Domain := Bytes → Bool

structure Disk where
  files : Files
  owned : Domain

inductive Outcome where
  | collision | writeFailure | renameFailure | replaced
  deriving DecidableEq

def staged (before temp : Option Bytes) (data : Bytes) :
    Outcome → Option Bytes × Option Bytes
  | .collision => (before,temp)
  | .writeFailure | .renameFailure => (before,none)
  | .replaced => (some data,none)

theorem atomic (old tmp data outcome) :
    (staged old tmp data outcome).1 = (if outcome = .replaced then some data else old) ∧
    (outcome = .collision → (staged old tmp data outcome).2 = tmp) := by
  cases outcome <;> simp [staged]

def requested (want : Files) : Domain := fun p => (want p).isSome
def pending (d : Disk) (want : Files) : Domain :=
  fun p => requested want p || d.owned p

-- A mask over-approximates every prefix of the ordered writes followed
-- by the obsolete-file removals. Only paths in the union can change.
def between (d : Disk) (want : Files) (done : Domain) : Disk where
  owned := pending d want
  files := fun p =>
    if pending d want p && done p then
      match want p with
      | some data => (staged (d.files p) none data .replaced).1
      | none => none
    else d.files p

def publish (d : Disk) (want : Files) : Disk :=
  {between d want (fun _ => true) with owned := requested want}

theorem complete (d want p) :
    (publish d want).files p =
      if d.owned p then want p else (want p).orElse fun _ => d.files p := by
  cases h : want p <;> cases h' : d.owned p <;>
    simp [publish,between,pending,requested,h,h',staged]

theorem outside (d want mask p) (a : d.owned p = false) (b : want p = none) :
    (between d want mask).files p = d.files p ∧
    (between d want mask).owned p = false ∧ (publish d want).files p = d.files p := by
  simp [between,pending,requested,a,b,complete]

-- No unmanaged file inside the generated Odin namespace. The caller
-- chooses this domain, e.g. all active .odin paths in a package.
def Tracked (scope : Domain) (d : Disk) :=
  ∀ p, scope p = true → d.owned p = false → d.files p = none

theorem interrupted {scope d} (h : Tracked scope d) (want mask) :
    Tracked scope (between d want mask) := by
  intro p inside unowned
  change (requested want p || d.owned p) = false at unowned
  simp only [Bool.or_eq_false_iff] at unowned
  simp [between,pending,unowned.1,unowned.2,h p inside unowned.2]

theorem exact_files {scope d} (h : Tracked scope d) (want p) (inside : scope p = true) :
    (publish d want).files p = want p := by
  rw [complete]
  cases owned : d.owned p with
  | true => rfl
  | false => cases e : want p <;> simp [h p inside owned]

theorem tracked_after {scope d} (h : Tracked scope d) (want) :
    Tracked scope (publish d want) := by
  intro p inside free
  rw [exact_files h want p inside]
  change (want p).isSome = false at free
  simpa using free

-- Start at a fresh destination in the chosen domain. Allow different
-- builds, a mixture of completed and partial attempts, and any number
-- of retries. Failure before the first manifest leaves the disk alone.
inductive History (scope : Domain) : Disk → Prop
  | start (d : Disk) (clean : ∀ p, scope p = true → d.files p = none) : History scope d
  | stop {d} (prior : History scope d) (want : Files) (mask : Domain) :
      History scope (between d want mask)
  | finish {d} (prior : History scope d) (want : Files) :
      History scope (publish d want)

theorem retained {scope d} (h : History scope d) : Tracked scope d := by
  induction h with
  | start d clean => exact fun p hp _ => clean p hp
  | stop _ want mask ih => exact interrupted ih want mask
  | finish _ want ih => exact tracked_after ih want

theorem retry {scope d} (h : History scope d) (want : Files) :
    (publish d want).owned = requested want ∧
      ∀ p, scope p = true → (publish d want).files p = want p :=
  ⟨rfl,exact_files (retained h) want⟩

-- The previous ordering forgot the obsolete name even before the first
-- output write. A retry with no such output could not discover it.
theorem lost_on_early_commit (old : Bytes) :
    let empty : Files := fun _ => none
    let bad : Disk := ⟨fun _ => some old,requested empty⟩
    (publish bad empty).files [] = some old := by rfl

def package (scope : Domain) (file out : Bytes) (other : Files) : Files :=
  fun p => if p = file then some out else if scope p then none else other p

def build (cfg : Options) (store : Store) (src : Bytes) (salt path : String)
    (scope : Domain) (file : Bytes) (other : Files) (d : Disk) : Option Disk :=
  (ThorIndexState.compile cfg store src salt path).map
    (fun out => publish d (package scope file out other))

-- Every execution here begins with a source, cache histories and prior
-- publications, never a successful resolver, output or validator premise.
theorem delivered (cfg store) (e : Example) (salt path : String)
    {scope d} (past : History scope d) (file : Bytes) (active : scope file = true)
    (other : Files) (f : Calls) (k : Int → Work α) :
    ∃ disk out t, build cfg store (raw e) salt path scope file other d = some disk ∧
      disk.files file = some out ∧
      (∀ p, scope p = true → p ≠ file → disk.files p = none) ∧
      throughRaw cfg store ThorIndexProtocol.make ThorIndexProtocol.decode (raw e) salt path =
        some out ∧
      out = ThorIndexBytes.output e salt path ∧
      returned (raw e) = some t ∧ TypedResult (raw e) t ∧
      readFile (raw e) (expected e) salt path out = some t ∧
      after (execute f t) k = after (lift (ThorEvaluation.evaluate .checked f t)) k := by
  obtain ⟨out,t,prod,image,compiled,res,typed,read,meaning⟩ :=
    composed cfg store ThorIndexProtocol.make ThorIndexProtocol.decode e salt path f k
      (ThorIndexProtocol.cold _ _ e)
  have same := (ThorIndexState.emitted cfg store e salt path).trans
    ((total e salt path).symm.trans compiled)
  refine ⟨publish d (package scope file out other),out,t,?_,?_,?_,prod,image,res,typed,read,meaning⟩
  · rw [build,same]; rfl
  · rw [exact_files (retained past) _ _ active]; simp [package]
  · intro p hp diff
    rw [exact_files (retained past) _ _ hp]; simp [package,hp,diff]

end ThorIndexPublish
