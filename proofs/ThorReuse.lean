import ThorFresh

/- Abstract machine for checked reuse. The manifest is structural, with
   complete source bytes and resource observations (including absence).
   The transport may supply ANY answer, even after a torn publication. -/
namespace ThorReuse
open ThorFresh
open ThorInput (Bytes)
open ThorSemantics (Mode)

structure Env where
  mode : Mode
  debug : Bool
  target : Bytes
  host : Bytes
  flags : List Bytes
  tools : List Bytes
  schema : Nat
  deriving DecidableEq

structure Unit where
  path : Bytes
  code : Bytes
  imports : List Bytes
  resources : List Bytes
  deriving DecidableEq

abbrev Files := List (Bytes × Option Bytes)

structure Inputs where
  env : Env
  units : List Unit
  files : Files
  job : Job
  deriving DecidableEq

-- A conservative inventory may include more than the minimum selected inputs.
-- Check closure locally, then prove coverage at arbitrary import depth.
def covered (i : Inputs) :=
  let names := i.units.map Unit.path
  let paths := i.files.map Prod.fst
  decide names.Nodup && decide paths.Nodup &&
    i.units.all (fun u => u.imports.all names.contains && u.resources.all paths.contains)

inductive Reached (i : Inputs) (root : Bytes) : Bytes → Prop where
  | start : Reached i root root
  | edge {u : Unit} {v : Bytes} : Reached i root u.path → u ∈ i.units →
      v ∈ u.imports → Reached i root v

theorem transitive {i : Inputs} {root path : Bytes} (ok : covered i)
    (first : root ∈ i.units.map Unit.path) (used : Reached i root path) :
    ∃ u ∈ i.units, u.path = path ∧
      ∀ r ∈ u.resources, ∃ v, (r,v) ∈ i.files := by
  simp [covered,List.all_eq_true] at ok
  have seen : path ∈ i.units.map Unit.path := by
    cases used with
    | start => exact first
    | edge _ hu hv => exact List.mem_map.mpr ((ok.2 _ hu).1 _ hv)
  obtain ⟨u,hu,e⟩ := List.mem_map.mp seen
  refine ⟨u,hu,e,fun r hr => ?_⟩
  exact (ok.2 u hu).2 r hr

def fresh (i : Inputs) := source i.job i.env.debug i.env.mode
def derive (i : Inputs) := evaluate i.job i.env.debug i.env.mode

structure Record where
  key : Inputs
  packet : Bytes

-- Do not deserialize arbitrary cached bytes into live headers. The typed
-- candidate comes from the current inputs, then its canonical contents
-- must match exactly. A residual, unsupported or failed computation misses.
def check (i : Inputs) (r : Record) : Option Value :=
  match derive i with
  | .folded v => if covered i && i.env.target == i.env.host && decide (i = r.key) &&
      r.packet == wire v then some v else none
  | _ => none

theorem valid {i : Inputs} {r : Record} {v : Value} (h : check i r = some v) :
    covered i ∧ i.env.target = i.env.host ∧ r.key = i ∧
      fresh i = .folded v ∧ r.packet = wire v := by
  unfold check at h
  cases e : derive i <;> simp [e] at h
  obtain ⟨⟨⟨⟨ok,host⟩,key⟩,packet⟩,rfl⟩ := h
  exact ⟨ok,host,key.symm,by simpa [derive,fresh,replay] using e,packet⟩

theorem invalid {i : Inputs} {r : Record}
    (bad : r.key ≠ i ∨ ∀ v, fresh i = .folded v → r.packet ≠ wire v) :
    check i r = none := by
  cases e : check i r with
  | none => rfl
  | some v =>
    obtain ⟨_,_,k,done,p⟩ := valid e
    exact (bad.elim (· k) (fun h => h _ done p)).elim

theorem observed {i : Inputs} {r : Record} {v : Value} (hit : check i r = some v)
    {root path : Bytes} (first : root ∈ i.units.map Unit.path)
    (used : Reached i root path) :
    ∃ u ∈ r.key.units, u.path = path ∧
      ∀ a ∈ u.resources, ∃ bytes, (a,bytes) ∈ i.files ∧ (a,bytes) ∈ r.key.files := by
  obtain ⟨ok,_,key,_⟩ := valid hit
  rw [key]
  obtain ⟨u,hu,e,assets⟩ := transitive ok first used
  refine ⟨u,hu,e,fun a ha => ?_⟩
  obtain ⟨b,h⟩ := assets a ha
  exact ⟨b,h,h⟩

def use (i : Inputs) (candidate : Option Record) :=
  match candidate.bind (check i) with
  | some v => Result.folded v
  | none => derive i

theorem cold (i : Inputs) : derive i = fresh i := replay ..

-- A hit is attainable for every admitted folded result, including the
-- first evaluation. Equality of the key alone is never sufficient.
theorem publishable {i : Inputs} {v : Value} (ok : covered i)
    (host : i.env.target = i.env.host) (done : fresh i = .folded v) :
    check i ⟨i,wire v⟩ = some v := by
  simp [check,cold,done,ok,host]

theorem warm (i : Inputs) (candidate : Option Record) : use i candidate = fresh i := by
  unfold use
  split
  · rename_i v h
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp h
    exact (valid hit).2.2.2.1.symm
  · exact cold i

-- Writers prepare private records, commit or abandon them. Reads observe
-- the current slot. A damaged transport can replace it with arbitrary data.
structure Store where
  staging : List (Nat × Record) := []
  slot : Option Record := none

inductive Event where
  | beginWrite (id : Nat) (r : Record)
  | interrupt (id : Nat)
  | publish (id : Nat)
  | replace (r : Option Record)
  | read (i : Inputs)

def step (s : Store) : Event → Store
  | .beginWrite id r => {s with staging := (id,r)::s.staging.filter (·.1 != id)}
  | .interrupt id => {s with staging := s.staging.filter (·.1 != id)}
  | .publish id => { staging := s.staging.filter (·.1 != id), slot := (s.staging.lookup id).or s.slot }
  | .replace r => {s with slot := r}
  | .read _ => s

def trace (reuse : Bool) (s : Store) : List Event → List Result
  | [] => []
  | e::es =>
    let tail := trace reuse (step s e) es
    match e with
    | .read i => (if reuse then use i s.slot else fresh i)::tail
    | _ => tail

theorem interleaved (es : List Event) (s : Store) : trace true s es = trace false s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => cases e <;> simp [trace,ih,warm]

theorem restored {i : Inputs} {r : Record} {v : Value} (hit : check i r = some v) (start : Nat) :
    fresh i = .folded v ∧
    let a := restore v start
    let b := restore v (start + ThorStorage.count (storage v))
    ThorStorage.flatten a = storage v ∧ ThorStorage.flatten b = storage v ∧
    (ThorStorage.roots a ++ ThorStorage.roots b).Nodup :=
  ⟨(valid hit).2.2.2.1,separate ..⟩

end ThorReuse
