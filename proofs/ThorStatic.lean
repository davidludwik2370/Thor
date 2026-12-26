import ThorChecks
import ThorUnwind

namespace ThorStatic
open ThorDuties ThorChecks ThorLifetime

/- Source statements attach to the effective policy of their lexical
   location. Native type projections are never part of the runtime list. -/
structure Step where
  scope : Override
  site : Site
  cmd : Cmd
  deriving Repr

def required (cmd : Cmd) : Step := ⟨{},.required,cmd⟩

def project (flags : Policy) (file proc : Override) (xs : List Step) :=
  xs.filterMap fun s =>
    let p := effective flags file proc s.scope
    if runs p s.site then some (p,s.cmd) else none

def nativeAt (flags p : Policy) : List Step → List (Policy × Cmd)
  | [] => []
  | s::rest =>
    let tail := nativeAt flags p rest
    let op := (limit flags (applyScope p s.scope),s.cmd)
    match s.site with
    | .required => op::tail
    | .typeOnly => tail
    | .assertion => if flags.assertions then op::tail else tail

def native (flags : Policy) := nativeAt flags flags

theorem required_steps (flags : Policy) (xs : List Cmd) :
    (native flags (xs.map required)).map Prod.snd = xs := by
  unfold native
  induction xs <;> simp_all only [List.map_nil,List.map_cons,required,nativeAt]

theorem policies (flags f d xs) :
    nativeAt flags (applyScope (applyScope flags f) d) xs = project flags f d xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | mk o kind cmd =>
      cases kind <;> simp only [nativeAt,ih] <;> cases h : flags.assertions <;>
        simp [project,effective,limit,applyScope,runs,h]

-- One logical call. The continuation below is the branch actually
-- selected by the returned status. No source names remain unresolved.
structure Frame where
  prior : List Cmd
  arg : Nat
  dst : Nat
  len : Nat
  rows : List Nat := []
  afterCall : List Cmd := []
  overlap : Bool := false
  deriving Repr

def inspect (f : Frame) : Option Entry := do
  let (s,h) ← run false id id f.prior {} blank
  let empty := (s.slots.lookup f.dst).isNone
  let some v := s.slots.lookup f.arg | return ⟨0,false,false,false,empty,[],[]⟩
  let pending := s.pending.any fun (x,_) => (s.slots.lookup x).any (·.ticket == v.ticket)
  return ⟨v.ticket,(ThorLive.payload h v).isSome,(ThorLive.owner h v).isSome,pending,empty,[],if f.overlap then [v.ticket] else []⟩

def access (arg : Nat) : Access → Cmd
  | .read i => .read arg i
  | .write i v => .write arg i v

def dropRows (rows : List Nat) := rows.map (fun i => Cmd.release i 0)

theorem drained (rows : List Nat) (outer : Nat) (distinct : rows.Nodup) (separate : outer ∉ rows) :
    (dropRows rows).Nodup ∧ Cmd.release outer 0 ∉ dropRows rows ∧
    ∀ i, Cmd.release i 0 ∈ dropRows rows ↔ i ∈ rows := by
  refine ⟨List.Pairwise.map (fun i => Cmd.release i 0) (fun _ _ h eq => h (by injection eq)) distinct,?_,?_⟩
  all_goals simp [dropRows,separate]

def effectOps (f : Frame) (last : End) : Effect → List Cmd
  | .keep => []
  | .free => [.release f.arg 0]
  | .insert | .move => [.move f.dst f.arg]
  | .rows => dropRows f.rows
  | .fresh => match last with
    | .fresh n => [.make f.dst 0 (List.replicate n 0)]
    | _ => []
  | .view => [.slice f.dst f.arg (match last with | .window n => n | _ => 0) f.len true]

def concrete (f : Frame) (path : Path) (e : Effect) :=
  f.prior ++ path.touches.map (access f.arg) ++ effectOps f path.last e ++ f.afterCall

-- The unannotated body determines its possible storage interpretations.
-- In particular returning an unchanged header has the same actual bytes
-- whether it is lent or handed off. The caller must support the chosen one.
def erased (f : Frame) (path : Path) :=
  (witness path.last).map (concrete f path)

def source (f : Frame) (c : Claim) (path : Path) :=
  (promise c path.reply).map (concrete f path)

theorem erase {c path} (ok : Meets c path) (f) :
    ∃ ops ∈ erased f path, source f c path = some ops := by
  obtain ⟨_,e,h,mem⟩ := ok
  exact ⟨_,List.mem_map_of_mem mem,by simp [source,h]⟩

-- A movement of ownership changes the generation ledger, not the
-- underlying header copy. Erase that distinction only at the ABI boundary.
def physical (f : Frame) : Cmd → Cmd
  | .move dst src => .slice dst src 0 f.len true
  | cmd => cmd

theorem same_header {f path x y}
    (a : x ∈ erased f path) (b : y ∈ erased f path) :
    x.map (physical f) = y.map (physical f) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
  have eq : (effectOps f path.last i).map (physical f) =
      (effectOps f path.last j).map (physical f) := by
    cases h : path.last <;> simp [h,witness] at hi hj <;>
      first | rw [hi,hj] | (rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rfl)
  simp only [concrete,List.map_append,eq]

structure Call where
  choice : Nat
  frame : Frame
  deriving Repr

structure Program where
  decl : Option Decl := none
  invocation : Option Call := none
  plain : List Cmd := []
  tasks : List Task := []
  shared : Option (List Op) := none
  deriving Repr

def code (p : Program) : Option (List Cmd) := do
  let some call := p.invocation | return p.plain
  let d ← p.decl
  let path ← d.paths[call.choice]?
  source call.frame d.claim path

def options (p : Program) (k : Call) :=
  match p.decl, inspect k.frame with
  | none,_ => some Issue.missing
  | _,none => some .lifetime
  | some d,some a => entry d.claim a

theorem at_entry (p k) : options p k = none ↔
    ∃ d a, p.decl = some d ∧ inspect k.frame = some a ∧ entry d.claim a = none := by
  unfold options
  cases p.decl <;> cases inspect k.frame <;> simp

def checks (p : Program) : Option Issue :=
  (if workers [] p.tasks then none else some Issue.capture).or
    ((p.shared.bind fun xs => if tickets VetTickets.initial xs then none else some .ticket).or
      ((p.decl.bind fun d => validate d p.invocation.isSome).or (p.invocation.bind (options p))))

def failure (p : Program) : Option Issue :=
  match checks p,code p with
  | some i,_ => some i
  | _,none => some .missing
  | none,some ops =>
    if (clean ops).isSome then none
    else if (finish false id id ops).isNone then some .lifetime else some .outstanding

def Sound (p : Program) : Prop :=
  workers [] p.tasks = true ∧
  (∀ xs, p.shared = some xs → tickets VetTickets.initial xs = true) ∧
  (∀ d, p.decl = some d → validate d p.invocation.isSome = none) ∧
  (∀ k, p.invocation = some k → ∃ d a, p.decl = some d ∧ inspect k.frame = some a ∧
    entry d.claim a = none) ∧
  ∃ ops s, code p = some ops ∧ clean ops = some s

theorem decision (p) : failure p = none ↔ Sound p := by
  unfold Sound failure
  have ic : checks p = none ↔
      workers [] p.tasks = true ∧ (∀ xs, p.shared = some xs → tickets VetTickets.initial xs = true) ∧
      (∀ d, p.decl = some d → validate d p.invocation.isSome = none) ∧
      (∀ k, p.invocation = some k → ∃ d a, p.decl = some d ∧ inspect k.frame = some a ∧
        entry d.claim a = none) := by
    simp only [checks,Option.or_eq_none_iff,Option.bind_eq_none_iff,at_entry,branch]
    simp
  simp only [← and_assoc] at ic
  simp only [← and_assoc,← ic]
  cases checks p <;> cases code p <;> simp [branch]
  rename_i ops
  cases clean ops <;> simp

theorem diagnostic (p) : (∃ i, failure p = some i) ↔ ¬ Sound p := by
  rw [← decision]
  cases failure p <;> simp

theorem at_call {p k} (ok : Sound p) (called : p.invocation = some k) :
    ∃ d path a ops, p.decl = some d ∧ d.paths[k.choice]? = some path ∧
    inspect k.frame = some a ∧ entry d.claim a = none ∧ Meets d.claim path ∧
    code p = some ops ∧ ops ∈ erased k.frame path := by
  obtain ⟨_,_,body,calls,ops,s,eq,_⟩ := ok
  obtain ⟨d,a,hd,ha,entryOK⟩ := calls _ called
  have resolved := eq
  simp [code,called,hd,Option.bind_eq_some_iff] at resolved
  obtain ⟨path,selected,plan⟩ := resolved
  have yes := ((declaration ..).mp (body _ hd)).2.2.2 path (List.mem_of_getElem? selected)
  obtain ⟨_,mem,found⟩ := erase yes k.frame
  rw [plan] at found
  cases found
  exact ⟨d,path,a,ops,hd,selected,ha,entryOK,yes,eq,mem⟩

-- Same input and settings on both sides. An unchecked flag never makes
-- a failed address resolution into a proof of successful evaluation.
theorem preserved {p} (ok : Sound p) :
    ∃ ops s, code p = some ops ∧ ThorUnwind.leave ops = some (s,blank) ∧
    ∀ flags r, finish true (ThorLive.observe r) (ThorLive.translate r)
      ((native flags (ops.map required)).map Prod.snd) = some (s,blank) := by
  obtain ⟨ops,s,eq,h⟩ := ok.2.2.2.2
  refine ⟨ops,s,eq,?_,?_⟩
  · rw [ThorUnwind.deferred]
    exact (no_remainder h).1
  · intro flags r
    rw [required_steps]
    exact (no_remainder h).2 r

end ThorStatic
