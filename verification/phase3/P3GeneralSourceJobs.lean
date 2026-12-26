import P3GeneralSourceStartupFaults

namespace Production.Standard.General.Source.Raw.Compile
open PartC (Callee Site Value Shared Effect)
open Process Check
set_option autoImplicit false

-- The request algebra has a gap for missing rules. In particular
-- a helper failure cannot use that gap to request an alternate meaning.
inductive Script where
  | gap
  | finish (leaf : Leaf)
  | request (atUse : Site) (job : Host.Process) (next : List Value → Shared → Script)

def Script.plan (rest : Flow.Plan) : Script → Flow.Plan
  | .gap => rest
  | .finish leaf => leaf.plan
  | .request p job next => .demand .value p job fun vs h => (next vs h).plan rest

def refuse {s cmd} (rs : Body.Rows s cmd) (j : Request) :=
  let unavailable := Script.finish (.invalid ⟨"check","phase-run",j.site,[]⟩ [])
  -- A direct I/O entry fails before argument readiness. An ordinary
  -- call with an explicit runtime operand first fails at that boundary.
  if j.call.direct.isSome && mode cmd != .override && j.args.any barrier then unavailable
  else match ioSite rs j with
    | some p => Script.finish (.invalid ⟨"check","host-io",p,[j.site]⟩ [])
    | none => unavailable

variable {s : Universe} {cmd : Argv.Command}

-- Each transition consumes a distinct source occurrence. No step bound
-- is placed on execution within a job. Only its own result can supply
-- the value substituted at this particular application.
def settle (rs : Body.Rows s cmd) (done : Saved → Script) :
    Nat → List Request → Saved → Script
  | _,[],saved => done saved
  | 0,_::_,_ => .gap
  | n+1,jobs@(_::_),saved =>
    match pick rs saved jobs with
    | none => .gap
    | some j =>
      let later := settle rs done n (remove j jobs)
      match active rs (receipts saved j.owner) j.explicitAt.isSome j.path with
      | none => .gap
      | some false => later saved
      | some true =>
        match policy rs j with
        | .reject => refuse rs j
        | .execute .value =>
          match application rs saved j with
          | none => .gap
          | some q => .request j.site (Flow.work q) fun vs state =>
            match reify j vs state with
            | some x => later ((j.key,[x])::saved)
            | none => .gap
        | _ => .gap

def finishWith (ms : Members s cmd) (main : Callee) (abi : PartC.Public) (saved : Saved) :=
  Script.finish (.executable ⟨.direct (project ms main saved),abi⟩)

def issue (ms : Members s cmd) (main : Callee) (abi : PartC.Public) :=
  settle (allRows ms) (finishWith ms main abi)

-- A written body can serve several constant initializers and runtime.
-- Completed demands use their checked receipts at the same sites.
def pending (saved : Saved) (jobs : List Request) :=
  jobs.filter fun j => (saved.lookup j.key).isNone

theorem pendingAt {j saved jobs} :
    j ∈ pending saved jobs ↔ j ∈ jobs ∧ saved.lookup j.key = none := by
  simp [pending]

def resume (rs : Body.Rows s cmd) (done : Saved → Script) (jobs : List Request) (saved : Saved) :=
  let todo := pending saved jobs
  settle rs done todo.length todo saved

def batch (i : Origins.Prepared) (s : Universe) :
    Option (Callee × Members s (Requests.project i.command) × PartC.Public × List Request) := do
  let (k,ms) ← Startup.prepare s i
  let a := Question.answers (← Question.solve s)
  let abi ← expose a (← i.entries.head?).dir ms
  let rs := allRows ms
  guard (rs.all fun r => r.targets.all fun d =>
    r.proc.head.convention != "contextless" || d.head.convention == "contextless")
  let js ← queued rs
  return (k,ms,abi,js)

-- Calls whose bodies use package cells must remain runtime calls.
-- In particular an aggressive fold cannot silently allocate a second
-- copy of a package or evaluate against a missing closure environment.
def usesStorage (p : Startup.Data.Setup s cmd) (j : Request) :=
  let calls := j.directs.map (·.head.key)
  let uses := Startup.Data.through (allRows p.members) calls
  !(Startup.Data.globals p.initial uses).isEmpty

def pendingBody (p : Startup.Data.Setup s cmd) : Option (List Request) := do
  let jobs ← queued (allRows p.members)
  guard (!jobs.any (fun j => j.explicitAt.isSome && usesStorage p j))
  return jobs.filter fun j => !usesStorage p j

def attachStorage (p : Startup.Data.Setup s cmd) (saved : Saved) :=
  let program := p.program (fun rs => table rs saved)
  Script.finish (.executable ⟨.startup program,p.publicNames⟩)

-- File computations have already been substituted by site. A routine
-- can require its own host work, with exactly the ordinary receipts.
def stored (i : Origins.Prepared) (s : Universe) (saved : Saved) : Script :=
  match Startup.Data.assemble s i with
  | some p =>
    match pendingBody p with
    | some js => resume (allRows p.members) (attachStorage p) js saved
    | none => .gap
  | none =>
    match Startup.Fault.diagnose s i with
    | some (c,cs) => .finish (.invalid c cs)
    | none => .gap

theorem unavailable {i s saved} (fail : Startup.Data.assemble s i = none)
    (unknown : Startup.Fault.diagnose s i = none) :
    stored i s saved = .gap := by simp [stored,fail,unknown]

theorem fromStorage {i s saved} (hit : stored i s saved ≠ .gap) :
    (∃ p js, Startup.Data.assemble s i = some p ∧ pendingBody p = some js ∧
      stored i s saved = resume (allRows p.members) (attachStorage p) js saved ∧
      ∀ j ∈ js, usesStorage p j = false) ∨
    (∃ c cs, Startup.Data.assemble s i = none ∧ Startup.Fault.diagnose s i = some (c,cs) ∧
      stored i s saved = .finish (.invalid c cs)) := by
  unfold stored at *
  split at hit
  case h_2 =>
    rename_i absent
    split at hit <;> try contradiction
    rename_i c cs located
    exact .inr ⟨c,cs,absent,located,rfl⟩
  left
  rename_i p assembled
  split at hit <;> try contradiction
  rename_i js pending
  refine ⟨p,js,assembled,pending,rfl,?_⟩
  simp only [pendingBody,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at pending
  obtain ⟨_,_,_,_,rfl⟩ := pending
  intro j h
  simpa using (List.mem_filter.mp h).2

def script (i : Origins.Prepared) (s : Universe) : Script :=
  match interpret i s with
  | some leaf => .finish leaf
  | none =>
    match batch i s with
    | some (k,ms,abi,js) => issue ms k abi js.length js []
    | none => stored i s []

theorem retains {i s leaf} (unchanged : interpret i s = some leaf) :
    script i s = .finish leaf := by simp [script,unchanged]

theorem selected {i s k ms api js} (staged : batch i s = some (k,ms,api,js)) (new : interpret i s = none) :
    Startup.prepare s i = some (k,ms) ∧
      queued (allRows ms) = some js ∧ script i s = issue ms k api js.length js [] := by
  have eq : script i s = issue ms k api js.length js [] := by rw [script,new]; simp [staged]
  simp only [batch,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at staged
  obtain ⟨⟨_,_⟩,ok,_,_,_,_,_,_,_,_,_,h,rfl,rfl,rfl,rfl⟩ := staged
  exact ⟨ok,h,eq⟩

-- Once an application has started, the regular host result protocol
-- governs failure and divergence, regardless of optional eligibility.
theorem failure {p proc next z} (done : Host.Process.result proc = some z)
    (bad : Host.answer .value z.reason = none) (rest w es) :
    Flow.resolve w es ((Script.request p proc next).plan rest) =
      some (Flow.badJob p z.reason) := by simp [Script.plan,Flow.resolve,done,bad]

theorem diverges {p proc next} (busy : Host.Process.Continues proc) (rest w es) :
    Flow.resolve w es ((Script.request p proc next).plan rest) = none :=
  Flow.onlyDivergence.mpr (.running busy)

theorem delivers {p proc next z vs} (done : Host.Process.result proc = some z)
    (answer : Host.answer .value z.reason = some vs) (rest w es) :
    Flow.resolve w es ((Script.request p proc next).plan rest) =
      Flow.resolve w (es ++ z.effects) ((next vs z.final).plan rest) := by
  rw [Script.plan,Flow.resolve,done]
  simp only [answer]

end Production.Standard.General.Source.Raw.Compile
