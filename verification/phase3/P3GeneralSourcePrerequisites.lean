import P3GeneralSourceInitializers

namespace Production.Standard.General.Source.Raw.Initial
open PartC (Site Value Shared)
open Sequence.Fold Check
set_option autoImplicit false

-- Expand a cone of ordinary declarations as a unit. New instances can
-- in turn call ordinary helpers which request more specializations.
-- Stop when the set of ordinary roots no longer changes. Unrelated
-- main and later package hooks never seed a file constant's graph.
def neededRows {s cmd} (a : Catalog.Answers) (base : Members s cmd)
    (uses : List Direct) : Nat → List PartC.Callee → Option (Members s cmd)
  | 0,_ => none
  | n+1,known => do
    let selected := base.filter fun m => known.contains (m.key,[])
    let all ← populate a base (uses ++ seeds a selected) (base.length+1)
    let cone := uses.flatMap fun c => Body.needed (allRows all) c.head.key
    let extra := (base.filter fun m => m.code.isSome && cone.contains (m.key,[]) &&
      !known.contains (m.key,[])).map fun m => (m.key,[])
    if extra.isEmpty then
      return all.filter fun m => cone.contains (m.key,[]) || !m.more.isEmpty
    neededRows a base uses n (extra ++ known)

-- Resolve just the prerequisite graph. Requiring main, or even a
-- decision on which main is active, would introduce a spurious cycle.
def graph (s : Universe) (a : Catalog.Answers) (cmd : Argv.Command) (uses : List Direct) :
    Option (Body.Rows s cmd) := do
  let available := (declarations s).filterMap (member s a cmd)
  let ms ← neededRows a available uses (available.length+1) []
  let rs := allRows ms
  guard (uses.all fun x => Body.closes rs x.head.key)
  guard (rs.all fun r => r.targets.all fun d =>
    r.proc.head.convention != "contextless" || d.head.convention == "contextless")
  -- A callback can be passed without a call edge into its code.
  -- Check its declaration policy without executing an unrelated body.
  let used := uses.flatMap references ++ refs ms
  let policies := (tags available).filter fun p =>
    ms.any (·.key == p.1) || used.any (·.binder == p.1)
  guard (used.all fun r => (policies.lookup r.binder).isSome)
  let .ready := Checks.declarations policies used | none
  guard (Check.closed ms && noAlloc a ms && (tests ms).all (·.value) &&
    ms.all (fun m => m.tags.hooks.isEmpty && m.tags.contract.isEmpty))
  return rs

structure Pending (s : Universe) (cmd : Argv.Command) where
  evidence : Evidence
  target : Compile.Request
  routines : Body.Rows s cmd
  inner : List Compile.Request
  required : Bool

def prepare (s : Universe) (ds : Question.Decisions) (cmd : Argv.Command) (r : Root) :
    Option (Pending s cmd) := do
  let a := Question.answers ds
  let j ← next s a cmd r
  let rs ← graph s a cmd j.directs
  let reads ← closure s a (← snapshot s a r.unit r.term)
  let jobs ← Compile.queued rs
  guard (r.required || Compile.policy rs j != .retain)
  return ⟨⟨r.path,reads,ds⟩,j,rs,jobs,r.required⟩

variable {s : Universe} {cmd : Argv.Command}

def plan (p : Pending s cmd) :=
  let j := p.target
  let need := if p.required && j.explicitAt.isNone then Staging.Need.constant else j.need
  Staging.schedule (Compile.mode cmd) (cmd.flags.contains "-debug") true need
    (Compile.facts p.routines j)

-- Typed receipts are added to the original project, never to its
-- provisional view. A repeated occurrence cannot replace a prior value.
def store (base : Universe) (p : Pending s cmd) (vs : List Value) (h : Shared) :
    Option Universe := do
  let j := p.target
  let _ ← Compile.reify j vs h
  let [v] := vs | none
  let [(ty,.value)] := j.call.output | none
  guard (ty = .native v.ty ∧ (base.computed.lookup j.site).isNone)
  return {base with computed := (j.site,⟨v,p.routines.map Body.Routine.key⟩) :: base.computed}

theorem stored {base vs h result} {p : Pending s cmd} (ok : store base p vs h = some result) :
    ∃ v x, vs = [v] ∧ h = Literal.initial ∧ p.target.call.output = [(.native v.ty,.value)] ∧
      base.computed.lookup p.target.site = none ∧ Resolved.Core.Early.encode [x] = [v] ∧
      result = {base with computed := (p.target.site,⟨v,p.routines.map Body.Routine.key⟩) :: base.computed} := by
  simp only [store,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,made,rest⟩ := ok
  obtain ⟨rfl,v,rfl,_,enc⟩ := Compile.localImage made
  simp only at rest
  split at rest
  · rename_i t ht
    simp [guard,Option.bind_eq_some_iff] at rest
    exact ⟨v,x,rfl,rfl,by rw [ht,rest.1.1],by simpa using rest.1.2,
      by rw [ht,rest.1.1] at enc; exact enc,rest.2.symm⟩
  · contradiction

def issue (p : Pending s cmd) (base : Universe) (saved : Compile.Saved)
    (later : Universe → Compile.Saved → Compile.Script) : Compile.Script :=
  match plan p with
  | .reject => Compile.refuse p.routines p.target
  | .execute .value =>
    Compile.resume p.routines (fun done =>
      match Compile.application p.routines done p.target with
      | none => .gap
      | some q => .request p.target.site (Flow.work q) fun vs h =>
        match store base p vs h with
        | none => .gap
        | some updated => later updated done) p.inner saved
  | _ => .gap

end Production.Standard.General.Source.Raw.Initial
