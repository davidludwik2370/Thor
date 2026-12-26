import ThorCompositeSelection

/- Source staging passes typed values to the remaining program. Target
   staging executes the emitted constructors, threading fresh storage in
   source order. The libraries can have arbitrary prior committed reads. -/
namespace ThorCompositeAssembly
open ThorCompositeSelection (File Row receipt Values permit demand Table)
open ThorCompositeMachine (Inputs Outputs engines Context)
open ThorCompositeStage (Request History)
open ThorStageSchedule (Stream)
open ThorStageSnapshot (Frozen)
open ThorStageMaterial (Output execute)
open ThorPlaceMemory (Cells)
open ThorInvokeProgram (Program Image compile prepare Procedure Invoke resolve findCode)
open ThorInvokePlan (Call)
open ThorTyped (Key)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : Nat}

def payload : Output → Frozen
  | .literal v | .constructor v => v

theorem spelling {b v out} (h : ThorStageMaterial.emit b v = some out) : payload out = v := by
  unfold ThorStageMaterial.emit at h
  split at h <;> try contradiction
  split at h <;> split at h <;> cases h <;> rfl

def values : Stream → Option Values
  | [] => some []
  | (p,.residual)::xs => (values xs).map ((p,none)::·)
  | (p,.ready out)::xs => (values xs).map ((p,some (payload out))::·)
  | _ => none

def restore : Stream → List Cells → Option Values
  | [],_ => some []
  | (p,.residual)::xs,pool => (restore xs pool).map ((p,none)::·)
  | (p,.ready out)::xs,pool =>
    let (v,more) := execute pool out
    v.bind fun z => (restore xs more).map ((p,some z)::·)
  | _,_ => none

theorem restored {r h rows} (ran : ThorCompositeStage.run r h = some rows) (pool) :
    restore rows pool = values rows := by
  have all : ∀ p out, (p,ThorStageExecute.Result.ready out) ∈ rows →
      ∀ pre, (execute pre out).1 = some (payload out) := by
    intro p out hit pre
    obtain ⟨_,_,_,v,_,written,eq⟩ := ThorCompositeStage.delivered ran hit
    rw [spelling written]
    exact (eq pre).1
  clear ran
  induction rows generalizing pool with
  | nil => rfl
  | cons row xs ih =>
    rcases row with ⟨p,act⟩
    have tail := fun q => ih q (fun s o hit => all s o (List.mem_cons_of_mem _ hit))
    cases act with
    | residual => simp only [restore,values,tail]
    | ready out =>
      simp only [restore,values,all p out List.mem_cons_self,Option.bind_some,tail]
    | _ => rfl

structure Config where
  engine : Context
  jobs : ThorProjectProgram.Jobs
  ready : ThorStageSchedule.Ready
  history : History
  pool : List Cells

structure Source (n : Nat) where
  files : List (File n)
  entry : Call

def prepareStages (c : Config) (rs : List (Row n)) : Request :=
  ⟨c.engine.workspace,c.jobs,c.ready,demand rs⟩

def stages (c : Config) (rs : List (Row n)) :=
  (ThorCompositeStage.original (prepareStages c rs)).bind values

def generated (c : Config) (rs : List (Row n)) :=
  (ThorCompositeStage.run (prepareStages c rs) c.history).bind (fun xs => restore xs c.pool)

theorem staged (c) (rs : List (Row n)) : generated c rs = stages c rs := by
  unfold generated stages
  rw [← ThorCompositeStage.replay _ c.history]
  cases h : ThorCompositeStage.run (prepareStages c rs) c.history with
  | none => rfl
  | some rows => exact restored h _

structure Unit (n : Nat) where
  table : Table
  graph : Program (Inputs n)
  entry : Call

structure Object (n : Nat) where
  table : Table
  code : Image (Outputs n)
  entry : Invoke

def buildTable (rs : List (Row n)) (vs : Values) :=
  rs.map fun r => (r.2.2.key,r.2.2.make vs)

def lower (c : Config) (u : Unit n) : Object n :=
  ⟨u.table,compile (engines c.engine n).emit u.graph,prepare u.entry⟩

-- Matching profiles alone would admit a direct entry with a required
-- argument missing, a bad implicit argument, or malformed result slots.
-- The source checks declared names. The image checks concrete moves.
open ThorInvokePlan (names omitted load offset copy plan)
open ThorInvokeFrame (Header)
open ThorExpressionSlots (convert)

def header (h : Header) (p : ThorInvokePlan.Profile) :=
  h.profile == p && h.results.map (fun x => x.2.ty) == p.results &&
    (!h.promoted || p.pureFn)

def supplied (w : ThorTyped.WordSize) (c : Call) :=
  (names c).any fun ns => c.formals.all fun f =>
    (offset f.name ns).isSome ||
      ((omitted c.original f.fallback).bind (convert false w f.ty)).isSome

def available (w : ThorTyped.WordSize) (x : ThorInvokePlan.Copy) :=
  match x.2 with
  | .argument _ => true
  | .literal v => (convert true w x.1 v).isSome
  | .missing => false

def moves (w : ThorTyped.WordSize) (e : Invoke) := e.moves.any (fun p => p.ops.all (available w))

theorem arguments (w c) : moves w (prepare c) = supplied w c := by
  simp only [supplied,moves,prepare,plan]
  cases names c with
  | none => rfl
  | some ns =>
    simp only [bind,Option.bind_some,Option.pure_def,Option.any_some,List.all_map]
    apply congrArg (fun f => c.formals.all f)
    funext f
    simp only [Function.comp_apply,available,copy,load]
    cases offset f.name ns <;> cases omitted c.original f.fallback <;>
      simp [ThorExpressionSlots.agreement]

def accepts (u : Unit n) :=
  match u.entry.dest with
  | .indirect _ => false
  | .direct k => (resolve k u.graph).any fun d : Procedure (Inputs n) =>
    header d.header u.entry.profile && supplied d.header.cfg.word u.entry

def linked (o : Object n) :=
  match o.entry.dest with
  | .indirect _ => false
  | .direct k => (findCode k o.code).any fun d : ThorInvokeProgram.Routine (Outputs n) =>
    header d.header o.entry.profile && moves d.header.cfg.word o.entry

theorem link (c) (u : Unit n) : linked (lower c u) = accepts u := by
  simp only [linked,lower,accepts,ThorInvokeProgram.dispatch]
  cases h : u.entry.dest <;> simp [Option.any_map,ThorInvokeProgram.emit,arguments,
    show (prepare u.entry).dest = u.entry.dest from rfl,
    show (prepare u.entry).profile = u.entry.profile from rfl,h]

def read (c : Config) (s : Source n) : Option (Unit n) := do
  let rs ← ThorCompositeSelection.scan (ThorCompositeSelection.source c.engine.workspace.config) s.files
  guard (permit rs)
  let vs ← stages c rs
  let u : Unit n := ⟨receipt rs,buildTable rs vs,s.entry⟩
  guard (accepts u)
  return u

def emit (c : Config) (s : Source n) : Option (Object n) := do
  let rs ← ThorCompositeSelection.scan (ThorCompositeSelection.target c.engine.workspace.config) s.files
  guard (permit rs)
  let vs ← generated c rs
  let obj : Object n := ⟨receipt rs,rs.map (fun r =>
    (r.2.2.key,ThorInvokeProgram.emit (engines c.engine n).emit (r.2.2.make vs))),prepare s.entry⟩
  guard (linked obj)
  return obj

theorem assembly (c) (s : Source n) : emit c s = (read c s).map (lower c) := by
  unfold read emit
  rw [ThorCompositeSelection.selected]
  cases ThorCompositeSelection.scan (ThorCompositeSelection.source c.engine.workspace.config) s.files with
  | none => rfl
  | some rs =>
    by_cases pass : permit rs
    · simp only [bind,Option.bind_some,guard,pass,↓reduceIte,Option.pure_def,staged]
      cases stages c rs with
      | none => rfl
      | some vs =>
        have image : (rs.map (fun r =>
            (r.2.2.key,ThorInvokeProgram.emit (engines c.engine n).emit (r.2.2.make vs)))) =
            compile (engines c.engine n).emit (buildTable rs vs) := by
          simp [compile,buildTable,Function.comp_def]
        simp only [Option.bind_some,image]
        let u : Unit n := ⟨receipt rs,buildTable rs vs,s.entry⟩
        change (if linked (lower c u) then some () else none).bind (fun _ => some (lower c u)) =
          ((if accepts u then some () else none).bind (fun _ => some u)).map (lower c)
        rw [link]
        cases accepts u <;> rfl
    · simp only [bind,Option.bind_some,guard,pass]; rfl

-- Successful linkage entails a real definition and preserves every
-- receipt. The proof does not infer semantics from a nonempty rule list.
theorem resolved {c} {s : Source n} {obj} (h : emit c s = some obj) :
    linked obj ∧ ∃ rs vs,
      ThorCompositeSelection.scan (ThorCompositeSelection.source c.engine.workspace.config) s.files =
        some rs ∧ permit rs ∧ stages c rs = some vs ∧
      obj = lower c ⟨receipt rs,buildTable rs vs,s.entry⟩ := by
  rw [assembly,Option.map_eq_some_iff] at h
  obtain ⟨u,ok,rfl⟩ := h
  rw [link]
  simp only [read,bind,Option.bind_eq_some_iff,guard,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨rs,sel,_,pass,vs,ready,_,entry,rfl⟩ := ok
  exact ⟨by split at entry <;> first | assumption | contradiction,
    rs,vs,sel,by split at pass <;> first | assumption | contradiction,ready,rfl⟩

end ThorCompositeAssembly
