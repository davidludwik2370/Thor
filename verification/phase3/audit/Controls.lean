import Sufficiency

namespace Production.Standard.Final.Audit.Controls
open PartC (Input Target Effect Observation Attempt Site)
open Boundary Boundary.Correspondence
set_option autoImplicit false

-- Positive and negative executions use exactly the same source meaning.
-- The result includes an observable branch choice and the owner generation.
def state := Literal.initial
def dest : Target := ⟨[],[],none,[],[],[]⟩
def choose : Effect := .io "branch" [1]
def call : Effect := .call "evaluate" [] []
def free : Effect := .release ⟨1,2,0⟩
def finish (es : List Effect) := Observation.finite es (.returned []) state
def expected := finish [call,choose,free]
def site : Site := ("main.thor",6,9)

def memory (failing : Bool) : Vetting.Source where
  State := Unit
  initial _ := True
  heap _ := ⟨state,0⟩
  step _ pos op _ := failing = true ∧ pos = some site ∧ op = some (.indirect none)

def source (failing := false) : Behavior :=
  ⟨⟨["main"],[],[],[]⟩,fun _ => True,fun _ o => o = expected,
    fun _ o => o = expected,fun es => es = [],memory failing⟩

def single (o : Observation) := Outcomes (source false) dest Literal.start (· = o)

theorem finite (es) : single (finish es) ↔ es = [call,choose,free] := by
  constructor
  · intro h
    exact (Observation.finite.inj (h.2.1 _ rfl)).1
  · rintro rfl
    exact ⟨⟨_,rfl⟩,fun _ eq => eq ▸ (show backMap dest expected = expected from rfl),
      fun _ h => ⟨_,rfl,h.symm⟩⟩

theorem evaluation :
    single expected ∧
    ¬single (finish [call,.io "branch" [2],free]) ∧
    ¬single (finish [call,call,choose,free]) ∧
    ¬single (finish [choose,call,free]) ∧
    ¬single (finish [call,choose]) ∧
    ¬single (finish [call,free,choose]) ∧
    ¬single (finish [call,choose,free,free]) ∧
    ¬single (finish [call,choose,.release ⟨1,1,0⟩]) := by
  unfold expected
  simp only [finite]
  decide +kernel

theorem divergent :
    ¬single (.silent []) ∧ ¬single (.infinite (fun _ => call)) ∧
    ¬Outcomes (source false) dest Literal.start (fun _ => False) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have bad := h.2.1 _ rfl
    change Observation.silent [] = Observation.finite _ _ _ at bad
    contradiction
  · have bad := h.2.1 _ rfl
    change Observation.infinite _ = Observation.finite _ _ _ at bad
    contradiction
  · exact h.1.elim fun _ impossible => impossible

theorem cannotLoseRequired :
    ¬Outcomes {(source false) with may := fun _ _ => True} dest Literal.start
      (· = finish []) := by
  intro h
  obtain ⟨o,rfl,eq⟩ := h.2.2 expected rfl
  have impossible : ([] : List Effect) = [call,choose,free] := (Observation.finite.inj eq).1
  contradiction

theorem cannotAddRun :
    ¬Outcomes (source false) dest Literal.start (fun o => o = expected ∨ o = finish []) := by
  intro h
  have impossible : ([] : List Effect) = [call,choose,free] :=
    (Observation.finite.inj (h.2.1 (finish []) (Or.inr rfl))).1
  contradiction

def report (kind : Native.Verdict) (trace : List Site) (gaps : Nat) : Native.Report :=
  ⟨kind,trace,gaps,0,0,0,[],⟨1,true,[],true,[],[]⟩⟩

theorem honest :
    Verdict (source false) (report .safe [] 0) 0 ∧
    Verdict (source true) (report .unsafeCode [site] 0) 3 ∧
    Verdict (source true) (report .undetermined [] 1) 0 := by
  refine ⟨⟨rfl,rfl,rfl,⟨(),trivial⟩,?_⟩,
    ⟨rfl,(),[],site,.indirect none,(),[],.start trivial,⟨rfl,rfl,rfl⟩,
      trivial,?_,rfl,.slnil⟩,⟨rfl,rfl,by decide +kernel⟩⟩
  · rintro q trace reachable pos access r ⟨no,_⟩
    contradiction
  · intro impossible
    cases impossible

theorem unsound :
    ¬Verdict (source true) (report .safe [] 0) 0 ∧
    ¬Verdict (source false) (report .unsafeCode [site] 0) 3 ∧
    ¬Verdict (source true) (report .unsafeCode [("other.thor",6,9)] 0) 3 ∧
    ¬Verdict (source true) (report .unsafeCode [site] 0) 0 ∧
    ¬Verdict (source true) (report .undetermined [] 0) 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨_,_,_,_,safe⟩
    have impossible := safe () [] (.start trivial) (some site) (.indirect none) () ⟨rfl,rfl,rfl⟩
    cases impossible
  · rintro ⟨_,_,_,_,_,_,_,_,⟨bad,_⟩,_⟩
    contradiction
  · rintro ⟨_,_,_,loc,_,_,prior,_,⟨_,eq,_⟩,_,_,bad,_⟩
    cases eq
    change [("other.thor",6,9)] = prior ++ [site] at bad
    have last := congrArg List.getLast? bad
    simp [site] at last
  · rintro ⟨bad,_⟩; contradiction
  · rintro ⟨_,_,gap⟩
    exact Nat.lt_irrefl 0 gap

-- A provider and both actual outcomes are required for every recipe.
-- Neither a permanently successful nor a permanently refusing compiler
-- can satisfy the audit statement. The same processor sees both inputs.
theorem bothResults {rules} (h : UltimateCompilerGuarantee rules) (mode : Deployment.Recipe) :
    ∃ (w : World) (o : Observer) (a : Attempt),
      Contracts.Laws (services rules.deployment rules.rust rules.odin mode) w ∧
      let physical := {w with cargo := Deployment.issue mode w.cargo}
      let cpu := (endpoint physical o).tools.processor
      ∀ act ∈ [ThorShipPlan.Action.build,.run,.vet],
        ∃ good bad cmd y ds s n t m,
          Client.Request good cmd act ∧ Client.Request bad cmd act ∧
          Client.Exit cpu a good (.done y) s n ∧ Client.Exit cpu a bad (.refused ds) t m := by
  obtain ⟨o,modes⟩ := h
  obtain ⟨w,laws⟩ := (modes mode).1.consistent
  obtain ⟨examples,all⟩ := (modes mode).2 w laws
  obtain ⟨a,_,_,fair,ordinary⟩ := examples.2.2
  refine ⟨w,o,a,laws,?_⟩
  intro physical cpu act mem
  obtain ⟨good,bad,c,_,_,req,reject,⟨i,r,b,entry,read,result,_⟩,j,r',e,es,entry',read',result'⟩ :=
    ordinary act mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,positive,_⟩ := all a good i fair entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,negative,_⟩ := all a bad j fair entry'
  obtain ⟨y,s,n,exit,_⟩ := (positive.2.1 r read).2.2.1 b result
  obtain ⟨ds,t,m,refused,_⟩ := ((negative.2.1 r' read').2.2.2 e es result').2.2.1 c act mem reject
  exact ⟨good,bad,c,y,ds,s,n,t,m,req,reject,exit,refused⟩


-- Positive translation with a real executable entry and a real call.
-- This fixture exercises the comparison, not the source frontend.
def constant : Program :=
  ⟨(source false).publicNames,fun _ => none,
    fun _ => some ⟨⟨state,0⟩,.finish (.normal [])⟩,
    fun _ _ => False,fun es => es = []⟩

def spec := meaning constant (memory false)

private theorem identityMap (o) : backMap dest o = o := by
  cases o with
  | finite _ result _ => cases result <;> rfl
  | _ => rfl

theorem realEntry : spec.permits Literal.start ∧ Translation spec dest constant := by
  refine ⟨⟨_,rfl⟩,rfl,rfl,fun i allowed => ⟨allowed,acceptedRuns constant i allowed,?_,?_⟩⟩
  · intro o seen
    rw [identityMap]
    exact seen
  · intro o impossible
    contradiction

theorem translatedControls :
    ¬Translation spec dest {constant with enter := fun _ => none} ∧
    ¬Translation spec dest {constant with abi := ⟨[],[],[],[]⟩} ∧
    ¬Translation spec {dest with hostTrace := [call,call]} constant := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨_,no⟩ := (h.2.2 Literal.start realEntry.1).1
    cases no
  · cases h.1
  · cases h.2.1

-- Reject inconsistent providers and empty operation domains before
-- performing any compiler reasoning.
theorem necessary {r : ReferenceRules} (h : UltimateCompilerGuarantee r)
    (mode : Deployment.Recipe) :
    let s := services r.deployment r.rust r.odin mode
    (∃ w, Contracts.Laws s w) ∧
    (∃ k files args unit a x behavior, s.resolve k files args = some unit ∧
      s.rust k unit files a x = some behavior) ∧
    ∃ p exe cwd call roots disk req code path,
      Contracts.reading s p exe cwd call roots disk = some req ∧
      req.decision = .accepted code (.executable path) := by
  obtain ⟨_,modes⟩ := h
  have live := (modes mode).1
  obtain ⟨a,files,flags,unit,x,behavior,_,resolved,defined⟩ := live.rust
  obtain ⟨exe,cwd,call,disk,roots,req,code,path,_,_,_,_,_,_,read,decision,_⟩ := live.odin
  exact ⟨live.consistent,⟨_,files,flags,unit,a,x,behavior,resolved,defined⟩,
    _,exe,cwd,call,roots,disk,req,code,path,read,decision⟩


-- A retry or a native invocation cannot rescue standalone output.
theorem standalone {s t a x opt b y} (gen : generation x)
    (ok : Files s t a x opt b y) :
    y.command = none ∧ y.launches = [] ∧
    ∃ receipt cmd, Native.ObservedFiles t.processor a x y receipt ∧
      cmd.1 = opt.tool ∧ cmd.2.2 = [] ∧
      OdinAccepts s a.platform x b y 0 cmd receipt.visible := by
  unfold Files at ok
  unfold generation at gen
  rw [ite_eq_left gen] at ok
  obtain ⟨noCommand,noAttempts,r,cmd,seen,_,_,tool,env,meaning⟩ := ok
  exact ⟨noCommand,noAttempts,r,cmd,seen,tool,env,meaning⟩

theorem noEmptyTrace {w : World} {a : Attempt} {x} {image : Provision.Artifact} {log}
    (missing : ∀ tr, ¬Contracts.Runs w a.platform x
      (boot w.host (Native.initial Revision.sources a x image.bytes)).2 tr) :
    ¬BuildAtReturn w a x image log := by
  rintro ⟨⟨tr,run⟩,_⟩
  exact missing tr run

end Production.Standard.Final.Audit.Controls
