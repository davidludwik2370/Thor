import OdinProduct

namespace Production.Standard.Final.Binding.OdinReview
open Boundary Boundary.Contracts Boundary.OdinOps Provision
set_option autoImplicit false

theorem weaker {host p call r d} (j choose) (h : Completed host p call r d) :
    Completed host p call r (revise j choose d) := by
  cases d with
  | rejected => exact h
  | accepted c o =>
    cases o <;> try exact h
    simp only [revise,rename]
    split
    · exact ⟨h.1,h.2.1⟩
    · exact h

theorem sameCheck {d actual} (j choose) (h : Checks d actual) :
    Checks (revise j choose d) actual := by
  cases d <;> cases actual <;> exact h

theorem sameService {host p call req transaction} (j choose)
    (h : Serves host p call req transaction) :
    Serves host p call (req.map (reviseRequest j choose)) transaction := by
  cases req <;> cases transaction <;> try exact h
  refine ⟨sameCheck j choose h.1,fun n => ?_⟩
  obtain ⟨rep,ok,more⟩ := h.2 n
  refine ⟨rep,ok,fun r response => ?_⟩
  obtain ⟨reports,done⟩ := more r response
  exact ⟨reports,fun normal => weaker j choose (done normal)⟩

noncomputable def alter (e : Imports) (choose : Job → Bool) :=
  {e with odin := change e.odin choose}

theorem transfer (e : Imports) (choose : Job → Bool) (m : Deployment.Recipe) (w)
    (old : Laws (specifications (documented e) m) w) :
    Laws (specifications (documented (alter e choose)) m) w := by
  refine ⟨old.installation,old.inherited,old.cargo,old.loader,old.rust,?_⟩
  intro p exe cwd call roots disk sel
  let j := Job.mk (kit p) exe cwd call roots
  change Serves _ _ _ (ThorShipReads.run (Surface.contents disk)
    (request (change e.odin choose) j)) _
  rw [requestMap]
  exact sameService j choose (old.odin p exe cwd call roots disk sel)

-- Keep a separate nonempty sample when testing another job.
theorem keepLive (e : Imports) (choose : Job → Bool) (m : Deployment.Recipe)
    (old : Live (specifications (documented e) m))
    (keep : ∀ j, j.command.1 = defaultTool e.host.baseline → j.kit = kit e.host.baseline →
      choose j = false) :
    Live (specifications (documented (alter e choose)) m) := by
  obtain ⟨w,laws⟩ := old.consistent
  refine ⟨⟨w,transfer e choose m w laws⟩,old.rust,?_⟩
  obtain ⟨exe,cwd,call,disk,roots,req,c,path,n,args,state,name,sel,found,read,product,ok,starts⟩ := old.odin
  let j := Job.mk (kit e.host.baseline) exe cwd call roots
  refine ⟨exe,cwd,call,disk,roots,reviseRequest j choose req,c,path,n,args,state,
    name,sel,found,?_,?_,ok,starts⟩
  · exact (requestMap e.odin choose j (Surface.contents disk)).trans (congrArg (Option.map _) read)
  · simp [reviseRequest,product,revise,rename,keep j name rfl]

theorem executableBuild {o j disk code path}
    (ok : ThorShipReads.run disk (decision o j) = some (.accepted code (.executable path))) :
    j.command.2.1.head? = some "build" := by
  rw [decisionRead] at ok
  split at ok
  · contradiction
  generalize _e : ThorShipReads.run disk (o.elaborate j (Odin.inherited o.platform j.kit j.executable)) = checked at ok
  cases checked with
  | none => contradiction
  | some unit =>
    cases unit with
    | none => cases ok
    | some u =>
      simp only [Option.bind_some] at ok
      split at ok
      · cases ok
      generalize _l : ThorShipReads.run disk (o.link j u) = linked at ok
      cases linked with
      | none => contradiction
      | some out =>
        simp only [Option.bind_some] at ok
        split at ok
        · rename_i allowed
          cases ok
          generalize _v : j.command.2.1.head? = verb at allowed ⊢
          cases verb with
          | none => contradiction
          | some v =>
            by_cases b : v = "build"
            · exact congrArg some b
            simp [permits,b] at allowed
        · contradiction

theorem noImage (o : Odin.Primitives) (choose : Job → Bool) (j disk req code path)
    (chosen : choose j = true)
    (seen : ThorShipReads.run disk (request (change o choose) j) = some req) :
    req.decision ≠ .accepted code (.executable path) := by
  rw [requestMap,requests] at seen
  cases h : ThorShipReads.run disk (decision o j) with
  | none => rw [h] at seen; contradiction
  | some d =>
    rw [h] at seen
    simp only [Option.bind_some] at seen
    cases r : ThorShipReads.run disk (Odin.respond o j d) with
    | none => rw [r] at seen; contradiction
    | some res =>
      rw [r] at seen
      cases seen
      change revise j choose d ≠ _
      cases d with
      | rejected => intro eq; contradiction
      | accepted c out =>
        cases out <;> simp only [revise,rename,ne_eq,Contracts.Decision.accepted.injEq,reduceCtorEq,and_false,not_false_eq_true]
        simp [chosen,executableBuild h]

theorem noHandoff (e : Imports) :
    ¬ ∃ observer, Duties (alter e (fun _ => true)) observer := by
  intro claim
  obtain ⟨_,all⟩ := (exactSlots _).mp claim
  obtain ⟨exe,cwd,call,disk,roots,req,code,path,_,_,_,_,_,_,seen,image,_⟩ :=
    (all .source).1.odin
  let j := Job.mk (kit e.host.baseline) exe cwd call roots
  exact noImage e.odin (fun _ => true) j (Surface.contents disk) req code path rfl seen image

end Production.Standard.Final.Binding.OdinReview
