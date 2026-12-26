import UserGuarantee
import Transport
import P3FinalStatement

namespace Production.Standard.Final.Audit
open PartC (Attempt Input Platform Target)
open Boundary Boundary.Correspondence Provision
set_option autoImplicit false

section Source
variable {src : Source} {env : Scope.Equipment} {p : Platform} {x : Input} {opt : Options}

private theorem chosen {d} (h : book src env p x = some (opt,d)) :
    Settled src env p x (opt,d) := by
  unfold book at h
  split at h
  · rename_i someAnswer
    rw [← Option.some.inj h]
    exact someAnswer.choose_spec
  · contradiction

private theorem meaning {b} (h : book src env p x = some (opt,.valid b)) :
    Means src env p x opt b := by
  obtain ⟨i,r,d,entry,read,eq,result⟩ := chosen h
  cases d with
  | invalid => cases congrArg Prod.snd eq
  | valid original =>
    exact ⟨i,r,original,entry,read,result,congrArg Prod.fst eq,
      Standard.Decision.valid.inj (congrArg Prod.snd eq)⟩

private theorem bad {c cs} (h : book src env p x = some (opt,.invalid c cs)) :
    Bad src env p x := by
  obtain ⟨i,r,d,entry,read,eq,result⟩ := chosen h
  cases d with
  | valid => cases congrArg Prod.snd eq
  | invalid first rest => exact ⟨i,r,first,rest,entry,read,result⟩

private theorem representative {b} (coverage : Coverage src env) (m : Means src env p x opt b) :
    ∃ other, book src env p x = some (opt,.valid other) ∧ Editing.Equivalent [] b other := by
  obtain ⟨i,r,original,entry,read,result,rfl,rfl⟩ := m
  have h := coverage.agreement p x i r _ entry read result
  cases eq : book src env p x with
  | none => rw [eq] at h; exact False.elim h
  | some pair =>
    obtain ⟨opts,d⟩ := pair
    rw [eq] at h
    cases d with
    | invalid => exact False.elim h
    | valid other =>
      change opts = _ ∧ Editing.Equivalent [] _ other at h
      exact ⟨other,by rw [h.1],h.2⟩

private theorem fault (coverage : Coverage src env) {i r c cs}
    (entry : Scope.Entry env p x i) (read : src p x i r)
    (result : Result r (some (.invalid c cs))) :
    book src env p x = some (i.settings p,.invalid c cs) := by
  have h := coverage.agreement p x i r _ entry read result
  cases eq : book src env p x with
  | none => rw [eq] at h; exact False.elim h
  | some pair =>
    obtain ⟨opts,d⟩ := pair
    rw [eq] at h
    cases d with
    | valid => exact False.elim h
    | invalid first rest =>
      change opts = i.settings p ∧ c = first ∧ cs = rest at h
      rw [h.1,h.2.1,h.2.2]

end Source

section Meaning
variable {b rep : Behavior} {y : Target} {t : Standard.Tools} {a : Attempt} {x : Input}
  {opt : Options} {s : Contracts.Specification}

private theorem outcomes (h : Editing.Equivalent [] b rep) {i runs} (allowed : b.permits i)
    (ok : Outcomes rep y i runs) : Outcomes b y i runs := by
  exact ⟨ok.1,fun o run => (observations h i allowed _).1.mp (ok.2.1 o run),
    fun o needed => ok.2.2 o ((observations h i allowed o).2.mpr needed)⟩

private theorem image {file} (h : Editing.Equivalent [] b rep)
    (e : Executable t a rep y file) : Image t a b y file := by
  intro args state i allowed
  exact outcomes h allowed (e args state (h.2.1 ▸ allowed))

private theorem translation {code} (h : Editing.Equivalent [] b rep)
    (law : Preserved rep code y) : Translation b y code := by
  refine ⟨law.abi.trans h.1.symm,h.2.2.1.symm ▸ law.host,?_⟩
  intro i allowed
  have good : rep.permits i := h.2.1 ▸ allowed
  exact ⟨law.entry i good,outcomes h allowed
    ⟨law.progress i good,law.safety i good,law.required i good⟩⟩

private theorem odin {p n cmd disk} (h : Editing.Equivalent [] b rep)
    (ok : Correspondence.Delivered s p x opt (.valid rep) y n cmd disk) :
    cmd.1 = opt.tool ∧ OdinAccepts s p x b y n cmd disk := by
  obtain ⟨tool,exe,roots,req,selected,files,read,normal,result⟩ := ok
  cases eq : req.decision with
  | rejected => rw [eq] at result; exact False.elim result
  | accepted code output =>
    rw [eq] at result
    change output ≠ .linkError ∧ Preserved rep code y at result
    exact ⟨tool,exe,roots,req,code,output,selected,files,read,normal,eq,
      result.1,translation h result.2⟩

private theorem files (h : Editing.Equivalent [] b rep)
    (e : Emission s t a x opt (.valid rep) y) : Files s t a x opt b y := by
  unfold Emission at e
  unfold Files
  split <;> rename_i mode
  · rw [ite_eq_left mode] at e
    obtain ⟨gen,r,cmd,seen,settings,read,args,ok⟩ := e
    have direct := odin h ok
    exact ⟨gen.1,gen.2,r,cmd,seen,settings,read,direct.1,args,direct.2⟩
  · rw [ite_eq_right mode] at e
    obtain ⟨prior,cmd,last,launches,ok⟩ := e
    exact ⟨prior,cmd,last,launches,odin h ok⟩

private theorem sameExit {log n} (exit : Client.Exit t.processor a x (.done y) log n)
    {post} (delivery : Standard.Delivered t a x rep post) : post y log n := by
  obtain ⟨dst,_,other,status,_,_,_,ended,result⟩ := delivery
  obtain ⟨rfl,rfl,e⟩ := Client.unique exit ended
  cases e
  exact result

private theorem commands {answers log n} (correct : Correct answers t)
    (fair : Schedule.Fair a.choices) (selected : answers a.platform x = some (opt,.valid rep))
    (exit : Client.Exit t.processor a x (.done y) log n) (h : Editing.Equivalent [] b rep) :
    Commands t a x opt b y log n := by
  intro c
  refine ⟨fun req => ?_,fun req => ?_,fun req => ?_⟩
  · obtain ⟨built,allowed,images⟩ := sameExit exit (correct.build a x _ _ c fair selected req)
    exact ⟨built,h.2.1.symm ▸ allowed,fun file member => image h (images file member)⟩
  · obtain ⟨ran,allowed,children⟩ := sameExit exit (correct.run a x _ _ c fair selected req)
    exact ⟨ran,h.2.1.symm ▸ allowed,fun child member =>
      ⟨image h (children child member).1,(children child member).2⟩⟩
  · obtain ⟨vet,issued,children,published,r,logReport,sound,rest⟩ :=
      sameExit exit (correct.vet a x _ _ c fair selected req)
    exact ⟨vet,issued,children,published,r,logReport,report h sound,rest⟩

end Meaning

private theorem invalid {t : Standard.Tools} {answers : Book} {a : Attempt} {x opt c cs}
    (correct : Correct answers t) (fair : Schedule.Fair a.choices)
    (selected : answers a.platform x = some (opt,.invalid c cs)) : Invalid t a x opt c cs := by
  have noEdits : ∀ cmd result log n, Argv.parse x.argv = some cmd →
      Client.Exit t.processor a x result log n → log.sourceWrites = [] := by
    intro cmd result log n parsed exit
    apply Classical.byContradiction
    intro writes
    obtain ⟨_,_,before,_,_,eq,_⟩ :=
      (correct.edits a x cmd _ _ result log n fair selected parsed exit).1 writes
    cases eq
  have refusal := correct.invalid a x _ _ _ fair selected
  refine ⟨refusal.1,refusal.2,?_,noEdits⟩
  intro cmd act member req
  obtain ⟨ds,log,n,_,_,exit,rejected⟩ := correct.rejected a x _ _ _ cmd act fair selected member req
  exact ⟨ds,log,n,exit,rejected,noEdits cmd _ _ _ req.1 exit⟩

private theorem sourceEdits {src : Source} {t : Endpoint} (claim : Claim src t)
    {a : Attempt} {x opt rep y log n} (fair : Schedule.Fair a.choices)
    (selected : book src t.tools.equipment a.platform x = some (opt,.valid rep))
    (exit : Client.Exit t.tools.processor a x (.done y) log n) : Edits src t.tools a x opt log n := by
  intro c parsed
  have policy := claim.commands.edits a x c _ _ _ _ _ fair selected parsed exit
  constructor
  · intro writes
    obtain ⟨allowed,bound,_,_,plan,_,_,explains,allInputs⟩ := policy.1 writes
    refine ⟨allowed,bound,plan,explains,?_⟩
    intro p args data cmd opts before parse entry prior old
    obtain ⟨chosenBefore,ok,equal⟩ := representative claim.coverage old
    obtain ⟨after,applied,same⟩ := allInputs p args data cmd opts chosenBefore parse entry ok
    exact ⟨after,meaning applied,across equal same⟩
  · intro edit after
    obtain ⟨_,b,_,updated,clean,stable⟩ := policy.2 edit rep rfl
    exact ⟨⟨b,meaning updated⟩,clean,stable⟩

private theorem atSource {s : Contracts.Specification} {w o}
    (link : Correspondence.Link s o w)
    (claim : Claim (reviewedSource s.native) (endpoint w o)) {a : Attempt} {x i}
    (fair : Schedule.Fair a.choices) (entry : Scope.Entry (equipment w) a.platform x i) :
    AtSource s (reviewedSource s.native) (endpoint w o).tools a x i := by
  have cov := claim.coverage
  refine ⟨cov.read _ _ _ entry,?_,fun m c read => cov.faults _ _ _ m c entry read⟩
  intro r read
  refine ⟨cov.grounded _ _ _ _ entry read,cov.classified _ _ _ _ entry read,?_,?_⟩
  · intro b result
    obtain ⟨rep,selected,h⟩ := representative cov
      (show Means _ _ _ _ (i.settings a.platform)
        {b with host := possibleLog (reviewedSource s.native) a.platform x i b} from
        ⟨i,r,b,entry,read,result,rfl,rfl⟩)
    obtain ⟨y,_,done,_⟩ := claim.commands.valid a x _ _ fair selected
    obtain ⟨log,n,exit⟩ := Client.observed done
    exact ⟨y,log,n,exit,files h (link.emitted a x _ _ y fair selected done),
      commands claim.commands fair selected exit h,sourceEdits claim fair selected exit⟩
  · intro c cs result
    exact invalid claim.commands fair (fault cov entry read result)

private theorem examples {s : Contracts.Specification} {w o}
    (domain : OrdinaryDomain s w)
    (claim : Claim (reviewedSource s.native) (endpoint w o)) :
    Examples (reviewedSource s.native) (equipment w) s.site.baseline := by
  have cmds := claim.commands
  refine ⟨?_,?_,?_⟩
  · intro name text select
    have showExample : Example (book (reviewedSource s.native) (equipment w)) name text := by
      rcases select with h|h
      · cases h; exact cmds.ordinary
      · cases h; exact cmds.warning
    obtain ⟨p,x,opt,b,_,plain,ok,_⟩ := showExample
    exact ⟨p,x,opt,b,plain,meaning ok⟩
  · obtain ⟨p,x,_,_,_,plain,chosenBad,_⟩ := cmds.mandatory
    exact ⟨p,x,plain,bad chosenBad⟩
  · obtain ⟨a,base,past,fair,inputs⟩ := domain
    refine ⟨a,base,past,fair,?_⟩
    intro act member
    obtain ⟨_,_,c,opts,b,_,_,_,_,_,good,wrong,ok,err⟩ := inputs act member
    exact ⟨_,_,c,opts,b,good,wrong,meaning ok,bad err⟩


-- Once a physical image is loaded the Cargo selection cannot influence
-- any process transition, even on a nonterminating execution.
private theorem sameStep (w : World) cargo p cwd (state : Contracts.Cursor w) event next :
    Contracts.step {w with cargo} p cwd state event next =
      Contracts.step w p cwd state event next := by
  cases state with
  | none => rfl
  | some pair =>
    obtain ⟨q,n⟩ := pair
    unfold Contracts.step
    cases h : w.host.view.current q <;> rfl

private theorem sameRuns (w : World) cargo p x initial tr :
    Contracts.Runs {w with cargo} p x initial tr ↔ Contracts.Runs w p x initial tr := by
  simp only [Contracts.Runs,sameStep]

def UltimateCompilerGuarantee (rules : ReferenceRules) :=
  Guarantee rules.deployment rules.rust rules.odin

-- Conditional implication only. No real-world service, observer, or
-- production proof has been supplied by the audit.
theorem sufficient (rules : ReferenceRules) (h : ProductionStatement rules) :
    UltimateCompilerGuarantee rules := by
  obtain ⟨o,recipes⟩ := h
  refine ⟨o,fun mode => ⟨(recipes mode).1,?_⟩⟩
  intro w laws
  let physical : World := {w with cargo := Deployment.issue mode w.cargo}
  obtain ⟨link,domain,claim⟩ := (recipes mode).2 w laws
  refine ⟨examples domain claim,?_⟩
  intro a x i fair entry
  have request : Request physical a x := ⟨fair,x,i,entry,Or.inl rfl⟩
  obtain ⟨_,compiler,_,built⟩ := link.built a.platform (Or.inr ⟨_,entry.2.2.2⟩)
  obtain ⟨unit,process,resolved,defined⟩ := link.defined a x request
  have reroute := sameRuns w physical.cargo a.platform x
    (w.host.launch compiler.bytes (encode Revision.sources) a x).2
  have loaded := link.loaded a x compiler request built
  have same := (link.observedRuns a x compiler request built).2
  refine ⟨unit,process,compiler,resolved.1,resolved.2.1,resolved.2.2,defined,
    built,loaded,(fun tr => (reroute tr).symm.trans (same tr)),atSource link claim fair entry,?_⟩
  intro cmd y log n parsed exit
  have returned := fun enabled =>
    link.returned a x compiler i cmd y log n fair entry built parsed enabled exit
  constructor
  · intro req zero
    obtain ⟨existsTrace,every⟩ := returned (Or.inl req)
    refine ⟨?_,?_⟩
    · obtain ⟨tr,run⟩ := existsTrace
      exact ⟨tr,(reroute tr).mp run⟩
    intro tr run
    obtain ⟨k,f,seen,terminal,evidence⟩ := every tr ((reroute tr).mpr run)
    exact ⟨k,f,seen,zero ▸ terminal,evidence.1 req⟩
  · intro edit
    obtain ⟨existsTrace,every⟩ := returned (Or.inr edit)
    refine ⟨?_,?_⟩
    · obtain ⟨tr,run⟩ := existsTrace
      exact ⟨tr,(reroute tr).mp run⟩
    intro tr run
    obtain ⟨k,f,seen,terminal,evidence⟩ := every tr ((reroute tr).mpr run)
    exact ⟨k,f,seen,terminal,evidence.2 edit⟩

end Production.Standard.Final.Audit
