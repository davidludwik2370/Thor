import P3SameProject
import P3FlowChecks

namespace Production.Standard.Calls
open PartC
set_option autoImplicit false

-- After a successful call, all live temporaries below its arguments stay
-- in the suspended activation. Only evaluated actuals become formal cells.
theorem dispatch {fs : Package} {g key} (hit : fs.lookup key = some g)
    (s : State) (p todo pending outer) (args rest : List Datum)
    (arity : g.head.params.length = args.length)
    (ready : s.frame.stack = args.reverse ++ rest) :
    advance s (.call p key args.length) todo pending outer fs =
      some (.advance p none ⟨activate g args,
        {s.frame with stack := rest,scopes := ⟨todo,pending⟩::outer}::s.saved⟩) := by
  simp [advance,hit,ready,arity,guard]

theorem results (f parent : Frame) (saved : List Frame) :
    resume f (parent::saved) =
      some (.advance none none ⟨{parent with stack := f.stack ++ parent.stack},saved⟩) := rfl

-- An early return freezes its result before unwinding. Pending
-- statements, including the rest of the loop, are never evaluated.
theorem unwind (fs : Package) (p slot w pending todo outer result saved)
    (cells : List (Site × Datum)) (final : cells.lookup slot = some (.view w)) :
    step fs ⟨⟨⟨todo,(p,slot)::pending⟩::outer,cells,result,true⟩,saved⟩ =
    .release p w ⟨⟨⟨[],pending⟩::outer,cells,result,true⟩,saved⟩ := by
  simp [step,next?,final,releaseValue,chunk,Datum.storage]

theorem unwindAfterWrite (fs : Package) (p slot w pending todo outer cells result saved) :
    let frame : Frame := ⟨⟨todo,(p,slot)::pending⟩::outer,cells,result,true⟩
    step fs ⟨frame.write slot (.view w),saved⟩ =
      .release p w ⟨{frame.write slot (.view w) with scopes := ⟨[],pending⟩::outer},saved⟩ := by
  apply unwind
  simp

theorem skips (s : State) (fs : Package) (todo pending outer rhs b rest)
    (top : s.frame.stack = .flag b::rest) :
    advance s (.short b rhs) todo pending outer fs =
      some (.advance none none ⟨{s.frame with stack := .flag b::rest, scopes := ⟨todo,pending⟩::outer},s.saved⟩) := by
  simp [advance,top]

-- The same result binds the plain commands regardless of all later
-- language clauses and without a successful compiler run as a premise.
theorem selected {env p x i fs} (admitted : Production.Scope.Entry env p x i)
    (notScalar : Reference.readFile p i = none) (notBlock : Blocks.recognize p i = none)
    (read : recognize p (Reviewed.canonical i) = some fs) (more : Flow.Source) :
    Reviewed.standard env more p x =
      (Flow.resolve (Physical.effective x) [] (plan fs)).map (i.settings p,·) := by
  rw [Reviewed.afterScalar admitted notScalar]
  simp only [Blocks.extend,notBlock,Reviewed.sharedSource,extend,read]

theorem refused {env p x i fs first rest} (admitted : Production.Scope.Entry env p x i)
    (notScalar : Reference.readFile p i = none) (notBlock : Blocks.recognize p i = none)
    (read : recognize p (Reviewed.canonical i) = some fs)
    (errors : fs.flatMap (fun f => f.2.errors) = first::rest) (more : Flow.Source) :
    Reviewed.standard env more p x = some (i.settings p,.invalid first rest) := by
  rw [selected admitted notScalar notBlock read]
  simp only [plan,errors,Flow.resolve,Option.map]

end Production.Standard.Calls

/- Deterministic source programs with a finite startup. The witness
   length may depend on the arguments. It is never a compiler limit. -/
namespace Production.Standard.Flow
open PartC
set_option autoImplicit false

def Returns (b : Behavior) (args : List String) (stdin : ThorInput.Bytes)
    (es : List Effect) (vs : List Value) (final : Shared) :=
  b.permits (initial args stdin) ∧
  ∀ o, b.may (initial args stdin) o → o = .finite es (.returned vs) final

theorem checked {r : Runtime} {q n args stdin es vs final}
    (fixed : Fixed r.machine)
    (entry : enter r.machine (initial args stdin) = some q)
    (finite : finish n q = some ⟨es,.returned vs,final⟩) (hostEvents) :
    Returns (runtime r hostEvents) args stdin es vs final := by
  refine ⟨show (enter r.machine (initial args stdin)).isSome by rw [entry]; rfl,?_⟩
  rintro o ⟨state,entered,out⟩
  cases Option.some.inj (entry.symm.trans entered)
  exact exclusive fixed finite out

variable {t : Tools} {a : Attempt} {x : Input} {c : Argv.Command} {book : Book}
variable {opt : Options} {b : Behavior} {es : List Effect} {vs : List Value} {final : Shared}

theorem exactImage {y image args stdin}
    (ret : Returns b args stdin es vs final) (linked : Executable t a b y image) :
    ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
      o = .finite es (.returned vs) final := by
  have result := linked args {Literal.initial with external := stdin} ret.1
  have one : ∀ o, t.processor.execute a.platform image (initial args stdin) o →
      o = .finite es (.returned vs) final := by
    intro o run
    have eq := ret.2 _ (result.2.1 _ run)
    cases o with
    | finite _ reason _ => cases reason <;> simp_all only [backMap,Observation.finite.injEq,
        and_false,false_and,Stop.returned.injEq,reduceCtorEq]
    | _ => contradiction
  intro o
  refine ⟨one _,fun h => ?_⟩
  obtain ⟨other,execution⟩ := result.1
  rw [h,← one other execution]
  exact execution

theorem publication (correct : Correct book t) (fair : Schedule.Fair a.choices)
    (decided : book a.platform x = some (opt,.valid b)) (request : Client.Request x c .build)
    {args stdin} (ret : Returns b args stdin es vs final) :
    ∃ y s image, Client.Exit t.processor a x (.done y) s 0 ∧ s.published = [image] ∧
      ∀ o, t.processor.execute a.platform image (initial args stdin) o ↔
        o = .finite es (.returned vs) final := by
  obtain ⟨y,_,s,_,_,_,_,exit,⟨rfl,_,_,_,image,_,pub⟩,_,all⟩ :=
    correct.build a x opt b c fair decided request
  exact ⟨_,_,_,exit,pub,exactImage ret (all image (by rw [pub]; simp))⟩

theorem invocation (correct : Correct book t) (fair : Schedule.Fair a.choices)
    (decided : book a.platform x = some (opt,.valid b)) (request : Client.Request x c .run)
    (ret : Returns b c.arguments x.stdin es vs final) :
    ∃ y s child last binary out, Client.Exit t.processor a x (.done y) s 0 ∧
      s.children = [child] ∧
      t.processor.build a.platform Revision.sources Native.buildArgs = some binary ∧
      Native.Prefix t.processor (t.processor.start (Native.initial Revision.sources a x binary))
        (Native.empty x) last s ∧
      t.processor.step last = .exit 0 out ∧
      (∀ o, t.processor.execute a.platform child.image (Client.entry x c) o ↔
        o = .finite es (.returned vs) final) ∧
      ∀ n, t.processor.resume last child (.finite es (.returned vs) final) n ↔ n = some 0 := by
  obtain ⟨y,_,s,_,_,_,_,exit,⟨rfl,_,_,image,_,kids⟩,_,all⟩ :=
    correct.run a x opt b c fair decided request
  let child : Native.Spawn := ⟨image,x.cwd,c.arguments,x.stdin,true,true⟩
  obtain ⟨linked,bin,last,out,built,path,ended,wait⟩ := all child (by rw [kids]; simp [child])
  have eq := exactImage ret linked
  obtain ⟨⟨code,resumed⟩,shell⟩ := wait _ ((eq _).mpr rfl)
  refine ⟨_,_,_,_,_,_,exit,kids,built,path,ended,eq,fun n => ⟨shell n,?_⟩⟩
  intro zero
  have codeZero : code = some 0 := shell _ resumed
  rw [zero,← codeZero]
  exact resumed

theorem verification (correct : Correct book t) (fair : Schedule.Fair a.choices)
    (decided : book a.platform x = some (opt,.valid b)) (request : Client.Request x c .vet) :
    ∃ y s n report, Client.Exit t.processor a x (.done y) s n ∧ s.reports = [report] ∧
      Vetting.Sound b.memory report n ∧
      (Vetting.Safe b.memory → n = 0 ∧ report.verdict ≠ .unsafeCode) ∧
      (∀ sites, Vetting.Failure b.memory sites → report.verdict ≠ .safe) := by
  obtain ⟨y,_,s,n,_,_,_,exit,_,_,_,_,r,reported,sound,_⟩ := correct.vet a x opt b c fair decided request
  refine ⟨_,_,_,_,exit,reported,sound,?_,?_⟩
  · intro safe
    unfold Vetting.Sound at sound
    cases h : r.verdict <;> rw [h] at sound
    · exact ⟨sound.1,by decide⟩
    · exact (Vetting.incompatible safe sound.2).elim
    · exact ⟨sound.1,by decide⟩
  · intro sites fault good
    rw [Vetting.Sound,good] at sound
    exact Vetting.incompatible sound.2.2.2 fault

end Production.Standard.Flow
