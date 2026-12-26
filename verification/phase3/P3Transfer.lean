import P3Standard

namespace Production.Standard
open PartC
set_option autoImplicit false

variable {book : Book} {s : Origins.Specification} {a : Attempt} {x : Input} {p : Platform}
variable {rules : Locals.Rules} {t : Tools}

theorem Adequate.includes (agree : Adequate book s) {opt d}
    (use : book p x = some (opt,d)) : s.resources p x :=
  (agree.domain p x).mpr (by simp [use])

theorem Adequate.known (agree : Adequate book s) (ready : s.resources p x) :
    ∃ opt d, book p x = some (opt,d) := by
  obtain ⟨⟨opt,d⟩,eq⟩ := Option.isSome_iff_exists.mp ((agree.domain p x).mp ready)
  exact ⟨_,_,eq⟩

theorem Adequate.accepted (agree : Adequate book s) (ready : s.resources p x)
    (good : s.contract.raw.valid p x) :
    ∃ opt b src, book p x = some (opt,.valid b) ∧
      Origins.classify s.thor p x = .accepts src ∧ describes b src := by
  obtain ⟨opt,d,h⟩ := agree.known ready
  cases d with
  | valid b =>
    obtain ⟨src,q,beh⟩ := agree.valid _ _ _ _ h
    exact ⟨_,_,_,h,q,beh⟩
  | invalid c cs =>
    change (Origins.classify s.thor p x).accepted at good
    rw [agree.invalid _ _ _ _ _ h] at good
    exact good.elim

theorem Adequate.rejected (agree : Adequate book s) (ready : s.resources p x)
    (bad : s.contract.raw.rejects p x) :
    ∃ opt c cs, book p x = some (opt,.invalid c cs) := by
  obtain ⟨opt,d,h⟩ := agree.known ready
  cases d with
  | invalid c cs => exact ⟨_,_,_,h⟩
  | valid b =>
    obtain ⟨_,q,_⟩ := agree.valid _ _ _ _ h
    change (Origins.classify s.thor p x).errors ≠ [] at bad
    rw [q] at bad
    exact (bad rfl).elim

theorem Adequate.sample (agree : Adequate book s) {name text}
    (ok : Statement.Positive s name text) : Example book name text := by
  obtain ⟨attempt,req,state,source,_,ready,pairedReady,yes,both,entry⟩ := ok
  obtain ⟨o,b,src,hit,read,same⟩ := agree.accepted ready.1 yes
  obtain ⟨o',b',_,hit',_⟩ := agree.accepted pairedReady.1 both
  obtain ⟨program,judged,permitted⟩ := entry
  change Origins.classify s.thor attempt.platform req = .accepts program at judged
  cases read.symm.trans judged
  exact ⟨_,_,_,_,_,source,hit,(same.2.1 _).mpr permitted,_,_,hit'⟩

theorem direct {y dst opt} (cfg : Origins.configuration (t.spec rules).thor a.platform x = some opt)
    (ok : Statement.ReadsAtExit (t.spec rules) t.processor a x y dst) : Direct t a x opt y dst := by
  obtain ⟨r,policy,files,seen,read,flags,physical,odin⟩ :=
    Statement.entrySource (t.spec rules) _ ok
  cases Option.some.inj (cfg.symm.trans read)
  obtain ⟨input,_,_,_,settings,cwd,_⟩ := Statement.receipt (s := t.spec rules) cfg rfl
  obtain ⟨cmd,called,ran,tool,env,_⟩ :=
    Odin.independent (policy := t.paths) (engine := t.odin) odin
  have eq : opt.cwd = x.cwd := settings ▸ cwd
  rw [eq] at ran
  exact ⟨r,files,cmd,seen,flags,physical,called,tool,env,ran⟩

theorem deliver (agree : Adequate book (t.spec rules))
    (full : Statement.Full (t.spec rules) t.processor) {opt b}
    (fair : Schedule.Fair a.choices) (use : book a.platform x = some (opt,.valid b)) :
    Output t a x opt b := by
  have ready : Statement.admitted (t.spec rules) a x := ⟨agree.includes use,fair⟩
  obtain ⟨src,read,same⟩ := agree.valid _ _ _ _ use
  by_cases g : generation x
  · obtain ⟨y,dst,done,only,physical,equiv⟩ := full.generation a x src ready g read
    exact ⟨y,dst,done,transport same equiv,fun _ =>
      ⟨only,direct (agree.settings _ _ _ _ use) physical⟩,fun no => (no g).elim⟩
  · obtain ⟨y,dst,done,call,equiv⟩ := full.checked a x src ready g read
    exact ⟨y,dst,done,transport same equiv,fun no => (g no).elim,fun _ => Launch.handedOff call⟩

theorem report {ds} (h : reported (Origins.originals s.thor p x) ds) : OriginalReport x ds :=
  fun n mem => ⟨(h n mem).1,Origins.explained h n mem⟩

theorem complain (agree : Adequate book (t.spec rules))
    (full : Statement.Full (t.spec rules) t.processor) {opt c cs}
    (fair : Schedule.Fair a.choices) (use : book a.platform x = some (opt,.invalid c cs)) :
    Refusal t a x opt c cs := by
  have ready : Statement.admitted (t.spec rules) a x := ⟨agree.includes use,fair⟩
  have read := agree.invalid _ _ _ _ _ use
  have causes : (Origins.classify (t.spec rules).thor a.platform x).errors = c::cs := by
    rw [read]; rfl
  have bad : (t.spec rules).contract.raw.rejects a.platform x := by
    change (Origins.classify _ _ _).errors ≠ []
    rw [causes]; exact List.cons_ne_nil _ _
  have explains {ds} (h : explained (Statement.boundary (t.spec rules) t.processor) a x ds) :
      ds.map cause = c::cs ∧ OriginalReport x ds :=
    ⟨h.2.1.2.trans causes,report (s := t.spec rules) h.2.2.1⟩
  by_cases g : generation x
  · obtain ⟨⟨ds,stop,why,n,mem,right⟩,out⟩ := full.delivery.2 a x ready g bad
    have yes : x.argv.head? = some "transpile" := g
    rw [Refusal,ite_eq_left yes]
    refine ⟨⟨ds,stop,report (s := t.spec rules) (x := paired x) why.2.2.1,n,mem,?_⟩,?_⟩
    · rw [← causes]; exact right
    · rcases out with ⟨ds',exit,h⟩ | ⟨y,done,_⟩
      · exact .inl ⟨ds',exit,explains h⟩
      · obtain ⟨only,seen⟩ := full.intermediate a x y ready g bad done
        exact .inr ⟨g,y,done,only,direct (agree.settings _ _ _ _ use) seen⟩
  · have no : x.argv.head? ≠ some "transpile" := g
    obtain ⟨ds,exit,why⟩ := full.delivery.1.2.2.2 a x ready ⟨g,bad⟩
    have parts := explains why
    rw [Refusal,ite_eq_right no]
    obtain ⟨n,mem,right⟩ := why.2.2.2
    exact ⟨⟨ds,exit,parts.2,n,mem,by rw [← causes]; exact right⟩,.inl ⟨ds,exit,parts⟩⟩

theorem localCommand {c act} (request : Client.Request x c act)
    (mem : act ∈ [.build,.run,.vet]) : ¬generation x := by
  have word := Argv.action request.1
  rw [request.2.2] at word
  change x.argv.head? ≠ some "transpile"
  rw [word]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> decide

theorem combine {opt b post} (output : Output t a x opt b) (notGen : ¬generation x)
    (duty : ∀ y log n, Client.Exit t.processor a x (.done y) log n → post y log n) :
    Delivered t a x b post := by
  obtain ⟨y,dst,ok,same,_,last⟩ := output
  obtain ⟨log,n,seen⟩ := Client.observed ok
  exact ⟨y,dst,log,n,ok,same,last notGen,seen,duty _ _ _ seen⟩

theorem project (agree : Adequate book (t.spec rules))
    (full : Statement.Full (t.spec rules) t.processor) (driver : CommandLaws book t) : Correct book t where
  valid _ _ _ _ := deliver agree full
  invalid _ _ _ _ _ := complain agree full
  build a x opts b c fair valid req :=
    combine (deliver (a := a) agree full fair valid) (localCommand req (by simp))
      (fun y log n => driver.build a x opts b c y log n fair valid req)
  run a x opts b c fair valid req :=
    combine (deliver (a := a) agree full fair valid) (localCommand req (by simp))
      (fun y log n => driver.run a x opts b c y log n fair valid req)
  vet a x opts b c fair valid req :=
    combine (deliver (a := a) agree full fair valid) (localCommand req (by simp))
      (fun y log n => driver.vet a x opts b c y log n fair valid req)
  rejected a x opts d ds c act fair bad mem req := by
    rcases (complain (a := a) agree full fair bad).2 with ⟨ns,stop,_,original⟩ | ⟨gen,_⟩
    · obtain ⟨s,n,seen,h⟩ := driver.reject a x opts d ds c act ns fair bad mem req stop
      exact ⟨ns,s,n,stop,original,seen,h⟩
    · exact (localCommand req mem gen).elim
  edits := driver.rewrites
  locals a x body fair req := by
    obtain ⟨opt,b,valid,expected⟩ := agree.literals a.platform x body req
    obtain ⟨can,host,only⟩ := expected.basic
    obtain ⟨y,dst,done,same,directly,checked⟩ := deliver (a := a) agree full fair valid
    refine ⟨y,dst,done,host _ same.host,same.entry _ can,same.progress _ can,
      fun o ran => only _ (same.safety _ can o ran),?_,checked⟩
    intro gen
    exact ⟨(directly gen).1,opt,(directly gen).2⟩
  ordinary := agree.sample full.control
  warning := agree.sample full.warning
  mandatory := by
    obtain ⟨_,_,source,_,ready,pairedReady,no,both⟩ := full.invalid
    obtain ⟨opts,c,cs,q⟩ := agree.rejected ready.1 no
    exact ⟨_,_,opts,c,cs,source,q,agree.rejected pairedReady.1 both⟩

-- All private data can be chosen while proving this proposition, but
-- no proof can choose the language, native tools or accepted domain.
def Obligations (book : Book) (t : Tools) :=
  ∃ rules, Adequate book (t.spec rules) ∧ Work.Realizes (t.spec rules) t.processor ∧
    CommandLaws book t

theorem discharge (h : Obligations book t) : Correct book t := by
  obtain ⟨rules,agree,work,driver⟩ := h
  exact project agree (Work.discharge work) driver

theorem impossible (h : ¬ Correct book t) : ¬ Obligations book t :=
  fun proof => h (discharge proof)

end Production.Standard
