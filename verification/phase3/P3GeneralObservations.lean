import P3GeneralSource

/- Matching behavior must not require matching Lean state types. Use the
   actual attempted operations at every reachable legal prefix, including
   the first failing operation, with the pre-operation heap and the path.
   An opaque access cannot simply be omitted by a different representation. -/
namespace Production.Standard.General
open PartC Vetting Primary
set_option autoImplicit false

def attempted (s : Source) (trace : List Site) (site : Option Site) (heap : Heap)
    (op : Access) := ∃ q r, Vetting.Reach s q trace ∧ s.heap q = heap ∧ s.step q site (some op) r

structure Accesses (s t : Source) : Prop where
  inhabited : (∃ q, s.initial q) ↔ (∃ q, t.initial q)
  operations : ∀ trace site h op, attempted s trace site h op ↔ attempted t trace site h op

variable {s t : Source}

theorem Accesses.swap (h : Accesses s t) : Accesses t s :=
  ⟨h.inhabited.symm,fun tr pos heap op => (h.operations tr pos heap op).symm⟩

theorem Accesses.safe (h : Accesses s t) (ok : Safe s) : Safe t := by
  refine ⟨h.inhabited.mp ok.1,?_⟩
  intro q tr reach pos act r step
  obtain ⟨v,w,seen,heap,event⟩ := (h.operations tr pos _ act).mpr ⟨q,r,reach,rfl,step⟩
  rw [← heap]
  exact ok.2 v tr seen pos act w event

theorem Accesses.trace (h : Accesses s t) {tr} (bad : Failure s tr) : Failure t tr := by
  obtain ⟨q,history,pos,act,r,prior,prefixPath,step,recognized,illegal,eq,sub⟩ := bad
  obtain ⟨v,w,path,heap,event⟩ := (h.operations history _ _ act).mp ⟨q,r,prefixPath,rfl,step⟩
  exact ⟨v,history,pos,act,w,prior,path,event,recognized,by rw [heap]; exact illegal,eq,sub⟩

theorem Accesses.sound (h : Accesses s t) {report status}
    (ok : Sound s report status) : Sound t report status := by
  unfold Sound at *
  cases choice : report.verdict <;> rw [choice] at ok
  · exact ⟨ok.1,ok.2.1,ok.2.2.1,h.safe ok.2.2.2⟩
  · exact ⟨ok.1,h.trace ok.2⟩
  · exact ok

theorem Accesses.vetted (h : Accesses s t) (cmd log status) :
    Client.Vetted s cmd log status → Client.Vetted t cmd log status := by
  rintro ⟨mode,issued,child,publication,r,shown,ok,bounds,counted⟩
  exact ⟨mode,issued,child,publication,r,shown,h.sound ok,bounds,counted⟩

-- Copy only the representation of the access machine before comparing
-- the remaining specifications. ABI, may, must, host traces and permitted
-- contexts must all agree, including partial and infinite observations.
structure Equivalent (b v : Behavior) : Prop where
  meaning : {b with memory := v.memory} = v
  accesses : Accesses b.memory v.memory

inductive Related : Decision → Decision → Prop where
  | valid {b v} : Equivalent b v → Related (.valid b) (.valid v)
  | invalid (first rest) : Related (.invalid first rest) (.invalid first rest)

theorem Related.swap {d e} (h : Related d e) : Related e d := by
  cases h with
  | invalid => exact .invalid _ _
  | @valid b v eq =>
    refine .valid ⟨?_,eq.accesses.swap⟩
    rw [← eq.meaning]

theorem Related.duty {d e tools a x c opt} (h : Related d e) (ok : Duty tools a x c opt d) :
    Duty tools a x c opt e := by
  cases h with
  | invalid => exact ok
  | @valid b v same =>
    obtain ⟨goal,unchanged⟩ := ok
    refine ⟨?_,unchanged⟩
    obtain ⟨meaning,access⟩ := same
    rw [← meaning]
    unfold outcome at goal ⊢
    cases mode : c.action <;> rw [mode] at goal <;> try exact goal
    all_goals
      obtain ⟨out,prg,log,status,delivered,preserved,checked,exit,post⟩ := goal
      have transport : Preserved {b with memory := v.memory} prg out :=
        ⟨preserved.abi,preserved.host,preserved.entry,preserved.progress,
          preserved.safety,preserved.required⟩
      refine ⟨out,prg,log,status,delivered,transport,checked,exit,?_⟩
      first | exact post | exact access.vetted _ _ _ post

end Production.Standard.General
