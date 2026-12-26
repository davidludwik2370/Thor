import P3ProcessHost

/- Account for every verdict in an actual compiler prefix. A matching
   analysis in another invocation, or a different prefix of this one,
   is not enough. The end state and the log must be the same. -/
namespace Production.Standard.Provision.Process
open PartC Native
set_option autoImplicit false

variable {k : Kernel} {first last : Cursor k} {before after : Native.Record} {r : Report}

theorem added {e} (member : r ∈ (observe before e).reports) :
    r ∈ before.reports ∨ e = some (.verdict r) := by
  cases e with
  | none => exact .inl member
  | some op =>
    cases op <;> simp [observe,record] at member ⊢ <;> try assumption
    · split at member <;> exact member
    · exact member.imp_right Eq.symm

theorem emitted (seen : k.instruction first = .next (some (.verdict r)) last) :
    ∃ q s ok next, first = .running q (some s) ∧ last = .running next none ∧
      k.step q = .analysis (.printed ok (display r)) next ∧ r.analysis = s.result ok := by
  cases first with
  | waiting => contradiction
  | running q s =>
    change project s (k.step q) = _ at seen
    cases orig : k.step q <;> rw [orig] at seen <;> simp only [project] at seen <;> try contradiction
    · rename_i op _
      cases op with
      | none => cases seen
      | some a => cases a <;> cases seen
    · rename_i m next
      cases typed : account s m with
      | none => rw [typed] at seen; contradiction
      | some pair =>
        obtain ⟨u,v⟩ := pair
        rw [typed] at seen
        cases v with
        | none => cases seen
        | some printedReport =>
          cases seen
          obtain ⟨_,_,h,h',h'',real⟩ := printed typed
          subst s m u
          exact ⟨_,_,_,_,rfl,rfl,orig,real⟩
    · split at seen <;> cases seen
    · split at seen <;> cases seen

def PrintedFrom (k : Kernel) (first : Cursor k) (before : Native.Record)
    (last : Cursor k) (after : Native.Record) (r : Report) (s : Session) (ok : Bool) :=
  ∃ q next middle,
    Prefix k.host.direct first before (.running q (some s)) middle ∧
    k.step q = .analysis (.printed ok (display r)) next ∧
    r.analysis = s.result ok ∧
    Prefix k.host.direct (.running next none) (record middle (.verdict r)) last after

def Emitted (k : Kernel) (first : Cursor k) (before : Native.Record)
    (last : Cursor k) (after : Native.Record) (r : Report) :=
  ∃ s ok, PrintedFrom k first before last after r s ok

theorem cut {cpu : Processor} {q t : cpu.State} (path : Prefix cpu q before t after)
    (member : r ∈ after.reports) :
    r ∈ before.reports ∨ ∃ u v middle, Prefix cpu q before u middle ∧
      cpu.step u = .next (some (.verdict r)) v ∧
      Prefix cpu v (record middle (.verdict r)) t after := by
  induction path with
  | here => exact .inl member
  | query tick _ ih =>
    rcases ih member with earlier | ⟨u,v,middle,path,hit,rest⟩
    · exact .inl earlier
    · exact .inr ⟨u,v,middle,.query tick path,hit,rest⟩
  | step tick tail ih =>
    rcases ih member with earlier | ⟨u,v,middle,path,hit,rest⟩
    · rcases added earlier with old | rfl
      · exact .inl old
      exact .inr ⟨_,_,_,.here _ _,tick,tail⟩
    · exact .inr ⟨u,v,middle,.step tick path,hit,rest⟩

theorem origin (path : Prefix k.host.direct first before last after)
    (member : r ∈ after.reports) :
    r ∈ before.reports ∨ Emitted k first before last after r := by
  rcases cut path member with prior | ⟨u,v,middle,left,hit,right⟩
  · exact .inl prior
  change Cursor k at u v
  obtain ⟨q,s,ok,next,rfl,rfl,printedHere,agreement⟩ := emitted (k := k) hit
  exact .inr ⟨s,ok,q,next,middle,left,printedHere,agreement,right⟩

theorem sameAnalysis {m : SiteModel} {a : Attempt} {x ans n}
    (exit : Client.Exit m.direct.processor a x ans after n) (member : r ∈ after.reports) :
    ∃ artifact last out,
      m.kernel.rust (kit a.platform) Revision.sources buildArgs = some artifact ∧
      Emitted m.kernel (.running (m.kernel.start (initial Revision.sources a x artifact.bytes)) none)
        (empty x) last after r ∧ m.kernel.instruction last = .exit n out ∧
      finalize after n out = ans := by
  obtain ⟨bin,last,out,built,path,stop,result⟩ := exit
  change (m.kernel.rust (kit a.platform) Revision.sources buildArgs).map Artifact.bytes =
    some bin at built
  obtain ⟨artifact,ok,rfl⟩ := Option.map_eq_some_iff.mp built
  rcases origin (k := m.kernel) path member with old | found
  · simp [empty] at old
  · exact ⟨artifact,last,out,ok,found,stop,result⟩

end Production.Standard.Provision.Process
