import P3VetPath

namespace Production.Standard.Flow.Path
open PartC Vetting
set_option autoImplicit false

variable {m : Machine}

-- A stopped program or a failed prefix offers no further operation to
-- check. Shorter prefixes have their own independent obligations.
def attempt (d : Machine) (w : Witness) : Option (Cursor d × Move d) := do
  let pos ← follow d w.start w.choices
  match action (m := d) pos.1 w.last with
  | .inl _ => none
  | .inr e => some (pos,e)

theorem found {pos e w} :
    attempt m w = some (pos,e) ↔ follow m w.start w.choices = some pos ∧
      action (m := m) pos.1 w.last = .inr e := by
  unfold attempt
  simp only [bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨pair,hit,ok⟩
    split at ok
    · contradiction
    · rename_i move step
      cases ok
      exact ⟨hit,step⟩
  · rintro ⟨hit,step⟩
    exact ⟨pos,hit,by rw [step]⟩

theorem offered {q : Config m} {hist e} :
    Vetting.Reach (memory m) q hist ∧ Tried m q e ↔
      ∃ w, attempt m w = some ((q,hist.reverse),e) := by
  constructor
  · rintro ⟨path,n,step⟩
    obtain ⟨s,ns,go⟩ := executable path
    exact ⟨⟨s,ns,n⟩,found.mpr ⟨go,step⟩⟩
  · rintro ⟨w,hit⟩
    obtain ⟨go,step⟩ := found.mp hit
    exact ⟨reachable.mpr ⟨_,_,go⟩,w.last,step⟩

def clear (d : Machine) (w : Witness) :=
  (attempt d w).all fun (p,e) => passes p.1.1 e.access

def Started (d : Machine) :=
  ∃ s : Start, (admit d s).isSome

-- Universally testing every finite prefix includes faults along infinite
-- runs. The equivalence places no upper bound on the length of a run or
-- on the number of alternatives at an individual step.
theorem safe :
    Safe (memory m) ↔ Started m ∧ ∀ w, clear m w := by
  constructor
  · rintro ⟨⟨q,args,stdin,entry⟩,ok⟩
    refine ⟨⟨⟨args,stdin⟩,Option.isSome_iff_exists.mpr ⟨q,admitIff.mpr entry⟩⟩,fun w => ?_⟩
    unfold clear
    cases hit : attempt m w with
    | none => rfl
    | some pair =>
      obtain ⟨⟨prev,back⟩,e⟩ := pair
      obtain ⟨go,edge⟩ := found.mp hit
      refine passesIff.mpr (fun a op => ?_)
      exact ok prev _ (steps go) e.site a e.after ⟨e,⟨w.last,edge⟩,rfl,op,rfl⟩
  · rintro ⟨⟨s,entry⟩,ok⟩
    obtain ⟨q,entered⟩ := Option.isSome_iff_exists.mp entry
    refine ⟨⟨q,s.args,s.stdin,admitIff.mp entered⟩,?_⟩
    rintro prev hist path site a r ⟨e,tried,rfl,op,rfl⟩
    obtain ⟨w,hit⟩ := offered.mp ⟨path,tried⟩
    have valid := ok w
    rw [clear,hit] at valid
    exact passesIff.mp valid a op

-- Match the final event precisely, allowing the preceding events to be
-- an ordered subsequence. Each repeated site uses a distinct visit.
def displayed (history : List Site) (site : Site) (shown : List Site) :=
  shown.getLast? == some site && shown.dropLast.isSublist history

theorem matchesTrace {hist p shown} :
    displayed hist p shown ↔ ∃ prior, shown = prior ++ [p] ∧ prior.Sublist hist := by
  rw [displayed,Bool.and_eq_true,beq_iff_eq,List.isSublist_iff_sublist]
  constructor
  · rintro ⟨last,sub⟩
    obtain ⟨prior,rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨prior,rfl,by simpa only [List.dropLast_concat] using sub⟩
  · rintro ⟨prior,rfl,sub⟩
    exact ⟨List.getLast?_concat,by rwa [List.dropLast_concat]⟩

def identifiable : Access → Bool
  | .unsupported => false
  | _ => true

theorem recognized {a} : identifiable a ↔ known a := by
  cases a <;> simp [identifiable,known]

def matchesMove (q : Config m) (back : List Site) (e : Move m) (shown : List Site) :=
  match e.site,e.access with
  | some site,some op => identifiable op && !(permitted q.1 op) &&
      displayed back.reverse site shown
  | _,_ => false

def witness (d : Machine) (w : Witness) (shown : List Site) :=
  (attempt d w).any fun ((q,back),e) => matchesMove q back e shown

theorem failure {shown} :
    Failure (memory m) shown ↔ ∃ w, witness m w shown := by
  constructor
  · rintro ⟨q,hist,site,a,r,prior,path,⟨e,tried,loc,kind,rfl⟩,named,bad,eq,sub⟩
    obtain ⟨w,hit⟩ := offered.mp ⟨path,tried⟩
    refine ⟨w,?_⟩
    rw [witness,hit]
    change matchesMove (m := m) q hist.reverse e shown
    simp only [matchesMove,loc,kind,List.reverse_reverse,Bool.and_eq_true,recognized,
      Bool.not_eq_true',←Bool.not_eq_true,permittedIff,matchesTrace]
    exact ⟨⟨named,bad⟩,prior,eq,sub⟩
  · rintro ⟨w,ok⟩
    unfold witness at ok
    cases hit : attempt m w with
    | none => rw [hit] at ok; contradiction
    | some pair =>
      obtain ⟨⟨q,back⟩,e⟩ := pair
      rw [hit] at ok
      change matchesMove (m := m) q back e shown = true at ok
      unfold matchesMove at ok
      split at ok
      · rename_i p a loc kind
        simp only [Bool.and_eq_true,recognized,Bool.not_eq_true',←Bool.not_eq_true,
          permittedIff,matchesTrace] at ok
        obtain ⟨⟨knownOp,bad⟩,prior,eq,sub⟩ := ok
        obtain ⟨go,edge⟩ := found.mp hit
        exact ⟨q,_,p,a,e.after,prior,steps go,⟨e,⟨w.last,edge⟩,loc,kind,rfl⟩,knownOp,bad,eq,sub⟩
      · contradiction

end Production.Standard.Flow.Path
