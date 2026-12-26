import P3FlowChecks

/- A concrete source path records the startup inputs and the local choice
   of each transition. It never supplies a control, heap or instruction.
   The last choice attempts an operation but cannot advance past it. -/
namespace Production.Standard.Flow.Path
open PartC Vetting
set_option autoImplicit false

structure Start where
  args : List String
  stdin : ThorInput.Bytes

structure Witness where
  start : Start
  choices : List Nat
  last : Nat

variable {m : Machine}

abbrev Cursor (d : Machine) := Config d × List Site

def action (q : Config m) (n : Nat) :=
  perform m q.1 (m.next q.2 n)

-- Store the history backwards so a path of length n does not cost n
-- copies of the whole prefix. Silent operations still consume a choice.
def tick : Option (Cursor m) → Nat → Option (Cursor m)
  | none,_ => none
  | some (q,back),n =>
    match action (m := m) q n with
    | .inl _ => none
    | .inr e =>
      if passes q.1 e.access then some (e.after,e.site.toList ++ back) else none

def admit (d : Machine) (s : Start) :=
  if s.stdin.all (· < 256) then enter d (initial s.args s.stdin) else none

theorem admitIff {s q} : admit m s = some q ↔
    Scope.bytes s.stdin ∧ enter m (initial s.args s.stdin) = some q := by
  simp [admit,Scope.bytes,List.all_eq_true]

def follow (d : Machine) (s : Start) (ns : List Nat) :=
  ns.foldl (tick (m := d)) ((admit d s).map (·,[]))

theorem snoc (s : Start) (ns : List Nat) (n : Nat) :
    follow m s (ns ++ [n]) = tick (m := m) (follow m s ns) n := by
  simp [follow,List.foldl_append]

theorem steps {q : Config m} {back : List Site} {s ns}
    (h : follow m s ns = some (q,back)) : Vetting.Reach (memory m) q back.reverse := by
  rw [←List.reverse_reverse ns] at h
  generalize ns.reverse = xs at h
  induction xs generalizing q back with
  | nil =>
    simp only [follow,List.reverse_nil,List.foldl_nil,Option.map_eq_some_iff] at h
    obtain ⟨x,entry,eq⟩ := h
    cases eq
    exact .start ⟨s.args,s.stdin,admitIff.mp entry⟩
  | cons n tail ih =>
    rw [List.reverse_cons,snoc] at h
    cases prior : follow m s tail.reverse with
    | none => rw [prior] at h; contradiction
    | some pair =>
      obtain ⟨prev,hist⟩ := pair
      rw [prior,tick] at h
      split at h
      · contradiction
      · rename_i e edge
        split at h
        · rename_i ok
          cases h
          have rev : e.site.toList.reverse = e.site.toList := by cases e.site <;> rfl
          rw [List.reverse_append,rev]
          exact .next (ih prior) (site := e.site) (op := e.access)
            ⟨e,⟨n,edge⟩,rfl,rfl,rfl⟩ (passesIff.mp ok)
        · contradiction

theorem executable {q : (memory m).State} {hist}
    (h : Vetting.Reach (memory m) q hist) :
    ∃ s ns, follow m s ns = some (q,hist.reverse) := by
  induction h with
  | start initialState =>
    obtain ⟨args,stdin,entry⟩ := initialState
    have hit := (admitIff (m := m) (s := ⟨args,stdin⟩)).mpr entry
    exact ⟨⟨args,stdin⟩,[],by simp [follow,hit]; rfl⟩
  | @next prev next prior site op _ edge allowed ih =>
    obtain ⟨s,ns,hit⟩ := ih
    obtain ⟨e,⟨n,choose⟩,rfl,rfl,rfl⟩ := edge
    refine ⟨s,ns ++ [n],?_⟩
    have rev : e.site.toList.reverse = e.site.toList := by cases e.site <;> rfl
    rw [snoc,hit]
    change tick (m := m) (some ((prev : Config m),prior.reverse)) n = _
    rw [tick.eq_def]
    have ok : passes prev.fst e.access := passesIff.mpr allowed
    simp only [action,choose,ok,↓reduceIte,List.reverse_append,rev]
    rfl

theorem reachable {q : Config m} {hist} :
    Vetting.Reach (memory m) q hist ↔ ∃ s ns, follow m s ns = some (q,hist.reverse) := by
  refine ⟨executable,?_⟩
  rintro ⟨s,ns,hit⟩
  simpa only [List.reverse_reverse] using steps hit

end Production.Standard.Flow.Path
