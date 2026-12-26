import P3RuntimeCode

namespace Production.Standard.Flow.Realize
open PartC
set_option autoImplicit false

variable (m : Machine) (q : Config m) (past : List Nat)

def relation := Eval.motion (fun _ => none)
noncomputable def pending := [Eval.Frame.iteration label (draw m q) Eval.nop]
noncomputable def ready := Eval.State.mk (hidden past) (loop m q) []
noncomputable def chosen (n : Nat) :=
  Eval.State.mk (hidden past) (.step (action m q n)) (pending m q)

theorem select (n : Nat) : Steps relation (ready m q past) [] (chosen m q past n) := by
  have choose : relation ⟨hidden past,draw m q,pending m q⟩
      (.advance none (chosen m q past n)) := by
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ k => exact ⟨k+1,rfl⟩
  exact .cons (out := none) ⟨0,rfl⟩ (.cons choose (.nil _))

theorem reenter :
    Steps relation ⟨hidden past,Eval.nop,pending m q⟩ [] (ready m q past) :=
  .cons (out := none) (r := ⟨hidden past,Eval.nop,[.thenDo fun _ => loop m q]⟩)
    ⟨0,rfl⟩ (.cons (out := none) ⟨0,rfl⟩ (.nil _))

theorem next {n out r} (hit : tick m n (replay m q past) = .advance out r) :
    replay m q (n::past) = r ∧
      Steps relation (ready m q past) out.toList (ready m q (n::past)) := by
  have op : action m q n (hidden past) = .resume [] (hidden (n::past)) out := by
    simp [action,hidden] at *
    rw [hit]
  have ran : relation (chosen m q past n)
      (.advance out ⟨hidden (n::past),Eval.nop,pending m q⟩) := by
    refine ⟨0,?_⟩
    simp only [chosen,Eval.tick,op]
    rfl
  refine ⟨by rw [replay,hit],?_⟩
  simpa using stepsTrans (select m q past n) (.cons ran (reenter m q (n::past)))

theorem stop {n why state} (hit : tick m n (replay m q past) = .halt why state) :
    relation (chosen m q past n) (.halt why state) := by
  have op : action m q n (hidden past) = .stop why ⟨state,0⟩ := by
    simp only [action,hidden,hit]
  refine ⟨0,?_⟩
  simp only [chosen,Eval.tick,op]

-- A witness for each actual input choice suffices. No uniform time
-- bound across inputs or between two visible effects is necessary.
theorem trace {start finish es} (ran : Steps (motion m) start es finish)
    (atStart : replay m q past = some start) :
    ∃ later, replay m q later = some finish ∧
      Steps relation (ready m q past) es (ready m q later) := by
  induction ran generalizing past with
  | nil => exact ⟨past,atStart,.nil _⟩
  | @cons a b c ev xs edge _ ih =>
    obtain ⟨n,h⟩ := (advances m a b ev).mpr edge
    rw [← atStart] at h
    obtain ⟨recorded,ran⟩ := next m q past h
    obtain ⟨later,finish,rest⟩ := ih _ recorded
    exact ⟨later,finish,stepsTrans ran rest⟩

theorem terminal {es why state} (seen : Observed (motion m) q (.finite es why state)) :
    Observed relation (ready m q []) (.finite es why state) := by
  obtain ⟨endAt,steps,last⟩ := seen
  obtain ⟨ns,stored,ran⟩ := trace m q [] steps rfl
  obtain ⟨n,done⟩ := (stops m endAt why state).mpr last
  rw [← stored] at done
  exact ⟨_,by simpa using stepsTrans ran (select m q ns n),stop m q ns done⟩

theorem arbitrary (outside : replay m q past = none) (es : List Effect) (why state) :
    Observed relation (ready m q past) (.finite es why state) := by
  induction es generalizing past with
  | nil =>
    let t := Tick.halt (S := Unit) why state
    exact ⟨_,select m q past (Choices.order t),stop m q past (by
      rw [outside,afterFault]; rfl)⟩
  | cons x xs ih =>
    let t := Tick.advance (some x) ()
    have edge : tick m (Choices.order t) (replay m q past) = .advance (some x) none := by
      rw [outside,afterFault]; rfl
    obtain ⟨recorded,ran⟩ := next m q past edge
    obtain ⟨last,tail,done⟩ := ih _ recorded
    exact ⟨last,stepsTrans ran tail,done⟩

theorem finite {es why state} (seen : Allows m q (.finite es why state)) :
    Observed relation (ready m q []) (.finite es why state) := by
  rcases seen with ok | ⟨atFault,earlier,steps,bad,prior⟩
  · exact terminal m q ok
  · obtain ⟨ns,stored,ran⟩ := trace m q [] steps rfl
    obtain ⟨n,edge⟩ := (lost m atFault).mpr bad
    rw [← stored] at edge
    obtain ⟨recorded,transition⟩ := next m q ns edge
    obtain ⟨suffix,rfl⟩ := (show earlier <+: es from prior)
    obtain ⟨last,tail,done⟩ := arbitrary m q _ recorded suffix why state
    exact ⟨last,stepsTrans ran (stepsTrans transition tail),done⟩

end Production.Standard.Flow.Realize
