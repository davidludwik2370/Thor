import P3HostAlignment

/- The independent source evaluator may use any type for an intermediate
   control state. To obtain a host job, keep a private step index and
   reconstruct that state from the finite prefix. The index is never
   the allocator's generation supply. No cutoff, terminal result, native
   execution or evidence of termination is an input to this definition. -/
namespace Production.Host.Replay
open PartC Alignment
set_option autoImplicit false

def counter (n : Nat) : Heap := ⟨⟨[],[],[],[],[],[]⟩,n⟩

def one (p : Process) (h : Heap) : Eval.Primitive :=
  match p.step h.next (p.state h.next) with
  | .halt why final => .stop why ⟨final,0⟩
  | .advance event _ => .resume [] (counter (h.next+1)) event

def code (p : Process) (site : Site) :=
  Eval.Code.loop site (.step (one p)) Eval.nop

def job (p : Process) (site : Site) : Job :=
  ⟨⟨counter 0,code p site⟩,fun _ => none,fun _ => 0⟩

variable (p : Process) (site : Site)

def frames := [Eval.Frame.iteration site (.step (one p)) Eval.nop]

def ready (n clock : Nat) : Cursor (job p site).process :=
  ⟨clock,⟨counter n,.step (one p),frames p site⟩⟩

def restored (n : Nat) : Eval.State :=
  ⟨counter n,Eval.nop,frames p site⟩

def revisit (n : Nat) : Eval.State :=
  ⟨counter n,Eval.nop,[.thenDo fun _ => code p site]⟩

def body (n : Nat) : Eval.State :=
  ⟨counter n,code p site,[]⟩

theorem restart (n t : Nat) :
    Quiet (p := (job p site).process) ⟨t,restored p site n⟩ (ready p site n (t+3)) :=
  .step (r := revisit p site n) rfl
    (.step (r := body p site n) rfl
      (.step (r := (ready p site n (t+3)).state) rfl (.stay _)))

def link : Rel p (job p site).process :=
  fun a b => a.state = p.state a.clock ∧ ∃ t, Quiet b (ready p site a.clock t)

theorem align : Align (link p site) := by
  rintro a b ⟨state,t,paused⟩
  refine ⟨a,ready p site a.clock t,.stay _,paused,?_⟩
  cases h : p.step a.clock (p.state a.clock) with
  | halt why final =>
    refine .halt (reason := why) (final := final) ?_ ?_
    · unfold tick; rw [state,h]
    · change (match one p (counter a.clock) with
        | .resume vs h' event => Tick.advance event (Eval.State.mk h' (.finish (.normal vs)) (frames p site))
        | .stop reason h' => Tick.halt reason h'.shared) = _
      simp only [one,counter,h]
      rfl
  | advance ev next =>
    refine .more (ev := ev) (r := next) (s := restored p site (a.clock+1)) ?_ ?_ ?_
    · unfold tick; rw [state,h]
    · change (match one p (counter a.clock) with
        | .resume vs h' event => Tick.advance event (Eval.State.mk h' (.finish (.normal vs)) (frames p site))
        | .stop reason h' => Tick.halt reason h'.shared) = _
      simp only [one,counter,h]
      rfl
    · refine ⟨?_,(t+1)+3,restart p site (a.clock+1) (t+1)⟩
      simp only [move,Process.state,h]

theorem equivalent : Equivalent p (job p site).process :=
  ⟨link p site,align p site,rfl,1,.step (r := (ready p site 0 1).state) rfl (.stay _)⟩

theorem sameResult : result (job p site) = p.result :=
  (exactResult (equivalent p site)).symm

theorem sameDivergence : Continues (job p site) ↔ p.Continues :=
  (bothDiverge (equivalent p site)).symm

end Production.Host.Replay
