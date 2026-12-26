import P3GeneralTraceFiles
import P3GeneralOwnerSettlement

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime
set_option autoImplicit false

variable {α : Type} (p : Project α)

-- A registration precedes the continuation of this exact binding.
-- The operation is silent. Only a separate release can pay its debt.
def bindings (q : Flow.Config p.machine) : Safety.BindingEvent :=
  match (show State α from q.2).current with
  | .located a (.advance none none _) => [(a.localSlot.declared.1,a.allocation)]
  | _ => []

def labels : Safety.Labels p.machine := ⟨paths p,fun q _ => bindings p q⟩

abbrev Point := Flow.Config p.machine × Flow.Move p.machine
def event (z : Point p) : Row × Safety.BindingEvent :=
  (row (paths p) z.1 z.2,bindings p z.1)

def walk : Nat → Flow.Config p.machine → Option (List (Point p) × Flow.Answer)
  | 0,_ => none
  | n+1,q =>
    match Flow.first (m := p.machine) q with
    | .inl result => some ([],⟨[],result,q.1.shared⟩)
    | .inr e => do
      guard (Flow.passes q.1 e.access && Recorded.identified (row (paths p) q e))
      let (zs,a) ← walk n e.after
      return ((q,e)::zs,{a with output := e.out.toList ++ a.output})

-- This relation retains the intermediate configurations for later
-- slicing at *any* call, including repeated visits to a single site.
inductive Steps : Flow.Config p.machine → List (Point p) → Flow.Config p.machine → Prop where
  | done (q) : Steps q [] q
  | next {q e tail k} : Flow.Tried p.machine q e →
      (∀ a, e.access = some a → Vetting.legal q.1 a) →
      Steps e.after tail k → Steps q ((q,e)::tail) k

variable {p} {q k : Flow.Config p.machine} {zs : List (Point p)} {n : Nat} {a : Flow.Answer}

theorem walked (ran : walk p n q = some (zs,a)) :
    Recorded.collect (paths p) n q = some (zs.map (fun z => (event p z).1),a) ∧
    ∃ last, Steps p q zs last ∧ Flow.first (m := p.machine) last = .inl a.result ∧
      last.1.shared = a.shared := by
  induction n generalizing q zs a with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ran
    cases hit : Flow.first (m := p.machine) q with
    | inl stop =>
      rw [hit] at ran
      cases ran
      exact ⟨by simp [Recorded.collect,hit],q,.done _,hit,rfl⟩
    | inr e =>
      rw [hit] at ran
      obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨tail,answer⟩,more,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
      obtain ⟨trace,last,chain,stop,heap⟩ := ih more
      simp [guard,failure] at ok
      refine ⟨?_,last,.next ⟨0,hit⟩ (Flow.passesIff.mp ok.1) chain,stop,heap⟩
      simp [Recorded.collect,hit,ok,trace,guard]
      <;> rfl

theorem extracted (ran : Steps p q zs k) :
    Safety.Recorded (labels p) q (zs.map (event p)) k := by
  induction ran with
  | done => exact .nil _
  | next atStep legal _ ih => exact .cons atStep legal ih

theorem splitAt (ran : Steps p q zs k) (i : Nat) :
    ∃ mid, Steps p q (zs.take i) mid ∧ Steps p mid (zs.drop i) k := by
  induction ran generalizing i with
  | done => exact ⟨_,by simp; exact .done _,by simp; exact .done _⟩
  | next atStep legal rest ih =>
    cases i with
    | zero => exact ⟨_,.done _,.next atStep legal rest⟩
    | succ i =>
      obtain ⟨mid,left,right⟩ := ih i
      exact ⟨mid,.next atStep legal left,right⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay
