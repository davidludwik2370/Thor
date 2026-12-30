namespace Practical.Calls.Stack
set_option autoImplicit false

-- A state may contain the entire heap and ledger. Return continuations
-- receive the actual child state. No equality of pre/post heaps is assumed.
inductive Move (K S : Type) where
  | step (after : S)
  | invoke (key : K) (args : S) (resume : S → S)
  | done
  | trap
  | gap

variable {K S : Type}
structure Code (K S : Type) where
  next : K → S → Nat → Move K S
  legal : K → S → Move K S → Prop

structure Spec (K S : Type) where
  enter : K → S → Prop
  post : K → S → S → Prop
  here : K → S → S → Prop

def localRule (a : Spec K S) (k : K) (entry : S) : Move K S → Prop
  | .step s => a.here k entry s
  | .invoke child args resume =>
    a.enter child args ∧ ∀ out, a.post child args out → a.here k entry (resume out)
  | .done => True
  | .trap => True
  | .gap => False

-- The only recursive hypothesis allowed at a site is the callee's
-- postcondition, used only for the resume edge. Every body, including
-- each member of a cycle, must justify every local step separately.
structure Closed (p : Code K S) (a : Spec K S) : Prop where
  start : ∀ k e, a.enter k e → a.here k e e
  check : ∀ k e s, a.here k e s → ∀ i, p.legal k s (p.next k s i) ∧
    localRule a k e (p.next k s i) ∧ (p.next k s i = .done → a.post k e s)

structure Frame (K S : Type) where
  key : K
  entry : S
  resume : S → S

abbrev Chain (K S : Type) := List (Frame K S)
structure State (K S : Type) where
  key : K
  entry : S
  now : S
  stack : Chain K S

variable {p : Code K S} {a : Spec K S} {root : K} {initial : S}
def beginAt (k : K) (s : S) : State K S := ⟨k,s,s,[]⟩

inductive Step (p : Code K S) (q : State K S) : State K S → Prop where
  | more {i t} : p.next q.key q.now i = .step t → Step p q { q with now := t }
  | push {i k args r} : p.next q.key q.now i = .invoke k args r →
      Step p q ⟨k,args,args,⟨q.key,q.entry,r⟩::q.stack⟩
  | pop {i f fs} : p.next q.key q.now i = .done → q.stack = f::fs →
      Step p q ⟨f.key,f.entry,f.resume q.now,fs⟩

inductive Prefix (p : Code K S) (k : K) (s : S) : State K S → Prop where
  | start : Prefix p k s (beginAt k s)
  | next {q t} : Prefix p k s q → Step p q t → Prefix p k s t

inductive Linked (a : Spec K S) (root : K) (initial : S) :
    K → S → Chain K S → Prop where
  | base : Linked a root initial root initial []
  | saved {k e fs child args r} : Linked a root initial k e fs →
    (∀ out, a.post child args out → a.here k e (r out)) →
    Linked a root initial child args (⟨k,e,r⟩::fs)

variable {q : State K S}

theorem invariant (ok : Closed p a) (init : a.enter root initial)
    (ran : Prefix p root initial q) :
    a.here q.key q.entry q.now ∧ Linked a root initial q.key q.entry q.stack := by
  induction ran with
  | start => exact ⟨ok.start _ _ init,.base⟩
  | @next q t _ step ih =>
    obtain ⟨here,chain⟩ := ih
    cases step with
    | @more i t act =>
      have valid := (ok.check _ _ _ here i).2.1
      rw [act] at valid
      exact ⟨valid,chain⟩
    | @push i child args r act =>
      have valid := (ok.check _ _ _ here i).2.1
      rw [act,localRule] at valid
      exact ⟨ok.start _ _ valid.1,.saved chain valid.2⟩
    | @pop i f fs act shape =>
      have result := (ok.check _ _ _ here i).2.2 act
      rw [shape] at chain
      cases chain with | saved prev use => exact ⟨use _ result,prev⟩

theorem attempted (ok : Closed p a) (init : a.enter root initial)
    (ran : Prefix p root initial q) (i : Nat) :
    p.legal q.key q.now (p.next q.key q.now i) ∧ p.next q.key q.now i ≠ .gap := by
  obtain ⟨here,_⟩ := invariant ok init ran
  obtain ⟨legal,valid,_⟩ := ok.check _ _ _ here i
  exact ⟨legal,fun bad => by rw [bad] at valid; exact valid⟩

theorem entry (ok : Closed p a) (init : a.enter root initial)
    (ran : Prefix p root initial q) {i k args resume}
    (call : p.next q.key q.now i = .invoke k args resume) : a.enter k args := by
  have valid := (ok.check _ _ _ (invariant ok init ran).1 i).2.1
  rw [call,localRule] at valid
  exact valid.1

theorem returns (ok : Closed p a) (init : a.enter root initial)
    (ran : Prefix p root initial q) {i} (rest : q.stack = [])
    (done : p.next q.key q.now i = .done) : a.post root initial q.now := by
  obtain ⟨here,chain⟩ := invariant ok init ran
  have result := (ok.check _ _ _ here i).2.2 done
  rw [rest] at chain
  cases chain
  exact result

end Practical.Calls.Stack
