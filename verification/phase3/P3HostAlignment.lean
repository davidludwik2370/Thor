import P3Host

/- The reference process and the elaborated host job need not have
   identical instruction counts or even the same state type. Every
   matching step must consume time on BOTH sides. Silent prefixes can
   be arbitrarily long but must be finite. -/
namespace Production.Host.Alignment
open PartC
set_option autoImplicit false

structure Cursor (p : Process) where
  clock : Nat
  state : p.Control

variable {p q : Process}

def beginAt (p : Process) : Cursor p := ⟨0,p.initial⟩
def move (c : Cursor p) (s : p.Control) : Cursor p := ⟨c.clock + 1,s⟩
def tick (c : Cursor p) := p.step c.clock c.state
def read (c : Cursor p) (k : Nat) := p.eval k c.clock c.state

inductive Quiet : Cursor p → Cursor p → Prop where
  | stay (a) : Quiet a a
  | step {a b r} : tick a = .advance none r → Quiet (move a r) b → Quiet a b

theorem drop {a b : Cursor p} (xs : Quiet a b) {k z} (hit : read a k = some z) :
    ∃ j ≤ k, read b j = some z := by
  induction xs generalizing k with
  | stay => exact ⟨k,Nat.le_refl _,hit⟩
  | @step a b r h _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      have next : read (move a r) k = some z := by
        have e : read a (k+1) = read (move a r) k := by
          unfold tick at h
          simp [read,Process.eval,h,move]
        exact e.symm.trans hit
      obtain ⟨j,le,ok⟩ := ih next
      exact ⟨j,Nat.le_succ_of_le le,ok⟩

theorem extend {a b : Cursor p} (xs : Quiet a b) {z} (hit : ∃ k, read b k = some z) :
    ∃ j, read a j = some z := by
  induction xs with
  | stay => exact hit
  | @step a b r h _ ih =>
    obtain ⟨j,ok⟩ := ih hit
    refine ⟨j+1,?_⟩
    unfold tick at h
    simpa [read,Process.eval,h,move] using ok

abbrev Rel (p q : Process) := Cursor p → Cursor q → Prop

inductive Pair (R : Rel p q) (a : Cursor p) (b : Cursor q) : Prop where
  | halt {reason final} : tick a = .halt reason final → tick b = .halt reason final → Pair R a b
  | more {ev r s} : tick a = .advance ev r → tick b = .advance ev s →
      R (move a r) (move b s) → Pair R a b

def Align (R : Rel p q) :=
  ∀ a b, R a b → ∃ x y, Quiet a x ∧ Quiet b y ∧ Pair R x y

theorem reverse {R : Rel p q} (h : Align R) : Align (fun b a => R a b : Rel q p) := by
  intro b a pair
  obtain ⟨x,y,l,r,k⟩ := h a b pair
  refine ⟨y,x,r,l,?_⟩
  cases k with
  | halt left right => exact .halt right left
  | more left right rel => exact .more right left rel

theorem replay {R : Rel p q} (ok : Align R)
    {a b} (link : R a b) {z k} (h : read a k = some z) :
    ∃ j, read b j = some z := by
  induction k using Nat.strongRecOn generalizing a b z with
  | ind k ih =>
    obtain ⟨x,y,l,r,step⟩ := ok a b link
    obtain ⟨j,le,done⟩ := drop l h
    apply extend r
    cases j with
    | zero => contradiction
    | succ j =>
      cases step with
      | @halt reason final left right =>
        unfold tick at left right
        simp [read,Process.eval,left] at done
        exact ⟨1,by simp [read,Process.eval,right,done]⟩
      | @more ev u v left right next =>
        unfold tick at left right
        simp [read,Process.eval,left] at done
        obtain ⟨tail,finished,rfl⟩ := done
        obtain ⟨n,valid⟩ := ih j le next (z := tail) finished
        refine ⟨n+1,?_⟩
        have atNext : q.eval n (y.clock+1) v = some tail := valid
        simp [read,Process.eval,right,atNext]

def Equivalent (p q : Process) :=
  ∃ R : Rel p q, Align R ∧ R (beginAt p) (beginAt q)

theorem same (p) : Equivalent p p := by
  refine ⟨Eq,?_,rfl⟩
  rintro a _ rfl
  refine ⟨a,a,.stay _,.stay _,?_⟩
  cases h : tick a with
  | halt => exact .halt h h
  | advance => exact .more h h rfl

theorem exactResult (h : Equivalent p q) : p.result = q.result := by
  obtain ⟨R,aligned,start⟩ := h
  cases hp : p.result with
  | some z =>
    obtain ⟨k,ran⟩ := Process.finished.mp hp
    exact (Process.finished.mpr (replay aligned start (k := k) ran)).symm
  | none =>
    cases hq : q.result with
    | none => rfl
    | some z =>
      obtain ⟨k,ran⟩ := Process.finished.mp hq
      have found : p.result = some z :=
        Process.finished.mpr (replay (reverse aligned) start (k := k) ran)
      rw [hp] at found
      contradiction

theorem bothDiverge (h : Equivalent p q) : p.Continues ↔ q.Continues := by
  rw [← Process.diverges,← Process.diverges,exactResult h]

end Production.Host.Alignment
