import MsCut

namespace Practical.Memory.Fragment
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Practical.Verdicts Practical.Cleanup Program
set_option autoImplicit false

-- One bounded fragment between loop heads. The operational state carries
-- the pending stack, the current slots, and the heap left by earlier defers.
abbrev Point := Config machine
def choices : Probe.Plan machine := ⟨fork,Program.complete⟩
def ticket (q : Point) (e : Move machine) :=
  (resolve q e).all (fun a => q.1.shared.owners.lookup (origin a.allocation.base) == a.epoch)
def edgeOK (q : Point) (next : Point → Bool) : Stop ⊕ Move machine → Bool
  | .inl (.failed _) => false
  | .inl _ => true
  | .inr e => ticket q e && e.access.all (Rights.check .statement {} q.1) && next e.after

def scan (heads : Point → Bool) : Nat → Point → Bool
  | 0 => heads
  | n+1 => fun q =>
    let arm := fun i => edgeOK q (scan heads n) (Path.action (m := machine) q i)
    arm 0 && (!fork q.2 || arm 1)

variable {heads : Point → Bool} {n : Nat} {q : Point}

theorem checked {op next} {P : Point → Prop}
    (ok : edgeOK q next op) (more : ∀ t, next t → P t) :
    Cut.link (m := machine) q P op := by
  cases op with
  | inl stop => cases stop <;> first | trivial | contradiction
  | inr e =>
    obtain ⟨both,after⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨.simple .statement {} (Bool.and_eq_true_iff.mp both).2,more _ after⟩

theorem summary (ok : scan heads n q) :
    Cut.walk choices (fun t => heads t) n q := by
  induction n generalizing q with
  | zero => exact ok
  | succ n ih =>
    rw [scan] at ok
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    rw [Cut.walk]
    refine ⟨checked first (fun _ => ih),?_⟩
    intro forked
    have two : fork q.2 := forked
    simp only [two,Bool.not_true,Bool.false_or] at second
    exact checked second (fun _ => ih)

-- A delayed read of a name loads its value at execution. A distinct
-- alias still denotes the previously saved handle.
theorem now {s : Program.Store} {p v} (current : fetch s p = some v)
    (h : Heap) (sig : Order.Signal) (rest outer) (i n : Nat) (names : Safety.BindingEvent) :
    let atExit : Point := (h,show Program.State from
      ⟨.drain sig (.read p i n::rest) outer,s,names⟩)
    let after : Point := (h,show Program.State from ⟨.drain sig rest outer,s,[]⟩)
    ∀ pick, Path.action (m := machine) atExit pick =
      .inr ⟨some (source p),some (.read v.window i n),none,after⟩ := by
  dsimp only
  intro pick
  simp [Path.action,machine,instruction,Program.execute,Program.edge,Order.next,action,current,perform]

theorem late {s : Program.Store} {old fresh : Handle} {p} (was : fetch s p = some old)
    (h : Heap) (sig : Order.Signal) rest outer (i n : Nat) (names : Safety.BindingEvent) {fuel : Nat}
    (checked : scan heads (fuel+1) (h,show Program.State from
      ⟨.drain sig (.read p i n::rest) outer,put s p fresh,names⟩)) :
    fetch s p = some old ∧ Vetting.legal h (.read fresh.window i n) := by
  have nowFresh : fetch (put s p fresh) p = some fresh := by simp [fetch,put]
  rw [scan] at checked
  have one := (Bool.and_eq_true_iff.mp checked).1
  dsimp only at one
  rw [now nowFresh h sig rest outer i n names 0] at one
  exact ⟨was,Rights.permittedAt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).1).2⟩

end Practical.Memory.Fragment
