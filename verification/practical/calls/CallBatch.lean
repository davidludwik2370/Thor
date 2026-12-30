import CallDispatch
import CleanupRows
import CleanupValues
import CleanupWitness

namespace Practical.Calls.Batch
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Practical.Cleanup History Safety Program Flow Publication
set_option autoImplicit false

-- Completed result slots are keyed by job, not by completion order.
-- Keep every backing of a result under that slot, including nested ones.
abbrev Slots := List (Nat × List Window)
def owned (xs : Slots) := xs.flatMap Prod.snd
def produced (c : Proposal) := (deliver c).owners.map Pure.Delivery.published
def valid (h : Heap) (xs : Slots) :=
  Fresh h ∧ (xs.map Prod.fst).Nodup ∧ (Rows.ids (owned xs)).Nodup ∧
    ∀ w ∈ owned xs, Authority.CanEnd h w

variable {h : Heap} {c : Proposal} {xs : Slots} {w : Window}

theorem below (fresh : Fresh h) (ok : Authority.CanEnd h w) :
    w.base.generation < h.next := by
  obtain ⟨v,atKey,_⟩ := ok.1.2.2.2
  obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp atKey
  exact fresh (w.base,v) (by rw [parts]; simp)

theorem keeps (frame : Functions.ReturnFrame h (deliver c))
    (fresh : Fresh h) (ok : Authority.CanEnd h w) : Authority.CanEnd c.caller w := by
  obtain ⟨obj,ticket⟩ := frame.old.2.2 w.base (below fresh ok)
  obtain ⟨⟨root,mutableView,⟨n,key,held⟩,⟨v,hit,len⟩⟩,loans⟩ := ok
  refine ⟨⟨root,mutableView,⟨n,key,ticket.trans held⟩,⟨v,obj.trans hit,len⟩⟩,?_⟩
  change freeOfLoans (deliver c).caller.shared w.base
  unfold freeOfLoans
  rw [frame.loans,frame.pins]
  exact loans

theorem append {last vs ds j} (before : valid h xs) (empty : j ∉ xs.map Prod.fst)
    (passed : Ready h last vs ds c) : valid c.caller ((j,produced c)::xs) := by
  obtain ⟨fresh,unique,distinct,held⟩ := before
  have new : (Rows.ids (produced c)).Nodup := by
    simpa [Rows.ids,produced,Function.comp_def] using passed.paid.separate
  have separate : ∀ a ∈ Rows.ids (produced c), ∀ b ∈ Rows.ids (owned xs), a ≠ b := by
    rintro r here _ there rfl
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp here
    obtain ⟨b,old,equal⟩ := List.mem_map.mp there
    obtain ⟨d,has,rfl⟩ := List.mem_map.mp mem
    have high := (passed.paid.outside d has).1
    have low := below fresh (held b old)
    exact Nat.not_le_of_lt low ((congrArg Ref.generation equal).symm ▸ high)
  refine ⟨passed.restored.fresh,List.nodup_cons.mpr ⟨empty,unique⟩,?_,?_⟩
  · change (Rows.ids (produced c ++ owned xs)).Nodup
    rw [Rows.ids,List.map_append]
    exact List.nodup_append.mpr ⟨new,distinct,separate⟩
  · intro a mem
    rcases List.mem_append.mp (show a ∈ produced c ++ owned xs from mem) with now|old
    · obtain ⟨d,first,rfl⟩ := List.mem_map.mp now
      obtain ⟨l,ls,rfl⟩ := List.mem_map.mp first
      exact passed.clear l ls
    · exact keeps passed.restored fresh (held a old)

-- Each actual invocation is checked at the heap left by its predecessor.
-- The continuation here collects the outputs instead of consuming them.
def approve (cat : Graph.Catalog Activation.Code) (u : Graph.Use) (arg : Activation.Input) :=
  Activation.usable cat arg u &&
  Targets.verify u.active u.guarded u.env u.expr fun k =>
    (Graph.find cat k).any fun row => Activation.accepts arg false row.code &&
      Dispatch.shape (Graph.head cat row) arg row.code

inductive Steps (cat : Graph.Catalog Activation.Code) (initial : Heap) :
    Heap → Slots → Prop where
  | start : Steps cat initial initial []
  | add {q xs j u k node args log last i vs c} : Steps cat initial q xs →
    j ∉ xs.map Prod.fst → approve cat u ⟨q,args⟩ → u.active →
    Targets.Eval u.env u.expr (some k) → Graph.find cat k = some node →
    Safety.Recorded labels (Activation.start ⟨q,args⟩ node.code) log last →
    perform machine last.1 (machine.next last.2 i) = .inl (.returned vs) →
    (Activation.review ⟨q,args⟩ node.code).output last vs = some c →
    Steps cat initial c.caller ((j,produced c)::xs)

theorem accumulated {cat initial} (fresh : Fresh initial) (ran : Steps cat initial h xs) :
    valid h xs := by
  induction ran with
  | start => exact ⟨fresh,by simp,by simp [Rows.ids,owned],by simp [owned]⟩
  | @add q xs j u k node args log last i vs c _ empty ok active actual hit trace done sent ih =>
    have all := (Bool.and_eq_true_iff.mp ok).2
    rw [active] at all
    have yes := Targets.invoke all actual
    rw [hit,Option.any] at yes
    have check := Activation.checked (Bool.and_eq_true_iff.mp yes).1
    obtain ⟨_,_,_,tail⟩ := Review.activation check trace
    obtain ⟨_,found,cert⟩ := Review.exit tail done
    cases found.symm.trans sent
    exact append ih empty (ready cert)

-- Includes refusal after any prefix and a shallow permutation of the
-- completed values. No user-supplied count of completed slots is trusted.
theorem drain (done : valid h xs) {ws} (order : ws.Perm (owned xs)) :
    (Rows.ids ws).Nodup ∧ ∀ a ∈ ws, (Rows.ids ws).count (origin a.base) = 1 ∧
      ¬live (Rows.close h ws).shared a.base := by
  apply Rows.once
  apply Rows.closeAll (fun a mem => done.2.2.2 a (order.mem_iff.mp mem))
  have unique := (order.map (fun (a : Window) => origin a.base)).nodup_iff.mpr done.2.2.1
  apply List.Pairwise.imp _ (List.pairwise_map.mp unique)
  intro a b different same
  apply different
  simp [origin,same.1,same.2]

-- One executable observation of a completed slot. The independent
-- dispatch traversal still covers every alternative, regardless of pick.
def collect (cat : Graph.Catalog Activation.Code) (u : Graph.Use) (args : List Handle)
    (j : Nat) (k : Callee) (pick : machine.Control → Nat) (s : Heap × Slots) :
    Option (Heap × Slots) := do
  guard (j ∉ s.2.map Prod.fst)
  let arg : Activation.Input := ⟨s.1,args⟩
  guard (approve cat u arg && u.active && !Targets.walk u.env u.expr (fun v => v != some k))
  let node ← Graph.find cat k
  let p := Activation.review arg node.code
  let r ← Witness.run p pick node.code.fuel (Activation.start arg node.code)
  let c ← p.output r.last r.vs
  return (c.caller,(j,produced c)::s.2)

theorem observed {cat u args j k pick initial out}
    (prior : Steps cat initial h xs)
    (found : collect cat u args j k pick (h,xs) = some out) :
    Steps cat initial out.1 out.2 := by
  simp only [collect,bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,empty,_,approved,node,got,r,hit,c,sent,rest⟩ := found
  cases rest
  obtain ⟨trace,done⟩ := Witness.observed hit
  have check : approve cat u ⟨h,args⟩ ∧ u.active ∧
      ¬Targets.walk u.env u.expr (fun v => v != some k) := by
    simpa [guard,and_assoc,← Bool.not_eq_true] using approved
  obtain ⟨yes,active,seen⟩ := check
  have actual : Targets.Eval u.env u.expr (some k) := by
    apply Classical.byContradiction
    intro absent
    have covered := (Bool.and_eq_true_iff.mp yes).2
    unfold Targets.verify at covered
    simp only [active,Bool.not_true,Bool.false_or] at covered
    apply seen
    apply Targets.sufficient (Targets.monotone covered (fun _ _ _ => rfl))
    intro v e
    exact bne_iff_ne.mpr (fun eq => absent (eq ▸ e))
  exact .add prior (by simpa [guard] using empty) yes active actual got trace done sent

end Practical.Calls.Batch
