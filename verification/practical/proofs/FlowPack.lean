import FlowStack
import P3GeneralSpecProgram

namespace Practical.Exits
open PartC Production Production.Standard.General Production.Standard.General.Control
open Production.Standard.General.Spec Production.Standard.General.Spec.Calculus
set_option autoImplicit false

variable {m : Machine} {header : Linking.Head Ground} {env : Env} {p : Control.Project Value}

-- Slots are read individually after the last user cleanup. The location
-- of a named result is fixed by the declaration, never by its spelling.
inductive ReadPack (p : Control.Project Value) (m : Machine) (header : Linking.Head Ground)
    (env : Env) : List (Result Ground) → List Value → Heap → Nat →
      List Effect → List Value → Heap → Nat → Prop where
  | empty (h n) : ReadPack p m header env [] [] h n [] [] h n
  | saved {slot : Result Ground} {slots v vs h n es xs t l}
      (unnamed : slot.binder = none) (rest : ReadPack p m header env slots vs h n es xs t l) :
      ReadPack p m header env (slot::slots) (v::vs) h n es (v::xs) t l
  | named {slot : Result Ground} {slots v vs h n es x a k j fs xs t l}
      (atCell : address header env slot = some a)
      (read : Runs p (m.actions.read slot.type a) h n es (.normal [x]) k j)
      (rest : ReadPack p m header env slots vs k j fs xs t l) :
      ReadPack p m header env (slot::slots) (v::vs) h n (es ++ fs) (x::xs) t l

theorem components {slots vs h n es xs t l}
    (reads : ReadPack p m header env slots vs h n es xs t l) :
    vs.length = slots.length ∧
    Arguments p ((slots.zip vs).map (resultCell m header env)) h n es
      (xs.map fun x => [x]) t l := by
  induction reads with
  | empty => exact ⟨rfl,.empty _ _⟩
  | @saved slot slots v vs h n es xs t l unnamed rest ih =>
    refine ⟨by simp [ih.1],?_⟩
    simp only [List.zip_cons_cons, List.map_cons, resultCell, unnamed, Option.isNone_none, ↓reduceIte]
    exact .next (finish (.normal [v]) h n) ih.2
  | @named slot slots v vs h n es x a k j fs xs t l atCell read rest ih =>
    have present : slot.binder.isNone = false := by
      cases hb : slot.binder <;> simp_all [address]
    refine ⟨by simp [ih.1],?_⟩
    simp only [List.zip_cons_cons, List.map_cons]
    apply Arguments.next _ ih.2
    simpa [resultCell, present, atCell] using read

theorem packed {vs h n es xs t l}
    (reads : ReadPack p m header env header.outputs vs h n es xs t l) :
    Runs p (returnPack m header env vs) h n es (.normal xs) t l := by
  obtain ⟨size,args⟩ := components reads
  have singles : ∀ ys : List Value, (ys.map (fun x => [x])).flatten = ys := by
    intro ys
    induction ys <;> simp_all
  simpa [returnPack,size,singles] using args.done

theorem snapshot {a i body es pos vs h n ds trace t l close ignored u j}
    (ops : EntryOps) (scratch : Value)
    (work : Runs p body a i es (.ret pos vs) h n)
    (done : Drain p (.ret pos vs) ds.reverse h n trace t l)
    (closed : Runs p (ops.close scratch) t l close (.normal ignored) u j) :
    Runs p (closeSnapshot ops scratch (install ds body)) a i
      ((es ++ trace.flatMap Prod.snd) ++ close) (.ret pos vs) u j :=
  unwind (reverse_once work done).2 closed

theorem publish {ops : EntryOps} {a i body es pos vs h n ds trace t l reads actual k j
    write answer mid b close ignored u q scratch}
    (work : Runs p body a i es (.ret pos vs) h n)
    (done : Drain p (.ret pos vs) ds.reverse h n trace t l)
    (slots : ReadPack p m header env header.outputs vs t l reads actual k j)
    (transfer : Runs p (ops.publish header.signature.results scratch actual)
      k j write (.normal answer) mid b)
    (closed : Runs p (ops.close scratch) mid b close (.normal ignored) u q)
    (faithful : publication p ops header) :
    Runs p (promoted m ops header env scratch (install ds body)) a i
      ((es ++ trace.flatMap Prod.snd) ++ (reads ++ (write ++ close))) (.ret pos answer) u q ∧
    actual.map (fun v => (v.ty,v.bits)) = answer.map (fun v => (v.ty,v.bits)) ∧
    (∀ path ref, Safety.At k actual path ref → ∃ fresh, Safety.At u answer path fresh ∧
      ∃ x y, k.shared.objects.lookup (Production.origin ref) = some x ∧
        u.shared.objects.lookup (Production.origin fresh) = some y ∧ x.ty = y.ty ∧ x.bits = y.bits) := by
  obtain ⟨owners,ok,inventory⟩ := faithful _ _ _ _ _ _ _ _ _ _ _ _ transfer closed
  refine ⟨?_,Safety.equalBits ok,?_⟩
  · unfold promoted
    apply Control.handle (reverse_once work done).2
    apply Control.bind (packed slots)
    apply Control.bind transfer
    have tail : Runs p (sequence (ops.close scratch) (.finish (.ret pos answer)))
        mid b (close ++ []) (.ret pos answer) u q :=
      Control.bind closed (finish _ _ _)
    rwa [List.append_nil] at tail
  · intro path ref mem
    obtain ⟨d,seen,rfl,atTarget⟩ := inventory.source path ref mem
    exact ⟨_,atTarget,Safety.nested ok seen⟩

-- A value-preservation proof alone cannot authorize delete. The existing
-- whole-owner discipline is an independent premise, also for nested rows.
theorem survives {entry last caller vs answer owners owed path ref}
    (inventory : Safety.Inventory last vs ⟨caller,owners,answer⟩)
    (ownership : Pure.Valid entry last caller owed owners)
    (atResult : Safety.At last vs path ref) :
    ∃ d ∈ owners, d.original.base = ref ∧ d.original.owns last.shared ∧
      d.published.owns caller.shared ∧ Safety.At caller answer path d.published.base := by
  obtain ⟨d,mem,eq,seen⟩ := inventory.source _ _ atResult
  exact ⟨d,mem,eq,(ownership.inside d mem).2,(ownership.outside d mem).2,seen⟩

end Practical.Exits
