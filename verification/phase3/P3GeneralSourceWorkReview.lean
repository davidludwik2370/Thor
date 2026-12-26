import P3GeneralSourceWorkScope

/- Admission for an actual source submission. Evaluate at the caller's
   activation, then expose the converted value in the heap that resulted.
   Epochs and lexical routes travel with values, independently of their
   physical representation and before any permission is checked. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Effect Site Value)
open Sequence.Fold.Incoming Lifetime Resolved.Core
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Packed records expose every field by the ordinary typed layout.
-- For an integer slice connect its one backing to the *full* logical
-- window, since the encoded header alone cannot express ownership.
inductive Presented : Ground → Item → Value → List Backing → Prop where
  | slice {w v b} : Calls.encode (.view w) = some v →
      b.relative = [.backing] → b.path.allocation = w →
      Presented (.slice (.native "int")) (.data (.view w)) v [b]
  | packed {t v bs} : (match t with | .aggregate .. | .declared _ => True | _ => False) →
      Presented t (.data (.record v)) v bs

variable {c : Body.Context}

structure Admitted (l : Layout) (p : Functions.Program) (env : Lexical)
    (tree : Tree) (locals : Locals) (r : Request c) (h k : Heap) (serial last : Nat)
    (es : List Effect) (b : Batch) (v : Value) (x : Sequence.Fold.Incoming.Parts)
    (bs : List Backing) (how : Workers.Launch) (q out : Registry) : Prop where
  origin : request c env tree = some r
  ready : ∃ a vs actual, argumentGraph r = some a ∧
    Control.Runs a (arguments r locals) h serial es (.normal vs) k last ∧
    deliver r vs = some actual ∧ prepare r.op r.payload actual.value actual.bounds = some (.ok b) ∧
    Presented r.payload actual.value v bs
  access : openAt l p k r.payload v x bs b.mode how q out

variable {l p env tree locals} {r : Request c} {h k : Heap} {serial last : Nat}
    {es b v x bs how q out}

theorem available (ok : Admitted l p env tree locals r h k serial last es b v x bs how q out)
    {field} (member : field ∈ bs) :
    field.path.current k ∧ field.path.allocation.present k.shared ∧
    (b.mode ≠ .read → x.grants field.relative = none ∧ field.path.allocation.mutable) ∧
    (b.mode = .move → Vetting.legal k (.transfer field.path.allocation)) := by
  have a := (fieldAccess ok.access).2.1 field member
  refine ⟨a.1,a.2.1,fun m => a.2.2.1 ?_,fun m => a.2.2.2 (by rw [m]; rfl)⟩
  cases eq : b.mode <;> simp_all [permission]

theorem distinct (ok : Admitted l p env tree locals r h k serial last es b v x bs how q out)
    (writer : b.mode ≠ .read) :
    bs.Pairwise (fun i j => Production.origin i.path.allocation.base ≠
      Production.origin j.path.allocation.base) := by
  have neq : permission b.mode ≠ .share := by cases eq : b.mode <;> simp_all [permission]
  exact WorkerFields.distinct (fieldAccess ok.access) neq

theorem sameSchedule (ok : Admitted l p env tree locals r h k serial last es b v x bs how q out) :
    how ≠ .unavailable ∧
    Admitted l p env tree locals r h k serial last es b v x bs .remote q out ∧
    Admitted l p env tree locals r h k serial last es b v x bs .inlineHere q out := by
  obtain ⟨a,d,g,i,u,ok'⟩ := ok.access
  cases how with
  | unavailable => simp [unavailable] at ok'
  | remote => exact ⟨by decide,ok,⟨ok.origin,ok.ready,a,d,g,i,u,by rw [inlineSame]; exact ok'⟩⟩
  | inlineHere => exact ⟨by decide,⟨ok.origin,ok.ready,a,d,g,i,u,by rwa [inlineSame] at ok'⟩,ok⟩

-- The dynamic conflict check must return the very same registry when
-- the slice has a valid path and its current ticket is presented.
theorem agree {w : Window} {field : Backing} {s : Team}
    (ok : Admitted l p env tree locals r h k serial last es b v x [field] how s.loans out)
    (actual : field.path.allocation = w)
    (ticket : w.owner.isSome ↔ w.owns k.shared)
    (held : ∀ t, s.epochs.lookup (WorkerFields.number w.base) = some t → w.owner = some t) :
    reserve s b.mode (.data (.view w)) = some out := by
  classical
  have remote := (sameSchedule ok).2.1.access
  have path := available ok (field := field) List.mem_cons_self
  have eq : WorkerFields.path WorkerFields.numbered k field =
      ⟨WorkerFields.number w.base,true,w.owner.isSome⟩ := by
    have owner : decide (field.path.allocation.owns k.shared) = w.owner.isSome := by
      rw [actual]
      exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans ticket.symm)
    unfold WorkerFields.path
    rw [decide_eq_true (And.intro path.1 path.2.1),owner]
    simp [WorkerFields.root,WorkerFields.numbered,actual]
  obtain ⟨_,_,range,_,_,confirm⟩ := remote
  simp only [List.map_cons,List.map_nil,eq] at confirm
  have good : (match b.mode with
    | .part _ => w.owner.isSome && w.base.offset == 0
    | _ => true) = true := by
    cases e : b.mode <;> try rfl
    rw [e] at range
    obtain ⟨u,same,_,owns⟩ := range
    cases same
    rw [actual] at owns
    simp [ticket.mpr owns,owns.1]
  cases found : s.epochs.lookup (WorkerFields.number w.base) with
  | some t =>
    have seen : (w.owner == some t) = true := by simp [held t found]
    cases e : b.mode <;> rw [e] at good confirm <;>
      simp only [reserve,Slot.window,Bind.bind,Option.bind,found,seen,good,guard,ite_true,
        pure,confirm]
  | none =>
    cases e : b.mode <;> rw [e] at good confirm <;>
      simp only [reserve,Slot.window,Bind.bind,Option.bind,found,good,guard,ite_true,
        pure,confirm]

end Production.Standard.General.Source.Raw.Work
