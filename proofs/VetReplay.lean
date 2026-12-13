/-
A single resolved program feeds two independent checkers. The offline
certificate admits only this closed syntax, never arbitrary Code values,
compiler-supplied predicates, or unchecked procedure summaries.
-/
import VetProcedure
import VetVerdict

namespace VetReplay

inductive Program where
  | done
  | act (a : VetSource.Action)
  | indexed (slot : Nat)
  | seq (left right : Program)
  | fork (left right : Program)
  | scope (slot : Nat) (body : Program)
  | unwind (slot : Nat) (body : Program)
  | loop (body : Program)
  | leave
  | result (slot : Nat)
  | call (dst arg : Nat) (body : Program)
  | callView (dst arg : Nat) (body : Program)
  | callOwner (dst arg : Nat) (body : Program)

def bounds : Program → VetSource.Code
  | .done => VetSource.done
  | .act a => VetSource.act a
  | .indexed x => VetSource.indexed x
  | .seq a b => VetSource.seq (bounds a) (bounds b)
  | .fork a b => VetSource.fork (bounds a) (bounds b)
  | .scope x a => VetSource.scope x (bounds a)
  | .unwind x a => VetSource.unwind x (bounds a)
  | .loop a => VetSource.loop (bounds a)
  | .leave => VetSource.leave
  | .result x => VetSource.result x
  | .call d x a | .callView d x a | .callOwner d x a => VetSource.call d x (bounds a)

def ownership : Program → VetFlow.Code
  | .done => VetFlow.done
  | .act a => VetFlow.act a
  | .indexed x => VetFlow.indexed x
  | .seq a b => VetFlow.seq (ownership a) (ownership b)
  | .fork a b => VetFlow.fork (ownership a) (ownership b)
  | .scope x a => VetFlow.scope x (ownership a)
  | .unwind x a => VetFlow.unwind x (ownership a)
  | .loop a => VetFlow.loop (ownership a)
  | .leave => VetFlow.leave
  | .result x => VetFlow.result x
  | .call d x a => VetFlow.call none d x (ownership a)
  | .callView d x a => VetFlow.call (some false) d x (ownership a)
  | .callOwner d x a => VetFlow.call (some true) d x (ownership a)

def checks (p : Program) : Bool :=
  VetSource.clean (bounds p) && VetFlow.accepts (ownership p)

-- A project decision alone cannot substitute for either proof.
def accept (p : Program) (startup witness complete alternate : Bool) : Bool :=
  match VetVerdict.decideProject startup witness complete alternate with
  | .proved => checks p
  | _ => false

structure Guarantee (p : Program) : Prop where
  extents : (bounds p).Pre {} (fun t _ => VetSource.NoLeak t)
  noFault : ¬ (ownership p).run {} none
  normal : ∀ t e, (ownership p).run {} (some (t,e)) →
    (e = .fall ∨ e = .ret none) ∧ ∀ i, t.alive i = false
  nonempty : ∃ t e, (ownership p).run {} (some (t,e))

theorem verified (p : Program) {startup witness complete alternate : Bool}
    (ok : accept p startup witness complete alternate) :
    startup ∧ witness = false ∧ (complete ∨ alternate) ∧ Guarantee p := by
  have facts : startup ∧ witness = false ∧ (complete ∨ alternate) ∧ checks p := by
    cases startup <;> cases witness <;> cases complete <;> cases alternate <;>
      simp_all [accept,VetVerdict.decideProject]
  obtain ⟨a,b,c,h⟩ := facts
  obtain ⟨extent,flow⟩ := Bool.and_eq_true_iff.mp h
  have noFault := VetFlow.no_fault _ flow
  refine ⟨a,b,c,VetSource.clean_of_check _ extent,noFault,fun _ _ =>
    VetFlow.clean_exit _ flow,?_⟩
  obtain ⟨r,run⟩ := (ownership p).total {}
  match r with
  | none => exact False.elim (noFault run)
  | some (t,e) => exact ⟨t,e,run⟩

end VetReplay
