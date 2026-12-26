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
  | transfer (dst arg : Nat)
  | call (dst arg : Nat) (body : Program)
  | callView (dst arg : Nat) (body : Program)
  | callOwner (dst arg : Nat) (body : Program)
  | cloneView (dst arg : Nat)

-- Derive a clone's allocation size from the actual argument in the
-- caller state. A subview may be smaller than its backing owner.
def copyBody (n : Nat) : Program :=
  .seq (.indexed 0) (.seq (.act (.make 1 n)) (.result 1))

def sizedCopy (dst arg : Nat) (s : VetSource.State) :=
  let len := ((s.get arg).map VetAccess.View.len).getD 0
  VetSource.call dst arg (VetSource.seq (VetSource.indexed 0)
    (VetSource.seq (VetSource.act (.make 1 len)) (VetSource.result 1)))

def cloneBounds (dst arg : Nat) : VetSource.Code where
  test s := (sizedCopy dst arg s).test s
  Pre s := (sizedCopy dst arg s).Pre s
  sound s := (sizedCopy dst arg s).sound s

def bounds : Program → VetSource.Code
  | .done => VetSource.done
  | .cloneView d x => cloneBounds d x
  | .act a => VetSource.act a
  | .indexed x => VetSource.indexed x
  | .seq a b => VetSource.seq (bounds a) (bounds b)
  | .fork a b => VetSource.fork (bounds a) (bounds b)
  | .scope x a => VetSource.scope x (bounds a)
  | .unwind x a => VetSource.unwind x (bounds a)
  | .loop a => VetSource.loop (bounds a)
  | .leave => VetSource.leave
  | .result x => VetSource.result x
  | .transfer d x => VetSource.act (.copy d x)
  | .call d x a | .callView d x a | .callOwner d x a => VetSource.call d x (bounds a)

def ownership : Program → VetFlow.Code
  | .done => VetFlow.done
  -- The ownership projection counts one new generation. The bounds
  -- projection separately requires its exact, nonzero length.
  | .cloneView d x => VetFlow.call (some true) d x (VetFlow.seq (VetFlow.indexed 0)
      (VetFlow.seq (VetFlow.act (.make 1 1)) (VetFlow.result 1)))
  | .act a => VetFlow.act a
  | .indexed x => VetFlow.indexed x
  | .seq a b => VetFlow.seq (ownership a) (ownership b)
  | .fork a b => VetFlow.fork (ownership a) (ownership b)
  | .scope x a => VetFlow.scope x (ownership a)
  | .unwind x a => VetFlow.unwind x (ownership a)
  | .loop a => VetFlow.loop (ownership a)
  | .leave => VetFlow.leave
  | .result x => VetFlow.result x
  | .transfer d x => VetFlow.handoff d x
  | .call d x a => VetFlow.call none d x (ownership a)
  | .callView d x a => VetFlow.call (some false) d x (ownership a)
  | .callOwner d x a => VetFlow.call (some true) d x (ownership a)

theorem actual_extent (dst arg : Nat) (s : VetSource.State) (v : VetAccess.View)
    (found : s.get arg = some v) :
    sizedCopy dst arg s = bounds (.callOwner dst arg (copyBody v.len)) := by
  simp [sizedCopy,found,copyBody,bounds]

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

-- Bounds and ownership are reusable for a specific resolved entry.
-- They make no assertion about the verdict for the surrounding project.
theorem checked (p : Program) (h : checks p) : Guarantee p := by
  obtain ⟨extent,flow⟩ := Bool.and_eq_true_iff.mp h
  have noFault := VetFlow.no_fault _ flow
  refine ⟨VetSource.clean_of_check _ extent,noFault,fun _ _ =>
    VetFlow.clean_exit _ flow,?_⟩
  obtain ⟨r,run⟩ := (ownership p).total {}
  match r with
  | none => exact False.elim (noFault run)
  | some (t,e) => exact ⟨t,e,run⟩

theorem verified (p : Program) {startup witness complete alternate : Bool}
    (ok : accept p startup witness complete alternate) :
    startup ∧ witness = false ∧ (complete ∨ alternate) ∧ Guarantee p := by
  have facts : startup ∧ witness = false ∧ (complete ∨ alternate) ∧ checks p := by
    cases startup <;> cases witness <;> cases complete <;> cases alternate <;>
      simp_all [accept,VetVerdict.decideProject]
  obtain ⟨a,b,c,h⟩ := facts
  exact ⟨a,b,c,checked p h⟩

end VetReplay
