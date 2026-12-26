import OwnVerdict
import OwnWitness

namespace Practical.Own.Examples
open PartC Production Production.Standard.General.Lifetime Production.Standard.General.Agreement.Cases
open Source Witness
set_option autoImplicit false
set_option maxRecDepth 4096

def site (i : Nat) : Site := ("branch.thor",i,i+1)
def releasedHeap := retire pair.2 pair.1.base
def half : AccessPath :=
  ⟨x.localSlot,[],⟨{pair.1.base with offset := 2},4,false,none⟩,x.epoch,[x.localSlot]⟩
def arg : AccessPath :=
  ⟨x.localSlot,[],⟨{pair.1.base with offset := 3},2,false,none⟩,x.epoch,[x.localSlot,x.localSlot]⟩

theorem passed : Forward x arg :=
  .next (b := half) (.first (s := x.localSlot) (route := []) (lo := 2) (n := 4)
    (wr := false) rfl) (s := x.localSlot) (route := []) (lo := 1) (n := 2) (wr := false) rfl

theorem fresh : Fresh pair.2 :=
  (claimFresh (Production.Authority.ready Standard.Literal.initial []) 7 5 (Pilot.encode 4)).1

theorem link : Binding pair.2 (arm 0 0) 0 x :=
  ⟨rfl,fun _ => rfl,fun _ => ⟨Pilot.encode 4,rfl,Nat.le_refl 8⟩⟩

theorem geometry : Layout pair.2 (arm 0 0) x := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => ⟨5,rfl,rfl⟩,?_,?_⟩
  · intro _ v e
    change some (Pilot.encode 4) = some v at e
    cases e; rfl
  · exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩

theorem exactA : Covers keepA (arm 0 0) := by
  apply exact_path
  intro o e
  change some 0 = some o at e
  cases e; decide

theorem releaseOk : Checked pair.2 (.release pair.1) :=
  .finish (slots := .one keepA) link geometry exactA (by change keepA.whole 0 = true; decide)
    (Or.inl rfl)

theorem permission : Authorizes (.one leftRight) (arm 0 0) 0 :=
  ⟨widen_covers (b := keepB) all (.inl exactA),permissions.1⟩

theorem stale_distinct :
    arg.read pair.2 0 2 ∧ ¬arg.release pair.2 ∧
    ¬arg.read later 0 2 ∧ Vetting.legal later (.read arg.allocation 0 2) ∧
    ¬Vetting.legal releasedHeap (.read arg.allocation 0 2) ∧
    ¬Vetting.legal (replaceBlock pair.2 pair.1.base 7 6 (Pilot.encode 4)).2
      (.read arg.allocation 0 2) := by
  obtain ⟨ok,deny,_⟩ := callback_read (i := 0) (n := 2) link permission passed (by decide)
  have ready : Production.Authority.CanEnd pair.2 pair.1 := checked_legal releaseOk
  exact ⟨ok,deny,old_ticket passed (r := pair.1.base) (ticket := 5) rfl rfl _ _ _,ok.2,
    revoked_read passed fresh (.release ready) _ _,
    revoked_read passed fresh (.relocate ready 7 6 (Pilot.encode 4)) _ _⟩

-- A live callback can run arbitrarily often. Only the second graph also
-- permits an attempt after cleanup. The failing node is distinct from the
-- cleanup node, and a report has to end at the attempted read.
inductive Edge (bad : Bool) : Bool → Option Site → Option Vetting.Access → Bool → Prop
  | call : Edge bad false (some (site 10)) (some (.read arg.allocation 0 2)) false
  | drop : Edge bad false (some (site 20)) (some (.release pair.1)) true
  | late : bad = true → Edge bad true (some (site 30)) (some (.read arg.allocation 0 2)) true

def graph (bad : Bool) : Vetting.Source :=
  ⟨Bool,fun expired => expired = false,fun expired => if expired then releasedHeap else pair.2,Edge bad⟩

def report (v : Native.Verdict) (trace : List Site) : Native.Report :=
  ⟨v,trace,0,0,0,0,[],⟨1,true,[],true,[],[]⟩⟩

theorem safe : Vetting.Sound (graph false) (report .safe []) 0 := by
  apply safe_report (inv := fun _ => True) rfl rfl rfl ⟨false,rfl⟩ (fun _ _ => trivial)
  intro q _ loc op q' step
  refine ⟨?_,trivial⟩
  change Edge false q loc op q' at step
  cases step with
  | call =>
    intro a eq; cases eq
    exact Checked.callback link permission passed (by decide)
  | drop => intro a eq; cases eq; exact releaseOk
  | late h => contradiction

theorem failure : Vetting.Sound (graph true) (report .unsafeCode [site 20, site 30]) 3 := by
  have shown : Vetting.Shown (graph true) true ([] ++ [site 20]) :=
    .showSite (s := graph true) (q := false) (op := some (.release pair.1)) (.start (s := graph true) (q := false) rfl) (Edge.drop (bad := true))
      (by intro a eq; cases eq; exact checked_legal releaseOk)
  exact failed_report (i := 0) (n := 2) (q' := true) (site := site 30) rfl rfl shown
    passed fresh (.release (checked_legal releaseOk)) (Edge.late (bad := true) rfl)

theorem no_fake :
    ¬Vetting.Sound (graph true) (report .unsafeCode []) 3 ∧
    ¬Vetting.Sound (graph true) (report .unsafeCode [site 20]) 3 ∧
    ¬Vetting.Sound (graph true) (report .safe []) 0 ∧
    ¬Vetting.Sound (graph false) (report .unsafeCode [site 30]) 3 := by
  refine ⟨fun h => Vetting.noEmpty (s := graph true) h.2,?_,
    fun h => Vetting.incompatible h.2.2.2 failure.2,fun h => Vetting.incompatible safe.2.2.2 h.2⟩
  intro h
  obtain ⟨q,history,loc,op,r,prior,_,step,_,bad,eq,_⟩ := h.2
  change [] ++ [site 20] = prior ++ [loc] at eq
  have atDrop : site 20 = loc := (List.append_singleton_inj.mp eq).2
  change Edge true q (some loc) (some op) r at step
  cases step with
  | call => exact absurd atDrop (by decide)
  | drop => exact bad (checked_legal releaseOk)
  | late _ => exact absurd atDrop (by decide)

-- A read of the right generation can still be outside its view. A
-- registered loan can forbid cleanup of a live whole owner.
def pinned : Heap :=
  { pair.2 with shared := { pair.2.shared with pins := [(pair.1.base,1)] } }

theorem physical_controls :
    arg.read pair.2 0 2 ∧ ¬arg.read pair.2 1 2 ∧
    x.allocation.owns pinned.shared ∧ ¬x.release pinned ∧
    ¬Vetting.Sound (graph false) {report .safe [] with gaps := 1} 0 ∧
    ¬Vetting.Sound (graph true) (report .unsafeCode [site 20, site 30]) 0 := by
  refine ⟨stale_distinct.1,?_,(show Production.Authority.CanEnd pair.2 pair.1 from
    checked_legal releaseOk).1,?_,fun h => absurd h.2.2.1 (by decide),fun h => absurd h.1 (by decide)⟩
  · rintro ⟨_,⟨v,j⟩,read⟩
    exact absurd (readFits read).1 (by decide)
  · exact fun h => h.2.2.2 _ List.mem_cons_self ⟨rfl,rfl⟩

end Practical.Own.Examples
