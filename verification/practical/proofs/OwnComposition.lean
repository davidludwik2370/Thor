import OwnCustody

namespace Practical.Own.Composition
open Production Production.Standard.General.Lifetime Source
set_option autoImplicit false

-- Keys for continue/break are normalized only at their own loop. The
-- structural characterization is independent of the scan implementation.
theorem route_iff {t : Nat} {e : Exit Facts} :
    (more t e.control ↔ e.control = .next ∨ e.control = .continueAt t) ∧
    ((outward t e).control = .next ↔
      e.control = .next ∨ e.control = .breakAt t ∨ e.control = .continueAt t) ∧
    ((outward t e).control ≠ .next → outward t e = e) := by
  simp only [outward,more,Bool.or_eq_true,beq_iff_eq]
  split <;> simp_all <;> grind

abbrev RawBody (α : Type) := Nat → α → List (Raw α)
def finish {α : Type} (run : Nat → α → α) (body : RawBody α) : Body α :=
  fun i s => (body i s).map (unwind run)

def Local (concrete : RawBody Path) (abstracted : RawBody Facts) :=
  ∀ i x y, Tracks x y → ∀ e ∈ concrete i x, ∃ f ∈ abstracted i y,
    Aligned Tracks e.exit f.exit ∧ e.localStack = f.localStack

-- Full chain for the projection: one local body step before cleanup is the
-- only simulation premise. Resolve each deferred target to its generation
-- before supplying the list. No client may hide an unchecked continuing arm.
theorem callback_after_loop {body summary target n i x visited result y issue split h o a b start bytes}
    (one : Local body summary)
    (walk : Walk target (finish Path.kill body) n i x visited result)
    (initial : Tracks x y)
    (bind : Binding h result.state o a) (pass : Forward a b)
    (fits : start + bytes ≤ b.allocation.size)
    (plan : Plan Facts)
    (actual : plan = scan target (finish Facts.kill summary) (widen issue) n i y)
    (all : (collect issue split plan.exits result.key).all (fun f => f.permits o)) :
    (∀ j z, (j,z) ∈ visited → ∃ f, (j,f) ∈ plan.heads ∧ Tracks z f) ∧
    Checked h (.read b.allocation start bytes) ∧ b.read h start bytes ∧ ¬b.release h := by
  subst plan
  have step := unwind_simulates cleanup_step body summary one
  have keep : ∀ p a b, Tracks p a ∨ Tracks p b → Tracks p (widen issue a b) :=
    fun _ a b h => ⟨widen_covers issue (h.imp And.left And.left),ordered_widen a b issue⟩
  obtain ⟨heads,f,mem,ok⟩ := scan_all step keep walk initial
  have key : result.key = f.key := by simp [Exit.key,ok.ctrl,ok.site,ok.pending]
  rw [key] at all
  have auth : Authorizes _ result.state o := ⟨all_paths mem ok.related.1 issue split,all⟩
  have checked := callback_read bind auth pass fits
  exact ⟨heads,.callback bind auth pass fits,checked.1,checked.2.1⟩

-- Concrete non-vacuity witness. The two paths choose distinct whole owners,
-- release the opposite row on continue, and meet again at the next head.
open Witness Examples Production.Standard.General.Agreement.Cases

def choose (v : Path) (o : Nat) : Path := {v with chosen := some o}
def reset (f : Facts) (o : Nat) : Facts :=
  {f with refs := (fun k => k == o), conditional := fun _ => false, ticket := fun _ => none}

def branches {α : Type} (select : α → Nat → α) : RawBody α :=
  fun i s => if i == 0 then
      [⟨⟨.continueAt 4,10,[],select s 0⟩,[1]⟩,⟨⟨.next,11,[],select s 1⟩,[0]⟩]
    else [⟨⟨.ret,12,[3],s⟩,[]⟩]

-- Only a present row can be selected. Restrict the concrete input edges,
-- without imposing that restriction on the abstract alternatives.
def run : RawBody Path := fun i s =>
  if i == 0 && (s.life 0 == .absent || s.life 1 == .absent) then []
  else branches choose i s

theorem reset_tracks {p f o} (s : Tracks p f) (present : p.life o ≠ .absent) :
    Tracks (choose p o) (reset f o) := by
  refine ⟨⟨s.1.life,?_,?_,s.1.view,?_,?_⟩,?_⟩
  · intro k h
    cases h
    simp [reset]
  · intro k h
    cases h
    exact present
  · intro k ref _ miss
    have eq : k = o := beq_iff_eq.mp ref
    exact False.elim (miss (by simp [choose,eq]))
  · simp [reset,Facts.stamped]
  · simp [InOrder,Bounded,reset]

theorem local_step : Local run (branches reset) := by
  intro i p f good e hit
  unfold run at hit
  split at hit
  · contradiction
  · rename_i active
    by_cases h : i = 0
    · subst i
      simp at active
      simp [branches] at hit
      rcases hit with rfl | rfl
      · exact ⟨⟨⟨.continueAt 4,10,[],reset f 0⟩,[1]⟩,List.mem_cons_self,
          ⟨rfl,rfl,rfl,reset_tracks good active.1⟩,rfl⟩
      · exact ⟨⟨⟨.next,11,[],reset f 1⟩,[0]⟩,List.mem_cons_of_mem _ List.mem_cons_self,
          ⟨rfl,rfl,rfl,reset_tracks good active.2⟩,rfl⟩
    · simp [branches,h] at hit
      subst e
      exact ⟨⟨⟨.ret,12,[3],f⟩,[]⟩,by simp [branches,h],⟨rfl,rfl,rfl,good⟩,rfl⟩

def seed : Path := ⟨fun o => if o < 2 then .live else .absent,none,false⟩
def endState := Path.kill 1 (choose seed 0)
def finalExit : Exit Path := ⟨.ret,12,[3],endState⟩
def resultPlan := scan 4 (finish Facts.kill (branches reset)) union 2 0 (snapshot seed)

theorem two_steps :
    Checked pair.2 (.read arg.allocation 0 2) ∧ arg.read pair.2 0 2 ∧ ¬arg.release pair.2 := by
  have init : Tracks seed (snapshot seed) :=
    ⟨exact_path (by simp [seed]),by simp [InOrder,Bounded,snapshot]⟩
  have ran : Walk 4 (finish Path.kill run) 2 0 seed [(0,seed),(1,endState)] finalExit :=
    .again (e := ⟨.continueAt 4,10,[],endState⟩) List.mem_cons_self rfl
      (.leave (e := finalExit) List.mem_cons_self rfl)
  have bound : Binding pair.2 endState 0 x :=
    ⟨rfl,fun _ => rfl,fun _ => link.extent rfl⟩
  have yes : (collect all (fun _ => apart) resultPlan.exits finalExit.key).all
      (fun f => f.permits 0) := by
    change leftRight.permits 0 = true
    decide
  exact (callback_after_loop local_step ran init bound passed (by decide)
    resultPlan rfl yes).2

-- Removing a stored row and releasing it are different events. Correlate
-- the actual escaped allocation, the callback view, and the report site.
open Production.Standard.General.Spec.Custody

theorem displaced_callback {before after i count inserted heap escape} {a b : AccessPath}
    (edit : replacement before after i count inserted heap [] [] escape)
    (saved : a.allocation ∈ (before.items.drop i).take count)
    (pass : Forward a b) :
    (∃ w ∈ escape, w.base = Production.origin a.allocation.base ∧
      w.owns heap.shared) ∧
    ¬Vetting.legal heap (.transfer b.allocation) := by
  have owed := Custody.removed edit saved
  exact ⟨Custody.outstanding.mp owed,(forwarding pass heap).2.2.2.2.1⟩

theorem alias_failure {s : Vetting.Source} {r : Native.Report} {q q' trace site}
    {before after i count inserted heap escape} {a b : AccessPath} {offset width}
    (edit : replacement before after i count inserted heap [] [] escape)
    (saved : a.allocation ∈ (before.items.drop i).take count)
    (pass : Forward a b) (fresh : Fresh heap)
    (done : Production.Authority.End heap a.allocation (s.heap q))
    (shown : Vetting.Shown s q trace)
    (step : s.step q (some site) (some (.read b.allocation offset width)) q')
    (verdict : r.verdict = .unsafeCode) (location : r.trace = trace ++ [site]) :
    (∃ w ∈ escape, w.base = Production.origin a.allocation.base ∧ w.owns heap.shared) ∧
    Vetting.Sound s r 3 :=
  ⟨(displaced_callback edit saved pass).1,failed_report verdict location shown pass fresh done step⟩

theorem no_blind_approval (h) :
    ¬Checked h .unsupported ∧ ¬Checked h (.indirect none) := by
  constructor <;> intro ok <;> cases ok <;> rename_i impossible <;>
    rcases impossible with h | h | h <;> contradiction

open Custody

def old := stamp block.2 x.localSlot [] block.1
def oldView : AccessPath :=
  ⟨x.localSlot,[],⟨{block.1.base with offset := 2},4,false,none⟩,old.epoch,[x.localSlot]⟩

inductive AfterEdit : Bool → Option PartC.Site → Option Vetting.Access → Bool → Prop
  | close : AfterEdit false (some (site 72)) (some (.release block.1)) true
  | call : AfterEdit true (some (site 80)) (some (.read oldView.allocation 0 4)) true

def observed : Vetting.Source :=
  ⟨Bool,fun after => after = false,fun after =>
      if after then retire block.2 block.1.base else block.2,AfterEdit⟩

theorem observed_failure :
    Vetting.Sound observed (report .unsafeCode [site 72,site 80]) 3 := by
  have sent : Forward old oldView :=
    .first (s := x.localSlot) (route := []) (lo := 2) (n := 4) (wr := false) rfl
  have ready : Production.Authority.CanEnd block.2 block.1 :=
    ⟨⟨rfl,rfl,⟨8,rfl,rfl⟩,Pilot.encode 3,rfl,rfl⟩,
      fun _ h => False.elim (List.not_mem_nil h),fun _ h => False.elim (List.not_mem_nil h)⟩
  have shown : Vetting.Shown observed true ([] ++ [site 72]) :=
    .showSite (s := observed) (q := false) (op := some (.release block.1))
      (.start (s := observed) (q := false) rfl) AfterEdit.close (by intro op eq; cases eq; exact ready)
  have validHeap : Fresh block.2 := (claimFresh fresh 9 8 (Pilot.encode 3)).1
  exact (alias_failure (s := observed) (r := report .unsafeCode [site 72,site 80])
    (q := true) (q' := true) (site := site 80) (offset := 0) (width := 4) displaced_case.1
    (by simp [Custody.rows,old,stamp]) sent validHeap (.release ready) shown AfterEdit.call rfl rfl).2

end Practical.Own.Composition
