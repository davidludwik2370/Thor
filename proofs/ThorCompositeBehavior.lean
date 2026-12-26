import ThorCompositeAssembly

/- The input domain is a resolved program. Validity is a source-side
   judgment on selected declarations, phase outcomes and the entry ABI.
   Neither an emitted program nor a successful comparison is a premise. -/
namespace ThorCompositeBehavior
open ThorCompositeAssembly (Config Source Object read emit accepts linked lower assembly buildTable stages)
open ThorCompositeSelection (Row Table permit receipt scan)
open ThorCompositeMachine (original machine engines allLevels nested)
open ThorInvokeHistory (History Stable Settles Completes Diverges)
open ThorInvokePlan (sig)
open ThorExpressions (Pack Sig Value)
open ThorCompositionPilot (World)
open ThorBoundary (Meaning)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {n : Nat}

abbrev Unit := ThorCompositeAssembly.Unit
abbrev Args := Pack × World
abbrev Observation := Table × History
abbrev Interface := ThorTyped.Site × ThorInvokePlan.Callee × ThorInvokePlan.Profile × Sig

def valid (c : Config) (s : Source n) : Prop :=
  ∃ rs vs, scan (ThorCompositeSelection.source c.engine.workspace.config) s.files = some rs ∧
    permit rs ∧ stages c rs = some vs ∧ accepts (n := n) ⟨receipt rs,buildTable rs vs,s.entry⟩

theorem read_iff (c) (s : Source n) : valid c s ↔ ∃ u, read c s = some u := by
  simp only [ThorCompositeAssembly.read,bind,Option.bind_eq_some_iff,guard,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨rs,vs,sel,ok,st,entry⟩
    exact ⟨_,rs,sel,(),by rw [ite_eq_left ok],vs,st,(),by rw [ite_eq_left entry],rfl⟩
  · rintro ⟨_,rs,sel,_,ok,vs,st,_,entry,_⟩
    exact ⟨rs,vs,sel,by split at ok <;> first | assumption | contradiction,
      st,by split at entry <;> first | assumption | contradiction⟩

def left (c : Config) (u : Unit n) (x : Args) :=
  original (engines c.engine n).read c.engine.math u.graph u.entry x.1 x.2

def right (c : Config) (o : Object n) (x : Args) :=
  machine (engines c.engine n).step c.engine.math o.code o.entry x.1 x.2

def thor (n : Nat) : Meaning (Source n) Config Args Interface Observation where
  valid := valid
  api _ s := (s.entry.site,s.entry.dest,s.entry.profile,sig s.entry)
  permits _ s x := x.1.map Value.ty = (sig s.entry).args
  observes c s x o := ∃ u, read c s = some u ∧ o = (u.table,left c u x)

def odin (n : Nat) : Meaning (Object n) Config Args Interface Observation where
  valid _ o := linked o
  api _ o := (o.entry.site,o.entry.dest,o.entry.profile,o.entry.signature)
  permits _ o x := x.1.map Value.ty = o.entry.signature.args
  observes c o x t := t = (o.table,right c o x)

theorem history (c) (u : Unit n) (x) :
    right c (lower c u) x = left c u x ∧ Stable (left c u x) :=
  nested (allLevels c.engine n) c.engine.math u.graph u.entry x.1 x.2

-- The result includes the unfinished world's state and event prefix at
-- each observation, as well as the eventual answer when one exists.
theorem behavior (c) (u : Unit n) (x) :
    let a := left c u x
    let b := right c (lower c u) x
    (∀ l n, b l n = a l n) ∧ Stable b ∧
    (∀ r, Completes b r ↔ Completes a r) ∧
    (Diverges b ↔ Diverges a) ∧ (Diverges b ↔ ¬∃ r, Completes a r) ∧
    (∀ r, Settles a r → ∃ d, ∀ i j, b (d+i) (d+j) = r) ∧
    (∀ r t, Settles a r → Settles b t → r = t) := by
  obtain ⟨eq,h⟩ := history c u x
  dsimp only
  rw [eq]
  exact ⟨fun _ _ => rfl,h,fun _ => Iff.rfl,Iff.rfl,ThorInvokeHistory.outcome h,
    fun _ => ThorInvokeHistory.diagonal h,fun _ _ => ThorInvokeHistory.unique h⟩

theorem correct (n) : ThorBoundary.Correct (thor n) (odin n) emit := by
  intro c s ok
  obtain ⟨u,found⟩ := (read_iff ..).mp ok
  have out : emit c s = some (lower c u) := by rw [assembly,found]; rfl
  obtain ⟨yes,rs,vs,_,_,_,eq⟩ := ThorCompositeAssembly.resolved out
  refine ⟨_,out,yes,?_,?_,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; exact fun _ h => h
  · exact fun _ _ => ⟨_,rfl⟩
  · intro x _ o seen
    change o = ((lower c u).table,right c (lower c u) x) at seen
    rw [(history c u x).1] at seen
    exact ⟨u,found,seen⟩

theorem rejection (c) (s : Source n) : emit c s = none ↔ ¬valid c s := by
  rw [assembly,read_iff]
  cases read c s <;> simp

-- All observations, even those outside the public call API. Preserve
-- the reviewed context of every original occurrence alongside its code.
theorem composition (c) (s : Source n) (h : valid c s) :
    ∃ u obj, read c s = some u ∧ emit c s = some obj ∧ obj = lower c u ∧
      ThorBoundary.Refines (thor n) (odin n) c s obj ∧
      (∀ x ∈ obj.table, ThorGrammarClosure.specified x.2.2.1 ∧
        x.2.2.2 = ThorGrammarClosure.plan x.2.2.1 ∧ x.2.2.2 ≠ [] ∧
        ∀ j ∈ x.2.2.2, j ∈ ThorGrammarTables.judgments ∧ j.2 ≠ []) ∧
      ∀ x, right c obj x = left c u x ∧ Stable (right c obj x) ∧
        (Diverges (right c obj x) ↔ ¬∃ r, Completes (left c u x) r) := by
  obtain ⟨obj,out,refines⟩ := correct n c s h
  obtain ⟨u,got,rfl⟩ := Option.map_eq_some_iff.mp ((assembly c s).symm.trans out)
  obtain ⟨_,rs,vs,_,ok,_,eq⟩ := ThorCompositeAssembly.resolved out
  refine ⟨_,_,got,out,rfl,refines,?_,fun x => ?_⟩
  · rw [eq]
    exact (ThorCompositeSelection.covered ok).2
  · have b := behavior c u x
    exact ⟨(history c u x).1,b.2.1,b.2.2.2.2.1⟩

-- Neither a cache transport nor old data in the reconstruction pool
-- can change the image or convert a failed composition into success.
theorem reuse (c : Config) (s : Source n) h pool :
    emit {c with history := h,pool := pool} s = emit c s := by
  rw [assembly,assembly]
  rfl

end ThorCompositeBehavior
