import ThorPermitFlow

/- Compose at a call boundary. Materialize only returned fresh roots.
   Require a virgin slot, even when an older allocation there is dead.
   A forwarded root gets the new generation installed by commit. -/
namespace ThorPermitSession
open ThorPermitFlow (Context Path Legal normal required)
open ThorPermitContract
open ThorRegions (Heap Ref Valid)
set_option maxHeartbeats 2200000

open ThorPermitFlow (virgin)

def publish (h : Heap) (z : Exit) : Heap := fun i =>
  match (required z).find? (fun r => r.slot == i) with
  | none => commit h z.args i
  | some r => ⟨r.epoch,r.kind,r.size,r.size,true,true⟩

structure Returns (c : Context) (p : Path) (z : Exit) : Prop where
  legal : Legal c p
  result : ∃ s, normal p = some (s,z)

theorem unused {c p z} (ok : Returns c p z) : ∀ v ∈ required z, virgin c.heap v := by
  obtain ⟨s,eq⟩ := ok.result
  obtain ⟨_,_,_,_,_,post⟩ := ok.legal
  obtain ⟨_,_,_,_,_,_,_,fresh⟩ := post s z eq
  exact fresh

theorem authorized {c p z} (ok : Returns c p z) :
    admit c.heap c.env c.contract (required z) z := by
  obtain ⟨s,eq⟩ := ok.result
  obtain ⟨_,_,_,_,_,post⟩ := ok.legal
  obtain ⟨_,_,_,_,_,auth,_⟩ := post s z eq
  exact auth

theorem frame {c p z} (ok : Returns c p z) {x} (mem : x ∈ z.args) :
    publish c.heap z x.ref.slot = ThorContracts.after c.heap x.ref.slot x.finish x.ref.slot := by
  have auth := authorized ok
  have diff := auth
  simp only [admit,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at diff
  have none : (required z).find? (fun r => r.slot == x.ref.slot) = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simpa using diff.2 v hv x mem
  simp [publish,none,simultaneous auth mem]

theorem live {c p z} (ok : Returns c p z) {x} (mem : x ∈ z.args) :
    Valid (publish c.heap z) x.ref ↔ x.finish = .retain := by
  have old := (erasedCall (authorized ok) mem).2.1
  simpa only [Valid,frame ok mem,simultaneous (authorized ok) mem] using old

theorem owner {c p z} (ok : Returns c p z) {v} (mem : v ∈ owned z.results) :
    Valid (publish c.heap z) v := by
  have auth := authorized ok
  have out := outputs auth
  rcases out.2.2.2.2 v mem with fresh | sent
  · have nd : ((required z).map Ref.slot).Nodup :=
      (List.filter_sublist.map Ref.slot).nodup out.1
    have base : v.base = 0 := by
      have h := unused ok _ fresh
      simp [virgin] at h
      exact h.1.2
    unfold Valid publish
    cases find : (required z).find? (fun r => r.slot == v.slot) with
    | none => have := List.find?_eq_none.mp find v fresh; simp at this
    | some y =>
      have eq : y.slot = v.slot := by simpa using List.find?_some find
      have same := unique nd (List.mem_of_find?_eq_some find) fresh eq
      simp [same,base]
  · obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp sent.1
    split at eq <;> try contradiction
    have slot : v.slot = x.ref.slot := by rw [← Option.some.inj eq]; rfl
    have prev := sent.2
    simp only [Valid,slot,simultaneous auth hx] at prev
    simpa only [Valid,slot,frame ok hx] using prev

theorem view {c p z} (ok : Returns c p z) {y} (mem : y ∈ z.results)
    {ids} (borrow : y.kind = .view ids) : Valid (publish c.heap z) y.ref := by
  obtain ⟨_,x,hx,_,retain,part⟩ := views (authorized ok) mem borrow
  exact ThorContracts.returned_view ((live ok hx).mpr retain) part

theorem invalidated {c p z} (ok : Returns c p z) {x} (mem : x ∈ z.args)
    (passed : x.finish ≠ .retain) {alias : Ref} (was : Valid c.heap alias)
    (same : alias.slot = x.ref.slot) : ¬ Valid (publish c.heap z) alias := by
  intro alive
  have next := alive.2.1
  rw [same,frame ok mem] at next
  have old := was.2.1
  rw [same] at old
  cases e : x.finish <;> simp [e,ThorContracts.after,ThorRegions.retire,
    ThorRegions.replace,old] at next passed

theorem writeBack {c p z} (ok : Returns c p z) {x} (mem : x ∈ z.args)
    {d} (sent : x.finish = .store d) :
    d ∈ c.env.empty ∧ Valid (publish c.heap z) (moved x.ref) := by
  have auth := authorized ok
  refine ⟨(outputs auth).2.2.1 _ (List.mem_filterMap.mpr ⟨x,mem,by simp [sent]⟩),?_⟩
  have before := (erasedCall auth mem).2.2 (Or.inr ⟨d,sent⟩)
  simpa only [Valid,moved,frame ok mem,simultaneous auth mem] using before

-- Keep disposal authority separate from every copyable slice header.
-- Flatten the caller's live owned fields (including destination rows).
-- On return, stored rows and owned outputs enter this inventory once.
def kept (vs : List Ref) (z : Exit) := vs.filter fun v =>
  !z.args.any (fun x => x.ref.slot == v.slot && decide (x.finish ≠ .retain))

def stored (z : Exit) := z.args.filterMap fun x => match x.finish with
  | .store _ => some (moved x.ref)
  | _ => none

def resume (vs : List Ref) (z : Exit) :=
  kept vs z ++ stored z ++ owned z.results

def Inventory (h : Heap) (vs : List Ref) :=
  (vs.map Ref.slot).Nodup ∧ ∀ v ∈ vs, Valid h v

def caller (vs : List Ref) (z : Exit) :=
  z.args.all (fun x => !x.owner || decide (x.ref ∈ vs)) &&
    decide ((resume vs z).map Ref.slot).Nodup

theorem retained {c p z} (ok : Returns c p z) {vs v}
    (inv : Inventory c.heap vs) (stay : v ∈ kept vs z) :
    Valid (publish c.heap z) v := by
  obtain ⟨mem,notMoved⟩ := List.mem_filter.mp stay
  have liveBefore := inv.2 v mem
  suffices same : publish c.heap z v.slot = c.heap v.slot by
    simpa only [Valid,same] using liveBefore
  have noFresh : (required z).find? (fun r => r.slot == v.slot) = none := by
    apply List.find?_eq_none.mpr
    intro r mr
    have h := unused ok _ mr
    simp [virgin] at h
    intro equal
    have := beq_iff_eq.mp equal
    have dead := h.1.1.1
    simp [this,liveBefore.1] at dead
  simp only [publish,noFresh,commit]
  cases found : z.args.find? (fun x => x.ref.slot == v.slot) with
  | none => rfl
  | some x =>
    have same : x.ref.slot = v.slot := by simpa using List.find?_some found
    have hit := List.mem_of_find?_eq_some found
    have endAt : x.finish = .retain := by
      simp at notMoved
      exact notMoved _ hit same
    simp [endAt,ThorContracts.after]

theorem continued {c p z} (ok : Returns c p z) {vs}
    (inv : Inventory c.heap vs) (ready : caller vs z) :
    Inventory (publish c.heap z) (resume vs z) ∧
    ∀ x ∈ z.args, x.finish ≠ .retain → x.ref ∈ vs ∧ x.ref ∉ resume vs z := by
  simp only [caller,Bool.and_eq_true,List.all_eq_true] at ready
  have after : Inventory (publish c.heap z) (resume vs z) := by
    refine ⟨of_decide_eq_true ready.2,?_⟩
    intro v mem
    simp only [resume,List.mem_append] at mem
    rcases mem with (stay | sent) | out
    · exact retained ok inv stay
    · obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp sent
      split at h <;> try contradiction
      rename_i e
      rw [← Option.some.inj h]
      exact (writeBack ok hx e).2
    · exact owner ok out
  refine ⟨after,?_⟩
  intro x mx changed
  have path := checked (authorized ok) mx
  have lin := linear (authorized ok) mx changed
  have ticket : x.owner := by
    simp only [ThorContracts.check,ThorContracts.permits,input,Bool.and_eq_true] at path
    have authority := path.1.1.1.1.1.1.2
    cases perm : x.perm <;>
      simp [perm,ThorContracts.Permission.linear] at lin authority
    · have ending := path.1.1.2
      simp [Line.path,perm,ThorContracts.matchesEnd,changed] at ending
    · exact authority.1.1
    · exact authority.1.1
  exact ⟨by simpa [ticket] using ready.1 _ mx,
    fun mem => changed ((live ok mx).mp (after.2 _ mem))⟩

-- The caller inventory remains live and unique at arbitrary call depth.
inductive Chain : Heap → List Ref → Heap → List Ref → Prop where
  | nil : Chain h vs h vs
  | call : Returns c p z → caller vs z →
      Chain (publish c.heap z) (resume vs z) h' vs' → Chain c.heap vs h' vs'

theorem across {h vs h' vs'} (calls : Chain h vs h' vs') (inv : Inventory h vs) :
    Inventory h' vs' := by
  induction calls with
  | nil => exact inv
  | call ok ready _ ih => exact ih (continued ok inv ready).1

end ThorPermitSession
