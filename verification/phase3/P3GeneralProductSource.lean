import P3GeneralProductEvidence

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement.Activation
variable {p : Program} {n : Nat} {r : Report} {z : Visit}

theorem everyEntry {zs q e x} {pos : Nat}
    (h : Evidence p n r zs) (atStep : zs[pos]? = some (q,e))
    (call : Replay.identify (p := project p) q = some x) :
    ∃ j : Nat, ∃ v, (calls p zs)[j]? = some pos ∧ r.frames[j]? = some v ∧
      v.site = x ∧ Recovered p ((r.receipt.events.drop pos).map Prod.fst) v := by
  have inside : pos ∈ calls p zs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp atStep).choose,?_⟩
    simp [atStep,call]
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨len,each⟩ := Origins.position h.capture
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [len] at lt
  have atVisit := List.getElem?_eq_getElem (l := r.frames) lt
  have hit := each j
  rw [found,atVisit,Option.bind_some] at hit
  refine ⟨j,_,found,atVisit,?_,?_⟩
  · unfold measure at hit
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atStep).choose,
      (List.getElem?_eq_some_iff.mp atStep).choose_spec] at hit
    obtain ⟨target,seen,hit⟩ := Option.bind_eq_some_iff.mp hit
    rw [call] at seen
    cases seen
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    exact (congrArg Visit.site (Option.some.inj hit)).symm
  · rw [h.events,← List.map_drop,List.map_map]
    exact measured h.trace hit

def FromFile (host : Platform) (req : Production.Origins.Prepared) (v : Visit) :=
  ∃ raw hs symbol h,
    Surface.table host req = some raw ∧ Surface.callingConvention host.host raw = some hs ∧
    (symbol,h) ∈ hs ∧ readUnit hs symbol h = some v.unit ∧
    coreBody hs h = some v.unit.decl ∧ v.site.declaration = h.head.key ∧
    (symbol = "main" ∧ h.contract = none ∧ v.unit.ports.summary = ⟨[],[]⟩ ∨
      symbol ≠ "main" ∧ derive h = some v.unit.ports)

theorem interface {hs symbol h u} (read : readUnit hs symbol h = some u) :
    coreBody hs h = some u.decl ∧ u.ports.callee = h.head.key ∧
    (symbol = "main" ∧ h.contract = none ∧ u.ports.summary = ⟨[],[]⟩ ∨
      symbol ≠ "main" ∧ derive h = some u.ports) := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨d,bodyAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,key,rest⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard,failure] at key
  dsimp only at rest
  split at rest
  · rename_i main
    obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,joined,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases joined
    cases rest
    simp [guard,failure] at valid
    exact ⟨bodyAt,key,.inl ⟨beq_iff_eq.mp main,valid.1,rfl⟩⟩
  · rename_i other
    obtain ⟨ports,joined,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    refine ⟨bodyAt,?_,.inr ⟨by simpa using other,joined⟩⟩
    unfold derive at joined
    obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp joined
    obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp joined
    obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp joined
    obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp joined
    obtain ⟨_,_,joined⟩ := Option.bind_eq_some_iff.mp joined
    cases joined
    rfl

theorem sourceContract {host req} (done : inspectSource host req n = some r)
    (member : z ∈ r.frames) : FromFile host req z ∧ z.claim := by
  obtain ⟨prog,source,checked⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨_,choice,_⟩,claim⟩ := claimed checked member
  obtain ⟨inside,key,_⟩ := unique choice
  refine ⟨?_,claim⟩
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨raw,parsed,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨hs,formed,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨units,built,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,source⟩ := Option.bind_eq_some_iff.mp source
  cases source
  obtain ⟨j,atUnit⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨⟨name,h⟩,seen,read⟩ := Option.bind_eq_some_iff.mp ((Origins.position built).2 j |>.trans atUnit)
  obtain ⟨bodyAt,keyAt,terms⟩ := interface read
  exact ⟨raw,hs,name,h,parsed,formed,List.mem_of_getElem? seen,read,bodyAt,key.symm.trans keyAt,terms⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
