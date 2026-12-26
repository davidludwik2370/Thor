import P3GeneralPublication

/- Serialization for an allocated, single-value result of a checked fn.
   The inventory fixes the exact domain, including nested occurrences.
   No interpreter, heap search bound or cache metadata supplies the list. -/
namespace Production.Standard.General.Staging.Publication.Serial
open PartC Standard.Graph Safety
set_option autoImplicit false

abbrev Ledger := List Pure.Delivery

def bases (ds : Ledger) := ds.map fun d => Production.origin d.published.base

def read (src : Heap) (r : Ref) : Option (Ref × Value) :=
  (src.shared.objects.lookup r).map (r,·)

def cells (src : Heap) (ds : Ledger) : Option Cells :=
  (bases ds).mapM (read src)

theorem extract {src : Heap} {rs : List Ref}
    (live : ∀ r ∈ rs, Production.origin r = r ∧ ∃ x, src.shared.objects.lookup r = some x) :
    ∃ cs, rs.mapM (read src) = some cs ∧ keys cs = rs ∧
      ∀ e ∈ cs, src.shared.objects.lookup (Production.origin e.1) = some e.2 := by
  induction rs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨base,x,hit⟩ := live _ List.mem_cons_self
    obtain ⟨cs,ok,dom,every⟩ := ih (fun _ m => live _ (List.mem_cons_of_mem r m))
    refine ⟨(r,x)::cs,by simp [List.mapM_cons,read,hit,show rs.mapM (read src) = _ from ok],
      congrArg (List.cons r) dom,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · change src.shared.objects.lookup (Production.origin r) = some x
      rwa [base]
    · exact every e tail

variable {last src : Heap} {root : Value} {ds : Ledger} {vs : List Value}

structure Output (last src : Heap) (vs : List Value) (root : Value) (ds : Ledger) : Prop where
  inventory : Inventory last vs ⟨src,ds,[root]⟩
  owned : ∀ d ∈ ds, d.published.owns src.shared
  unique : (bases ds).Nodup

theorem checked {m : Flow.Machine} {l : Labels m} {a b log}
    (ok : correct l a b log vs ⟨src,ds,[root]⟩) : Output b.1 src vs root ds := by
  obtain ⟨_,_,_,_,valid⟩ := ok.1
  exact ⟨ok.2.2,fun _ mem => (valid.outside _ mem).2,valid.separate⟩

variable (out : Output last src vs root ds)
include out

theorem normalized {d} (mem : d ∈ ds) :
    Production.origin d.published.base = d.published.base := by
  have zero := (out.owned d mem).1
  generalize d.published.base = r at zero ⊢
  cases r
  simp_all only [Production.origin]

theorem domain (r : Ref) :
    r ∈ bases ds ↔ ∃ p, At src [root] p r := by
  constructor
  · intro mem
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨p,_,found⟩ := out.inventory.used _ hit
    rw [normalized out hit]
    exact ⟨_,found⟩
  · rintro ⟨p,found⟩
    obtain ⟨d,mem,rfl,_⟩ := out.inventory.target _ _ found
    exact List.mem_map.mpr ⟨_,mem,normalized out mem⟩

theorem serialized :
    ∃ cs, cells src ds = some cs ∧ keys cs = bases ds ∧
      (keys cs).Nodup ∧ Captured src ⟨root,cs⟩ := by
  have all : ∀ r ∈ bases ds, Production.origin r = r ∧
      ∃ x, src.shared.objects.lookup r = some x := by
    intro r mem
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp mem
    rw [normalized out hit]
    obtain ⟨x,seen,_⟩ := (out.owned _ hit).2.2.2
    exact ⟨normalized out hit,x,seen⟩
  obtain ⟨cs,extracted,keysEq,stored⟩ := extract all
  refine ⟨cs,extracted,keysEq,keysEq.symm ▸ out.unique,?_⟩
  refine fromDelivery out.inventory (fun _ hit => normalized out hit) stored ?_
  intro r mem
  exact (domain out r).mp (keysEq ▸ mem)

theorem edges {cs} (done : cells src ds = some cs) :
    (∀ e ∈ root.references, Production.origin e.2 ∈ keys cs) ∧
    ∀ m : Moved, (∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs) → Closed cs m := by
  obtain ⟨found,ok,keysEq,_,cap⟩ := serialized out
  have same := Option.some.inj (ok.symm.trans done)
  subst cs
  have inside : ∀ p a, At src [root] p a → Production.origin a ∈ keys found := by
    intro p a hit
    rw [cap.whole _ _ hit,keysEq]
    exact (domain out a).mpr ⟨_,hit⟩
  constructor
  · rintro ⟨off,r⟩ mem
    obtain ⟨j,ref⟩ := List.mem_iff_getElem?.mp mem
    exact inside [0,j] r (.root rfl ref)
  · intro m dom
    refine ⟨?_,?_,dom⟩
    · intro r mem
      obtain ⟨_,hit⟩ := cap.used _ mem
      exact cap.whole _ _ hit
    · rintro ⟨r,x⟩ mem a child
      obtain ⟨p,par⟩ := cap.used r (List.mem_map_of_mem (f := Prod.fst) mem)
      obtain ⟨t,ptr,rfl⟩ := List.mem_map.mp child
      obtain ⟨⟨off,b⟩,member,rfl⟩ := List.mem_map.mp ptr
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp member
      exact inside _ _ (.child par (cap.stored _ mem) get)

end Production.Standard.General.Staging.Publication.Serial
