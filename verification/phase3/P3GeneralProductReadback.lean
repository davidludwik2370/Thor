import P3GeneralProductResultPlaces

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

variable {a : Address} {c : Catalogue} {s next writes : Cells} {keys : List (Slot × Column)}

-- A complete write has exactly the address's keys, even for nil
-- headers. Nothing is dropped when projecting the non-owning leaves.
theorem keyOrder {vs} (domain : a.keys c = some keys)
    (ready : a.prepare c vs = some writes) :
    (writes.map Prod.fst).Nodup ∧ writes.map Prod.fst = keys.map Prod.fst := by
  have unique : (keys.map Prod.fst).Nodup := by
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp domain
    obtain ⟨_,nodup,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simpa [guard,failure] using nodup
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp ready
  rw [domain] at same
  cases same
  obtain ⟨_,arity,each⟩ := Option.bind_eq_some_iff.mp rest
  have len : keys.length = vs.length := by simpa [guard,failure] using arity
  have order : writes.map Prod.fst = (keys.zip vs).map (fun item => item.1.1) := by
    apply List.ext_getElem?
    intro i
    have atIndex := (Origins.position each).2 i
    rw [List.getElem?_map,List.getElem?_map]
    cases atKey : (keys.zip vs)[i]? with
    | none => rw [atKey,Option.bind_none] at atIndex; rw [← atIndex]; rfl
    | some entry =>
      obtain ⟨⟨k,x⟩,v⟩ := entry
      rw [atKey,Option.bind_some] at atIndex
      have lt := (List.getElem?_eq_some_iff.mp atKey).choose
      rw [(Origins.position each).1] at lt
      rw [List.getElem?_eq_getElem lt] at atIndex ⊢
      cases v <;>
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp atIndex <;>
        rw [← eq] <;> rfl
  have shape : writes.map Prod.fst = keys.map Prod.fst := by
    rw [order]
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map Prod.fst) (List.map_fst_zip (l₂ := vs) (Nat.le_of_eq len))
  exact ⟨shape.symm ▸ unique,shape⟩

theorem selectedKey {item} (distinct : (writes.map Prod.fst).Nodup) (member : item ∈ writes) :
    writes.lookup item.1 = some item.2 := by
  induction writes with
  | nil => contradiction
  | cons entry ws ih =>
    obtain ⟨k,v⟩ := entry
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have diff : item.1 ≠ k := by
        intro same
        change k ∉ ws.map Prod.fst at fresh
        apply fresh
        rw [← same]
        exact List.mem_map_of_mem (f := Prod.fst) later
      rw [List.lookup_cons,show (item.1 == k) = false from beq_eq_false_iff_ne.mpr diff]
      exact ih tail later

theorem readKeys (order : writes.map Prod.fst = keys.map Prod.fst)
    (supplied : ∀ item ∈ writes, s.lookup item.1 = some item.2) :
    keys.mapM (fun pair => s.lookup pair.1) = some (writes.map Prod.snd) := by
  induction writes generalizing keys with
  | nil => cases keys <;> simp_all
  | cons item tail ih =>
    cases keys with
    | nil => contradiction
    | cons first rest =>
      obtain ⟨same,later⟩ := List.cons.inj order
      have read := supplied item List.mem_cons_self
      have tailRead := ih later (fun x mem => supplied x (List.mem_cons_of_mem _ mem))
      rw [List.mapM_cons,← same,read,tailRead]
      rfl

theorem readAfterWrite {vs obligations}
    (ok : a.write c vs s = some (next,obligations)) :
    ∃ cells, a.prepare c vs = some cells ∧ a.read c next = some (cells.map Prod.snd) ∧
      obligations = cells.filterMap Prod.snd := by
  obtain ⟨ws,ready,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ks,domain,_⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨distinct,order⟩ := keyOrder domain ready
  have facts := updated ok ready
  refine ⟨ws,ready,?_,facts.1⟩
  unfold Address.read
  rw [domain]
  exact readKeys (s := next) order (fun item mem => facts.2.2.2 _ _ (selectedKey distinct mem))

-- For any projected sibling (possibly itself an aggregate), reading
-- all its leaves has exactly the old result. The caller supplies just
-- the two layouts and their disjointness, never the computed writes.
theorem readOutside {b : Address} {other vs obligations}
    (ok : a.write c vs s = some (next,obligations))
    (left : a.keys c = some keys) (right : b.keys c = some other)
    (apart : ∀ k ∈ other.map Prod.fst, k ∉ keys.map Prod.fst) :
    b.read c next = b.read c s := by
  obtain ⟨ws,ready,_⟩ := Option.bind_eq_some_iff.mp ok
  have order := (keyOrder left ready).2
  have same : ∀ x ∈ other, next.lookup x.1 = s.lookup x.1 := by
    intro x member
    apply (updated ok ready).2.2.1
    have miss := apart x.1 (List.mem_map_of_mem (f := Prod.fst) member)
    rw [← order] at miss
    apply List.lookup_eq_none_iff.mpr
    intro y inside
    exact bne_iff_ne.mpr (fun eq => miss (eq.symm ▸ List.mem_map_of_mem (f := Prod.fst) inside))
  unfold Address.read
  rw [right]
  suffices other.mapM (fun x => next.lookup x.1) = other.mapM (fun x => s.lookup x.1) from this
  clear apart right
  induction other with
  | nil => rfl
  | cons x xs ih =>
    have here := same x List.mem_cons_self
    have later := ih (fun y hy => same y (List.mem_cons_of_mem _ hy))
    rw [List.mapM_cons,List.mapM_cons,here,later]

theorem readInitial {group}
    (init : a.initial c = some group) (distinct : (s.map Prod.fst).Nodup)
    (within : ∀ item ∈ group, item ∈ s) :
    a.read c s = some (group.map Prod.snd) := by
  obtain ⟨ks,domain,each⟩ := Option.bind_eq_some_iff.mp init
  have order : group.map Prod.fst = ks.map Prod.fst := by
    apply List.ext_getElem?
    intro i
    have step := (Origins.position each).2 i
    rw [List.getElem?_map,List.getElem?_map]
    cases found : ks[i]? with
    | none => rw [found,Option.bind_none] at step; rw [← step]; rfl
    | some entry =>
      obtain ⟨k,col⟩ := entry
      rw [found,Option.bind_some] at step
      have lt := (List.getElem?_eq_some_iff.mp found).choose
      rw [(Origins.position each).1] at lt
      rw [List.getElem?_eq_getElem lt] at step ⊢
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp step
      rw [← eq]
      rfl
  unfold Address.read
  rw [domain]
  exact readKeys (s := s) order (fun item mem => selectedKey distinct (within item mem))

-- The result of this read comes from the original source declaration
-- and activation. Each initial value depends only on the declared type.
theorem sourceInitial {host req n log z r}
    (done : inspectSource host req n = some log) (visited : z ∈ log.frames)
    (declared : r ∈ z.unit.ports.results) (named : r.name.isEmpty = false) :
    let d := z.unit.ports
    let serial := z.site.id.serial
    let addr := resultPlace d serial r
    ∃ env cells ks payload,
      outputsAt d serial = some (env,cells) ∧
      (slot (r.binder,[]) false serial,Operand.place addr) ∈ env ∧
      addr.keys d.catalogue = some ks ∧ addr.read d.catalogue cells = some payload ∧
      ∀ i : Nat, ∀ k col, ks[i]? = some (k,col) →
        ∃ v, zero col.type = some v ∧ payload[i]? = some v := by
  obtain ⟨_,_,env,cells,start,mem,distinct,group,init,within⟩ :=
    resultFromSource done visited declared named
  obtain ⟨ks,keys,_⟩ := Option.bind_eq_some_iff.mp init
  refine ⟨env,cells,ks,_,start,mem,keys,readInitial init distinct within,?_⟩
  intro i k col atIndex
  obtain ⟨v,ok,atCell⟩ := initialField init keys atIndex
  exact ⟨v,ok,by rw [List.getElem?_map,atCell]; rfl⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
