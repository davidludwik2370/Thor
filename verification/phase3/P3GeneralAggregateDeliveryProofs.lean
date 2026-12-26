import P3GeneralAggregateDelivery

namespace Production.Standard.General.Resolved.Core
open PartC Control
set_option autoImplicit false

-- No graph entry that is used as a pure record producer is exempt from
-- the check, even when another entry forwards its entire result.
theorem Delivery.allProducers {ds : Files} {keys : Delivery.Keys}
    {accept : Delivery.Table → Decl → Bool} (ok : Delivery.checkedWith ds keys accept)
    {d : Decl} (found : d ∈ ds.flatten) (aggregate : keys.contains d.head.key)
    (pureBody : d.head.pureFn) : ∃ t, accept t d := by
  unfold Delivery.checkedWith at ok
  have atBody := List.all_eq_true.mp ok d found
  simp only [aggregate,pureBody,Bool.and_self,↓reduceIte] at atBody
  exact ⟨_,atBody⟩

theorem Rights.borrowStaysBorrowed (w : Window) (raw : Value)
    (missing : w.owner = none) (zero : raw.bits.head? = some 0) (s : Shared) :
    ¬(Rights.permission (Rights.mark w raw) w).owns s := by
  intro h
  have marked := (Rights.noUpgrade _ w missing h).1
  rw [(Rights.unmark w raw zero).2] at marked
  simp [Rights.granted,missing] at marked

-- Even a second complete header cannot dispose the first ticket again.
theorem Rights.exhausted {w x : Window} (a b : Value) (s : Shared)
    (same : sameAllocation w.base x.base) :
    ¬live (release s (Rights.permission a w).base) (Rights.permission b x).base := by
  rw [(Rights.sameBlock a w).1,(Rights.sameBlock b x).1,releasedViews]
  exact fun h => h.2 same

theorem Promotion.first (p : Site) (raw : Value) (seen : List Ref)
    (s : Promotion.Slot) (ss : List Promotion.Slot) (w : Window)
    (valid : Promotion.header raw s = some (some w)) (unique : seen.contains w.base = false) :
    Promotion.deliver p raw seen (s::ss) = Promotion.deliver p raw (w.base::seen) ss := by
  simp at unique
  simp [Promotion.deliver,valid,unique]

theorem Promotion.repeated (p : Site) (raw : Value) (seen : List Ref)
    (s : Promotion.Slot) (ss : List Promotion.Slot) (w : Window)
    (valid : Promotion.header raw s = some (some w)) (prior : seen.contains w.base) :
    ∃ next : Value → Nat → Window → Code,
      Promotion.deliver p raw seen (s::ss) =
        .action (.load p w 0 w.size (if s.2 == .slice then "int-array" else "string")
          fun payload => .fresh fun n => .action (.allocate p n 0 payload (next payload n))) := by
  refine ⟨fun _ _ dst => match Promotion.rewrite raw s dst with
    | some v => Promotion.deliver p v seen ss
    | none => malformed "pure result header",?_⟩
  simp at prior
  simp [Promotion.deliver,valid,prior]
  rfl

-- Reusing a numeric slot cannot alias a live source. Either order of
-- cleanup preserves the other occurrence of a promoted field.
theorem Promotion.independent {h : Heap} (fresh : Fresh h) (slot : Nat)
    (payload : Value) {original : Ref} (prior : live h.shared original) :
    let (copy,after) := claim h slot 0 payload
    copy.owns after.shared ∧
    live (release after.shared original) copy.base ∧
    live (release after.shared copy.base) original := by
  obtain ⟨x,mem,ident⟩ := prior
  have different : original.generation < h.next := ident.2 ▸ fresh x mem
  have distinct : ¬sameAllocation original (claim h slot 0 payload).1.base :=
    fun same => (Nat.ne_of_lt different) same.2
  refine ⟨⟨rfl,rfl,⟨0,rfl,?_⟩,⟨payload,?_,rfl⟩⟩,
    (releasedViews _ _ _).mpr ⟨?_,distinct⟩,(releasedViews _ _ _).mpr ⟨?_,?_⟩⟩
  · simp
  · simp
  · exact ⟨(_,payload),List.mem_cons_self ..,rfl,rfl⟩
  · exact ⟨x,List.mem_cons_of_mem _ mem,ident⟩
  · exact fun same => distinct ⟨same.1.symm,same.2.symm⟩

end Production.Standard.General.Resolved.Core

namespace Production.Standard.General.Reference.Surface.RecordDelivery
open PartC Resolved.Core
set_option autoImplicit false

theorem allOutstanding {bs : Bindings} {used : Keys} (ok : settles bs used) :
    used.Nodup ∧ ∀ k, k ∈ used ↔ k ∈ due bs := by
  simp only [settles,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at ok
  exact ⟨ok.1.1,fun k => ⟨ok.2 k,ok.1.2 k⟩⟩

theorem moved {bs bs' : Bindings} {used : Keys} {k : Callee} (ok : rebind bs k used = some bs') :
    ∀ entry, entry ∈ bs' ↔ entry = (k,k) ∨ entry ∈ bs ∧ entry.2 ∉ used := by
  unfold rebind at ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp [List.mem_filter]

theorem inputIsNotOwner (c : Context) (k : Callee) :
    delivered c [] (.name k) = false := by
  simp [delivered,owners]

theorem eitherExit {c : Context} {bs : Bindings} {fall : Bool} {test yes no : Expr}
    (ok : exits c bs fall (.conditional test yes no)) :
    exits c bs fall yes ∧ exits c bs fall no := by
  simp only [exits,Bool.and_eq_true] at ok
  exact ⟨ok.1.2,ok.2⟩

theorem forwarded {c : Context} {p : Site} {k : Callee} {args : List Expr}
    (checked : c.records.contains k) (reads : plainArgs c args) :
    delivered c [] (.direct p k args) = true := by
  simp at checked
  simp [delivered,owners,checked,reads,settles,due]

end Production.Standard.General.Reference.Surface.RecordDelivery
