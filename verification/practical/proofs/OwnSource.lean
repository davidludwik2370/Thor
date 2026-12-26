import OwnEffects
import P3GeneralLifetimeCases

/- The local join proof does not supply an address, an offset, or a loan
   discipline. State these bindings explicitly at the Phase 3 boundary. -/
namespace Practical.Own.Source
open PartC Production Production.Standard.General.Lifetime Production.Standard.General.Control
set_option autoImplicit false

structure Binding (h : Heap) (p : Path) (o : Owner) (a : AccessPath) : Prop where
  selected : p.chosen = some o
  current : p.life o = .live → a.current h
  extent : p.life o = .live → a.allocation.present h.shared

def Authorizes (slots : Slots Facts) (p : Path) (o : Owner) :=
  slots.holds (fun f => Covers f p) ∧ slots.all (fun f => f.permits o)

theorem physical_read {h : Heap} {a : AccessPath} {i n}
    (present : a.allocation.present h.shared) (fits : i+n ≤ a.allocation.size) :
    Vetting.legal h (.read a.allocation i n) := by
  obtain ⟨v,found,extent⟩ := present
  exact ⟨(v,a.allocation.base.offset+i),by simp [readable,found,guard,extent,fits]⟩

theorem selected_read {h p o a slots i n} (bind : Binding h p o a)
    (auth : Authorizes slots p o) (fits : i+n ≤ a.allocation.size) :
    a.read h i n := by
  obtain ⟨_,cover,ok⟩ := Slots.use auth.1 auth.2
  have alive := permits_live cover bind.selected ok
  exact ⟨bind.current alive,physical_read (a := a) (bind.extent alive) fits⟩

-- Exact whole-allocation geometry and active loans are separate premises.
structure Layout (h : Heap) (p : Path) (a : AccessPath) : Prop where
  base : p.view = false → a.allocation.base.offset = 0
  mutable : p.view = false → a.allocation.mutable
  title : p.view = false → ∃ t, a.epoch = some t ∧ a.allocation.owner = some t
  exactSize : p.view = false → ∀ v, h.shared.objects.lookup (origin a.allocation.base) =
    some v → a.allocation.size = v.bits.length
  clear : freeOfLoans h.shared a.allocation.base

theorem whole_end {h p o a} {slots : Slots Facts} (bind : Binding h p o a)
    (layout : Layout h p a)
    (rep : slots.holds (fun f => Covers f p)) (ok : slots.all (fun f => f.whole o)) :
    a.release h ∧ Vetting.legal h (.transfer a.allocation) := by
  obtain ⟨_,c,whole⟩ := Slots.use rep ok
  have alive := whole_live c whole bind.selected
  have own := (transfer c whole alive).2
  have zero := layout.base own
  have orig : origin a.allocation.base = a.allocation.base := by
    simp [origin,← zero]
  obtain ⟨t,stamp,title⟩ := layout.title own
  have cur := bind.current alive
  have tag : h.shared.owners.lookup a.allocation.base = some t := by
    simpa [AccessPath.current,orig,stamp] using cur
  obtain ⟨v,entry,_⟩ := bind.extent alive
  have ready : Production.Authority.CanEnd h a.allocation :=
    ⟨⟨zero,layout.mutable own,⟨t,title,tag⟩,v,orig ▸ entry,
        layout.exactSize own v entry⟩,layout.clear⟩
  exact ⟨⟨cur,ready⟩,ready⟩

-- A chain of unreticketed projections can cross any number of helpers.
-- The type of the callee (direct or callback) does not change the epoch.
inductive Forward (a : AccessPath) : AccessPath → Prop
  | first {b s route lo n wr} : a.borrow s route lo n wr = some b → Forward a b
  | next {b c s route lo n wr} : Forward a b →
      b.borrow s route lo n wr = some c → Forward a c

theorem forwarding {a b} (path : Forward a b) (h : Heap) :
    sameAllocation a.allocation.base b.allocation.base ∧ b.epoch = a.epoch ∧
    (b.current h ↔ a.current h) ∧ ¬b.release h ∧ ¬Vetting.legal h (.transfer b.allocation) ∧
    (a.allocation.present h.shared → b.allocation.present h.shared) := by
  have once : ∀ {x y : AccessPath} {s route lo n wr},
      x.borrow s route lo n wr = some y →
      sameAllocation x.allocation.base y.allocation.base ∧ y.epoch = x.epoch ∧
      (y.current h ↔ x.current h) ∧ ¬y.release h ∧ ¬Vetting.legal h (.transfer y.allocation) ∧
      (x.allocation.present h.shared → y.allocation.present h.shared) := by
    intro x y s route lo n wr made
    obtain ⟨epoch,cur,no⟩ := projected made h
    obtain ⟨w,part,rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨same,_,_,_,bound⟩ := cannotAmplify part
    refine ⟨⟨same.1.symm,same.2.symm⟩,epoch,cur,no,
      fun ok => viewNotOwner part h.shared ok.1,?_⟩
    rintro ⟨v,found,fit⟩
    have base : origin w.base = origin x.allocation.base := by
      simp [origin,same.1,same.2]
    exact ⟨v,by rw [← base] at found; exact found, Nat.le_trans bound fit⟩
  induction path with
  | first made => exact once made
  | next _ made ih =>
    obtain ⟨xy,e,c,_,_,present⟩ := ih
    obtain ⟨yz,e',c',no,deny,present'⟩ := once made
    exact ⟨⟨xy.1.trans yz.1,xy.2.trans yz.2⟩,e'.trans e,c'.trans c,no,deny,present' ∘ present⟩

theorem callback_read {h p o a b slots i n} (bind : Binding h p o a)
    (auth : Authorizes slots p o) (pass : Forward a b) (fits : i+n ≤ b.allocation.size) :
    b.read h i n ∧ ¬b.release h ∧ ¬Vetting.legal h (.transfer b.allocation) := by
  obtain ⟨_,c,ok⟩ := Slots.use auth.1 auth.2
  have live := permits_live c bind.selected ok
  obtain ⟨_,_,cur,deny,no,extent⟩ := forwarding pass h
  exact ⟨⟨cur.mpr (bind.current live),physical_read (a := b) (extent (bind.extent live)) fits⟩,deny,no⟩

theorem old_ticket {a b r ticket} (pass : Forward a b)
    (same : origin a.allocation.base = r) (held : a.epoch = some ticket)
    (h i n) : ¬b.read (Standard.Flow.reissue h r ticket) i n := by
  intro ok
  exact expired same held h ((forwarding pass _).2.2.1.mp ok.1)

theorem read_live {h : Heap} {w : Window} {i n}
    (ok : Vetting.legal h (.read w i n)) : live h.shared w.base := by
  obtain ⟨v,e⟩ := ok
  unfold readable at e
  cases found : h.shared.objects.lookup (origin w.base) with
  | none => simp [found] at e
  | some value =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨(origin w.base,value),by rw [eq]; simp,rfl,rfl⟩

theorem revoked_read {h a k b} (pass : Forward a b) (fresh : Fresh h)
    (done : Production.Authority.End h a.allocation k) (i n) :
    ¬Vetting.legal k (.read b.allocation i n) :=
  fun ok => Production.Authority.revoked fresh done (forwarding pass h).1 (read_live ok)

end Practical.Own.Source
