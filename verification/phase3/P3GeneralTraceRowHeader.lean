import P3GeneralCrossBacking
import P3GeneralRowAllocated

namespace Production.Standard.General.History.SourcePlace.Calls.Rows
open PartC Control Lifetime Resolved.Core Resolved.Core.Transfer.Lists Origins.Storage Origins.Storage.Growth
set_option autoImplicit false

-- The two tickets are read from the logical owners proved by the
-- history. Neither is inferred by consulting the latest heap.
def frozen (dst : Site) (outer : Window) (i t : Nat) : Held SliceHeader :=
  ⟨⟨Origins.localAt dst,[.backing,.item i],
    ⟨⟨{outer.base with offset := i*16},16,true,none⟩,rfl⟩,fun _ => none⟩,t,[]⟩

def proofAt (outer : Window) (i : Nat) (w : Window) (u : Nat) :=
  Transfer.capture {outer.base with offset := i*16} w u

def readAt (h : Heap) (dst : Site) (outer : Window) (i : Nat) (w : Window) :
    Option AccessPath := do
  let t ← outer.owner
  let u ← w.owner
  let v ← backing h (frozen dst outer i t) (proofAt outer i w u)
  location v

variable {h : Heap} {outer w : Window} {v : Value} {xs : List Window} {i t u : Nat}

theorem headerAt (loaded : Loaded h (some outer) v xs) (ticket : outer.owner = some t)
    (dst : Site) (i : Nat) :
    descriptor (frozen dst outer i t) = slotAt h outer i := by
  obtain ⟨n,own,epoch⟩ := loaded.backing.1.2.2.1
  rw [ticket] at own
  cases own
  have base : Production.origin {outer.base with offset := i*16} = outer.base := by
    exact congrArg (fun offset => {outer.base with offset}) loaded.backing.1.1.symm
  change Transfer.Slot.mk _ (some t) = Transfer.Slot.mk _
    (h.shared.owners.lookup (Production.origin {outer.base with offset := i*16}))
  rw [base,epoch]
  rfl

theorem originalRow (loaded : Loaded h (some outer) v xs) (member : xs[i]? = some w)
    (ticket : w.owner = some u) :
    Transfer.recover (slotAt h outer i) h (proofAt outer i w u) = some w ∧ w.size % 8 = 0 := by
  obtain ⟨n,held,ok⟩ := regain loaded member
  rw [ticket] at held
  cases held
  refine ⟨ok,?_⟩
  have image := loaded.packed i w member
  unfold physical Transfer.image Nested.encode at image
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp image
  obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure,Transfer.view,Transfer.Receipt.owner,Nested.stride,Transfer.capture] at test
  exact test.1

theorem obtained (loaded : Loaded h (some outer) v xs) (member : xs[i]? = some w)
    (dst : Site) :
    ∃ a, readAt h dst outer i w = some a ∧ a.localSlot = Origins.localAt dst ∧
      a.path = [.backing,.item i,.backing] ∧ a.epoch = w.owner ∧ a.current h ∧
      a.allocation.base = w.base ∧ a.allocation.size = w.size ∧
      a.allocation.owner = none ∧ a.allocation.mutable ∧
      a = ⟨Origins.localAt dst,[.backing,.item i,.backing],
        ⟨w.base,w.size,true,none⟩,w.owner,[Origins.localAt dst]⟩ := by
  obtain ⟨t,held,_⟩ := loaded.backing.1.2.2.1
  obtain ⟨u,owner,_⟩ := regain loaded member
  obtain ⟨recovered,aligned⟩ := originalRow loaded member owner
  let x := frozen dst outer i t
  let r := proofAt outer i w u
  have size : r.bytes = r.bytes / 8 * 8 := by change w.size = w.size / 8 * 8; omega
  have ok : backing h x r = some (.slice wordInt (r.bytes / 8) (refer x r _ size)) := by
    unfold Transfer.recover at recovered
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp recovered
    obtain ⟨raw,contents,claim⟩ := Option.bind_eq_some_iff.mp rest
    have exactHeader : (descriptor x).contents h = some raw := by
      rw [show descriptor x = _ from headerAt loaded held dst i,contents]
    refine Option.bind_eq_some_iff.mpr ⟨raw,exactHeader,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨w,claim,?_⟩
    dsimp only
    split
    · rfl
    · contradiction
  obtain ⟨_,_,_,a,loc,localSlot,path,epoch,live,base,borrow,access⟩ := crosses ok
  have found : readAt h dst outer i w = some a := by
    exact Option.bind_eq_some_iff.mpr ⟨_,held,Option.bind_eq_some_iff.mpr ⟨_,owner,
      Option.bind_eq_some_iff.mpr ⟨_,ok,loc⟩⟩⟩
  cases loc
  exact ⟨_,found,localSlot,path,epoch.trans owner.symm,live,base,rfl,borrow,access.mpr rfl,by rw [owner]; rfl⟩

end Production.Standard.General.History.SourcePlace.Calls.Rows
