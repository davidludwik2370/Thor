import StorageCheckpoint
import P3GeneralSourceObjectRegions
import P3GraphContract

/- A finite certificate for possibly cyclic, shared typed graphs. Re-read
   each node from the original heap using the source object inspector.
   Require closure, not a user-supplied promise about the edges. Extras in
   a certificate do not imply reachability or permission to release. -/
namespace Practical.Storage.Aliases
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
set_option autoImplicit false

abbrev Node := Ref × Ground

def edges (h : Heap) (t : Table) (x : Node) : Option Scan := do
  let .ok s ← (inspect h t ⟨[],[],[],[]⟩ x.1 x.2).run | none
  return s

inductive Reach (h : Heap) (t : Table) (roots : List Node) : Node → Prop where
  | root {x} : x ∈ roots → Reach h t roots x
  | child {x y s} : Reach h t roots x → edges h t x = some s → y ∈ s.todo → Reach h t roots y

-- The heap uses allocation-relative offsets. A native entry must also
-- supply base alignment. Accept only checked used and capacity extents.
def fits (h : Heap) (limit : Nat) (r : Region) : Bool :=
  decide (r.used ≤ r.size ∧ r.base.offset + r.size ≤ limit ∧
    0 < r.align ∧ r.align ∣ r.base.offset) &&
  (readable h (Standard.Graph.view r.size r.base) 0 r.size).isSome

def checkedAt (h : Heap) (t : Table) (limit : Nat) (seen : List Node) (x : Node) :=
  (t.lookup x.2).any (fun i => fits h limit (full x.1 i.size)) &&
  (edges h t x).any fun s => s.todo.all (seen.contains ·) &&
    s.links.all (fun l => fits h limit l.2)

def check (h : Heap) (t : Table) (limit : Nat) (roots seen : List Node) :=
  roots.all (seen.contains ·) && seen.all (checkedAt h t limit seen)

variable {h : Heap} {t : Table} {limit : Nat} {roots seen : List Node}

theorem recorded (ok : check h t limit roots seen) {x} (visit : Reach h t roots x) :
    x ∈ seen ∧ checkedAt h t limit seen x := by
  obtain ⟨start,all⟩ := Bool.and_eq_true_iff.mp ok
  have occurs : x ∈ seen := by
    induction visit with
    | root mem => exact List.contains_iff_mem.mp (List.all_eq_true.mp start _ mem)
    | @child a b s _ edge mem ih =>
      have yes := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all a ih)).2
      rw [edge,Option.any_some] at yes
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 _ mem)
  exact ⟨occurs,List.all_eq_true.mp all x occurs⟩

theorem omitted {x} (visit : Reach h t roots x) (miss : x ∉ seen) (maxBytes : Nat) :
    check h t maxBytes roots seen = false :=
  Bool.eq_false_iff.mpr fun pass => miss (recorded pass visit).1

theorem actual {r : Region} (ok : fits h limit r) :
    r.used ≤ r.size ∧ r.base.offset + r.size ≤ limit ∧ 0 < r.align ∧ r.align ∣ r.base.offset ∧
    ∃ v, h.shared.objects.lookup (origin r.base) = some v ∧ r.base.offset+r.size ≤ v.bits.length := by
  obtain ⟨range,read⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨used,bound,pos,aligned⟩ := of_decide_eq_true range
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp read
  obtain ⟨v,hit,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at guarded
  exact ⟨used,bound,pos,aligned,v,hit,guarded.1⟩

theorem covers (ok : check h t limit roots seen) {x} (visit : Reach h t roots x) :
    ∃ i s, t.lookup x.2 = some i ∧ edges h t x = some s ∧ fits h limit (full x.1 i.size) ∧
      ∀ link ∈ s.links, fits h limit link.2 := by
  have yes := (recorded ok visit).2
  unfold checkedAt at yes
  cases a : t.lookup x.2 <;> cases b : edges h t x <;> simp [a,b] at yes
  exact ⟨_,_,rfl,rfl,yes.1,fun l mem => yes.2.2 l.1 l.2 mem⟩

-- Membership gives physical presence. It cannot refresh a saved epoch.
theorem edge_read (ok : check h t limit roots seen) {x s loc region}
    (visit : Reach h t roots x) (scan : edges h t x = some s)
    (edge : (loc,region) ∈ s.links) {a : AccessPath}
    (base : a.allocation.base = region.base) (width : a.allocation.size ≤ region.used) :
    Fits h a ∧ (a.read h 0 a.allocation.size ↔ a.current h) ∧
    ∀ split, permitsBranch [observe h a] (observe h a).key split ↔ a.current h := by
  obtain ⟨_,s',_,made,_,links⟩ := covers ok visit
  cases made.symm.trans scan
  obtain ⟨used,_,_,_,v,lookup,span⟩ := actual (links (loc,region) edge)
  change region.used ≤ region.size at used
  change region.base.offset + region.size ≤ v.bits.length at span
  have present : a.allocation.present h.shared := ⟨v,by rw [base];exact lookup,by rw [base]; omega⟩
  refine ⟨present_fit present,⟨fun read => read.1,fun cur => ⟨cur,
    Own.Source.physical_read (a := a) present (by simp)⟩⟩,?_⟩
  intro split
  exact ⟨fun ⟨_,pass⟩ => (required (e := observe h a) (List.mem_singleton_self _) pass).1,
    fun cur => (active_read (a := a) (h := h) ⟨cur,present⟩ split).1⟩

-- An actual raw-object traversal is one source of finite certificates.
-- An incomplete traversal, unsupported layout or missing branch is open.
def audited (h : Heap) (t : Table) (limit fuel : Nat) (x : Node) : Option (List Node) := do
  let initial ← beginAt t x.2 x.1
  let .ok result ← visit (step h t) fuel initial | none
  guard (check h t limit [x] result.seen)
  return result.seen

theorem traversal {fuel x} (pass : audited h t limit fuel x = some seen) :
    check h t limit [x] seen ∧ ∀ y, Reach h t [x] y → y ∈ seen := by
  unfold audited at pass
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨out,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases out with
  | error => contradiction
  | ok s =>
    obtain ⟨_,yes,final⟩ := Option.bind_eq_some_iff.mp done
    cases final
    have ok : check h t limit [x] s.seen := by simpa [guard] using yes
    exact ⟨ok,fun _ path => (recorded ok path).1⟩

end Practical.Storage.Aliases
