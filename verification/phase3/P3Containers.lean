import P3ContractCheck
import P3Authority

/- Effects promised by a destination or row contract. The destination
   here is a resolved lvalue, projected to its sequence of owners. No
   allocation of a replacement row is allowed to simulate a transfer. -/
namespace Production.Standard.Contracts.Containers
open PartC Authority
set_option autoImplicit false

-- Parse the component-bearing parameters of the flat integer interface.
-- Ordinary scalars stay in the signature but have no ownership clause.
def field (nodes : List Calls.Node) : Option (String × Option Component) := do
  let name::colon::ty := nodes | none
  guard (name.id && colon.text == ":")
  let kind ← match ty.map Calls.Node.text with
    | ["int"] | ["bool"] => some none
    | ["[","int"] => some (some Shape.flat)
    | ["[","[","int"] => some (some Shape.rows)
    | ["^","[","int"] => some (some Shape.emptySlot)
    | ["^","[","[","int"] => some (some Shape.list)
    | _ => none
  let dims := (ty.filter (·.text == "[")).map fun n => n.body.map Calls.Node.text
  if kind == some .list then
    guard (dims == [["dynamic"],[]])
  else guard (dims.all List.isEmpty)
  return (name.text,kind.map (fun k => ⟨name.text,name.site,k⟩))

-- This selects a signature. It does not claim that a matching body
-- fulfills that signature, or that a caller supplies the right owners.
def signature (d : Packages.Decl) : Option Summary := do
  let some c := d.clauses | none
  let proc::params::after := d.rhs | none
  guard (proc.text == "proc" && params.text == "(")
  guard (after.map Calls.Node.text == if d.outcome.isSome then ["->","bool","{"] else ["{"])
  let named ← (Calls.arguments params.body).mapM field
  guard ((named.map Prod.fst).Nodup && d.outcome.all fun name => !(named.map Prod.fst).contains name)
  resolve ⟨named.filterMap Prod.snd,[],d.outcome⟩ c.terms

-- A handoff changes the logical permission, not the object or its
-- generation. Tickets strictly increase on the same allocation.
abbrev reissue := Flow.reissue
abbrev successor := Flow.successor

structure Destination where
  path : Component
  items : List Window
  limit : Option Nat
  deriving DecidableEq

def Destination.room (dst : Destination) : Prop :=
  match dst.path.shape with
  | .emptySlot => dst.items = [] ∧ dst.limit = some 1
  | .list => ∀ cap, dst.limit = some cap → dst.items.length < cap
  | _ => False

-- Both outcomes require a live, independent, whole input. On failure
-- the destination can be full. This models the logical row insertion,
-- not allocator internals or relocation of the outer list's buffer.
inductive Insert (d : Demand) (answer : Bool) (h : Heap) (w : Window) (dst : Destination) :
    Heap → Destination → Prop
  | kept (take : d.clause.kind = .take) (target : d.destination = some dst.path)
      (whole : CanEnd h w) (inactive : d.active answer = false)
      (separate : ∀ row ∈ dst.items, ¬ sameAllocation row.base w.base) :
      Insert d answer h w dst h dst
  | moved (take : d.clause.kind = .take) (target : d.destination = some dst.path)
      (whole : CanEnd h w) (active : d.active answer = true)
      (space : dst.room) (ticket : Nat) (owned : w.owner = some ticket)
      (separate : ∀ row ∈ dst.items, ¬ sameAllocation row.base w.base) :
      Insert d answer h w dst (reissue h w.base ticket)
        {dst with items := dst.items ++ [successor w ticket]}

-- These outcomes are realizable, even without first assuming a
-- successful execution of an annotated procedure.
theorem possible {d : Demand} {h w} {dst : Destination}
    (take : d.clause.kind = .take) (target : d.destination = some dst.path)
    (whole : CanEnd h w) (b : Bool) (room : d.active b → dst.room)
    (separate : ∀ row ∈ dst.items, ¬ sameAllocation row.base w.base) :
    ∃ k after, Insert d b h w dst k after := by
  cases hb : d.active b with
  | false => exact ⟨_,_,.kept take target whole hb separate⟩
  | true =>
    obtain ⟨ticket,owned,_⟩ := whole.1.2.2.1
    exact ⟨_,_,.moved take target whole hb (room hb) ticket owned separate⟩

theorem retained {d b h w dst k after} (done : Insert d b h w dst k after)
    (off : d.active b = false) :
    h = k ∧ dst = after ∧ w.owns k.shared := by
  cases done with
  | kept _ _ ready => exact ⟨rfl,rfl,ready.1⟩
  | moved _ _ _ on => simp [on] at off

theorem relayed {d b h w dst k after} (done : Insert d b h w dst k after)
    (on : d.active b = true) :
    dst.room ∧ k.shared.objects = h.shared.objects ∧ ¬ w.owns k.shared ∧
    ∃ row, after.items = dst.items ++ [row] ∧ row.base = w.base ∧ row.owns k.shared := by
  cases done with
  | kept _ _ _ off => simp [on] at off
  | moved _ _ ready _ space ticket owned =>
    refine ⟨space,rfl,?_,successor w ticket,rfl,rfl,ready.1.1,ready.1.2.1,?_,ready.1.2.2.2⟩
    · rintro ⟨_,_,⟨n,was,now⟩,_⟩
      simp [owned] at was
      simp [reissue,Flow.reissue,← was] at now
    · exact ⟨ticket+1,rfl,by simp [reissue,successor,Flow.reissue,Flow.successor]⟩

-- The list is in cleanup order. A successful drain supplies a
-- permutation of the entry rows. Each deletion uses the current heap.
inductive Releases : Heap → List Window → Heap → Prop
  | nil (h) : Releases h [] h
  | next {h w ws k} (ready : CanEnd h w) (rest : Releases (retire h w.base) ws k) :
      Releases h (w::ws) k

theorem remaining {h rows k} (steps : Releases h rows k) (r : Ref) :
    live k.shared r ↔ live h.shared r ∧ ∀ row ∈ rows, ¬ sameAllocation row.base r := by
  induction steps with
  | nil => simp
  | @next h w ws k ready tail ih =>
    rw [ih, retire, releasedViews]
    simp [and_assoc]

theorem independent {h rows k} (steps : Releases h rows k) :
    (∀ row ∈ rows, live h.shared row.base) ∧
    rows.Pairwise (fun a b => ¬ sameAllocation a.base b.base) := by
  induction steps with
  | nil => simp
  | @next h w ws k ready rest ih =>
    have alive := ih.1
    simp only [retire, releasedViews] at alive
    exact ⟨List.forall_mem_cons.mpr ⟨ownerLive ready,fun v hv => (alive v hv).1⟩,
      List.pairwise_cons.mpr ⟨fun v hv => (alive v hv).2,ih.2⟩⟩

def Drain (d : Demand) (h : Heap) (outer : Window) (rows : List Window) (k : Heap) :=
  d.clause.kind = .drain ∧ d.input.shape = .rows ∧ CanEnd h outer ∧
  (∀ row ∈ rows, ¬sameAllocation row.base outer.base) ∧
  ∃ order, rows.Perm order ∧ Releases h order k

theorem outsideLookup {α : Type} {xs : List (Ref × α)} {key removed : Ref} {v : α}
    (hit : xs.lookup key = some v) (other : ¬sameAllocation key removed) :
    (xs.filter (fun pair => !decide (sameAllocation pair.1 removed))).lookup key = some v := by
  obtain ⟨left,right,rfl,first⟩ := List.lookup_eq_some_iff.mp hit
  rw [List.filter_append,List.filter_cons_of_pos (by simp [other])]
  exact List.lookup_eq_some_iff.mpr ⟨_,_,rfl,fun p m => first p (List.mem_filter.mp m).1⟩

theorem unaffected {h rows k} (steps : Releases h rows k) (outer : Window)
    (ready : CanEnd h outer) (distinct : ∀ v ∈ rows, ¬sameAllocation v.base outer.base) :
    CanEnd k outer := by
  induction steps with
  | nil => exact ready
  | @next h w ws k readyRow rest ih =>
    apply ih _ (fun v m => distinct v (List.mem_cons_of_mem _ m))
    have apart : ¬sameAllocation outer.base w.base := fun eq =>
      distinct w List.mem_cons_self ⟨eq.1.symm,eq.2.symm⟩
    obtain ⟨⟨zero,write,⟨t,owned,bound⟩,⟨obj,entry,size⟩⟩,loans⟩ := ready
    exact ⟨⟨zero,write,⟨t,owned,outsideLookup bound apart⟩,
      ⟨obj,outsideLookup entry apart,size⟩⟩,loans⟩

theorem canReleaseOuter {d h outer rows k} (done : Drain d h outer rows k) :
    CanEnd k outer := by
  obtain ⟨_,_,ready,separate,order,perm,execution⟩ := done
  exact unaffected execution outer ready fun v m => separate v (perm.mem_iff.mpr m)

theorem drained {d h outer rows k} (done : Drain d h outer rows k) :
    live k.shared outer.base ∧
    ∀ row ∈ rows, ∀ r, sameAllocation row.base r → ¬live k.shared r := by
  obtain ⟨_,_,ready,separate,order,perm,execution⟩ := done
  refine ⟨(remaining execution _).mpr ⟨ownerLive ready,fun row m =>
    separate row (perm.mem_iff.mpr m)⟩,?_⟩
  intro row m r same still
  exact ((remaining execution r).mp still).2 row (perm.mem_iff.mp m) same

-- Any independently held rows can actually be released, in any
-- specified order. The argument never assumes released rows stay live.
theorem canDrain {h : Heap} {rows : List Window}
    (ready : ∀ w ∈ rows, CanEnd h w)
    (apart : rows.Pairwise (fun a b => ¬ sameAllocation a.base b.base)) :
    ∃ k, Releases h rows k := by
  induction rows generalizing h with
  | nil => exact ⟨h,.nil h⟩
  | cons w ws ih =>
    have first := ready w List.mem_cons_self
    obtain ⟨separate,tail⟩ := List.pairwise_cons.mp apart
    have once : Releases h [w] (retire h w.base) := .next first (.nil _)
    have nextReady : ∀ row ∈ ws, CanEnd (retire h w.base) row := by
      intro row m
      apply unaffected once row (ready row (List.mem_cons_of_mem _ m))
      simpa using separate row m
    obtain ⟨k,done⟩ := ih nextReady tail
    exact ⟨k,.next first done⟩

-- A consume of a table differs from a drain in exactly one release.
-- On the inactive branch the caller still holds the original table.
inductive Consume (d : Demand) (answer : Bool) (h : Heap) (outer : Window)
    (rows : List Window) : Heap → Prop
  | kept (consume : d.clause.kind = .consume) (table : d.input.shape = .rows)
      (inactive : d.active answer = false) (own : CanEnd h outer)
      (ready : ∀ row ∈ rows, CanEnd h row)
      (separate : (outer::rows).Pairwise (fun a b => ¬sameAllocation a.base b.base)) :
      Consume d answer h outer rows h
  | finished {k} (consume : d.clause.kind = .consume) (table : d.input.shape = .rows)
      (active : d.active answer = true)
      (before : Drain {d with clause := {d.clause with kind := .drain, test := none}}
        h outer rows k) : Consume d answer h outer rows (retire k outer.base)

theorem consumed {d b h outer rows k} (done : Consume d b h outer rows k)
    (on : d.active b = true) (w : Window) (held : w ∈ outer::rows)
    (r) (same : sameAllocation w.base r) : ¬ live k.shared r := by
  cases done with
  | kept _ _ off => simp [off] at on
  | finished _ _ _ before =>
    intro still
    obtain ⟨earlier,other⟩ := (releasedViews ..).mp still
    rcases List.mem_cons.mp held with eq|member
    · subst w; exact other same
    · exact (drained before).2 w member r same earlier

end Production.Standard.Contracts.Containers
