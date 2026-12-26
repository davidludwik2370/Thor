import P3GraphReserve

/- Connect the generational relocation table to the exact cell list fed
   to the stores. Paths read pointer provenance at byte offsets. A missing
   edge stays missing. Full offsets, rather than object ids, decide aliasing. -/
namespace Production.Standard.Graph
open PartC
set_option autoImplicit false

variable {m : Moved} {lo hi : Nat} {h : Heap} {size : Nat} {root : Ref} {cs : Cells}

structure Closed (cs : Cells) (m : Moved) : Prop where
  base : ∀ r ∈ keys cs, origin r = r
  links : ∀ entry ∈ cs, ∀ c ∈ children entry.2, c ∈ keys cs
  domain : ∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs

theorem close {f : Frame} (base : origin root = root) (ok : Border h f.size root ⟨[],cs⟩)
    (covered : ∀ r, r ∈ m.map Prod.fst ↔ r ∈ keys cs) : Closed cs m := by
  refine ⟨fun r mem => normal h f root base ((exactReach ok _).mp mem),?_,covered⟩
  rintro ⟨r,v⟩ mem c edge
  exact (ok.linked r v mem c edge).resolve_left (by simp)

def moved (m : Moved) (r : Ref) := (relocate m r).getD r
def rewriteValue (m : Moved) (v : Value) : Value :=
  {v with references := v.references.map fun e => (e.1,moved m e.2)}
def rewriteCells (m : Moved) (cs : Cells) : Cells :=
  cs.map fun e => (moved m e.1,rewriteValue m e.2)

theorem Closed.move (ok : Closed cs m) {r} (inside : origin r ∈ keys cs) :
    relocate m r = some (moved m r) := by
  obtain ⟨entry,mem,eq⟩ := List.mem_map.mp ((ok.domain _).mpr inside)
  have hit : (m.lookup (origin r)).isSome := List.lookup_isSome_iff.mpr
    ⟨entry,mem,beq_iff_eq.mpr eq.symm⟩
  obtain ⟨a,got⟩ := Option.isSome_iff_exists.mp hit
  simp [moved,relocate,got]

theorem Closed.member (ok : Closed cs m) {r} (inside : r ∈ keys cs) :
    relocate m r = some (moved m r) := ok.move (by rwa [ok.base r inside])

private theorem mapAll {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (yes : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,yes x List.mem_cons_self,ih (fun y m => yes y (List.mem_cons_of_mem x m))]
    rfl

theorem Closed.edge (ok : Closed cs m) {r v} (has : (r,v) ∈ cs)
    {off dest} (pointerAt : (off,dest) ∈ v.references) :
    origin dest ∈ keys cs :=
  ok.links (r,v) has (origin dest) (List.mem_map_of_mem (f := origin)
    (List.mem_map_of_mem (f := Prod.snd) pointerAt))

theorem Closed.materialized (ok : Closed cs m) :
    rebuild m cs = some (rewriteCells m cs) := by
  apply mapAll
  rintro ⟨r,v⟩ mem
  have eq : patch m v = some (rewriteValue m v) := by
    have all := mapAll v.references
      (fun (i,q) => do return (i,← relocate m q)) (fun e => (e.1,moved m e.2)) (by
        rintro ⟨i,q⟩ member
        simp [ok.move (ok.edge mem member)])
    unfold patch
    rw [all]
    rfl
  have yes := ok.member (List.mem_map_of_mem (f := Prod.fst) mem)
  change relocate m r = _ at yes
  simp only [yes,eq]; rfl

private theorem looked {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (f : α → α) (g : β → β)
    (same : ∀ p ∈ xs, f k = f p.1 ↔ k = p.1) :
    (xs.map fun e => (f e.1,g e.2)).lookup (f k) = (xs.lookup k).map g := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    have test : (f k == f p.1) = (k == p.1) := by
      apply Bool.eq_iff_iff.mpr
      simp [same p List.mem_cons_self]
    simp only [List.map_cons,List.lookup,test]
    cases k == p.1 with
    | true => rfl
    | false => exact ih (fun q mem => same _ (List.mem_cons_of_mem _ mem))

def hop (cs : Cells) (r : Ref) (i : Nat) : Option Ref := do
  let v ← cs.lookup (origin r)
  v.references.lookup (r.offset+i)

def path (cs : Cells) (r : Ref) : List Nat → Option Ref
  | [] => some r
  | i::is => (hop cs r i).bind fun x => path cs x is

theorem remapped {r} (ok : Closed cs m) (sep : Separate m lo hi)
    (mem : origin r ∈ keys cs) (i) :
    hop (rewriteCells m cs) (moved m r) i = (hop cs r i).map (moved m) := by
  have addresses : origin (moved m r) = moved m (origin r) ∧ (moved m r).offset = r.offset := by
    have yes := ok.move mem
    obtain ⟨dest,got,same⟩ := Option.bind_eq_some_iff.mp yes
    have base := ok.member mem
    simp [relocate,show origin (origin r) = origin r from rfl,got] at base
    change some _ = some _ at same
    rw [← Option.some.inj same,← base]
    exact ⟨rfl,rfl⟩
  have table := looked cs (origin r) (moved m) (rewriteValue m)
    (fun _ there => sep.alias (ok.member mem) (ok.member (List.mem_map_of_mem there)))
  unfold hop rewriteCells
  rw [addresses.1,addresses.2,table]
  cases cs.lookup (origin r) with
  | none => rfl
  | some v => exact looked v.references (r.offset+i) id (moved m) (by simp)

theorem recorded {xs : List (Nat × Ref)} {i : Nat} {r : Ref} (hit : xs.lookup i = some r) :
    (i,r) ∈ xs := by
  obtain ⟨l,tail,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

theorem follows (ok : Closed cs m) {r : Ref} {is : List Nat} {endRef}
    (mem : origin r ∈ keys cs) (hit : path cs r is = some endRef) :
    origin endRef ∈ keys cs := by
  induction is generalizing r with
  | nil => cases hit; exact mem
  | cons i is ih =>
    obtain ⟨x,edge,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨v,atCell,ptr⟩ := Option.bind_eq_some_iff.mp edge
    exact ih (ok.edge (visible atCell) (recorded ptr)) next

theorem topology (ok : Closed cs m) (sep : Separate m lo hi)
    {r : Ref} (mem : origin r ∈ keys cs) (is : List Nat) :
    path (rewriteCells m cs) (moved m r) is = (path cs r is).map (moved m) := by
  induction is generalizing r with
  | nil => rfl
  | cons i is ih =>
    rw [path,remapped ok sep mem,path]
    cases edge : hop cs r i with
    | none => rfl
    | some x =>
      obtain ⟨v,atCell,ptr⟩ := Option.bind_eq_some_iff.mp edge
      exact ih (ok.edge (visible atCell) (recorded ptr))

theorem sharing (ok : Closed cs m) (sep : Separate m lo hi)
    {r a b : Ref} (mem : origin r ∈ keys cs) {left right}
    (x : path cs r left = some a) (y : path cs r right = some b) :
    path (rewriteCells m cs) (moved m r) left =
      path (rewriteCells m cs) (moved m r) right ↔ a = b := by
  rw [topology ok sep mem,topology ok sep mem,x,y,Option.map_some,Option.map_some,Option.some.injEq]
  exact sep.alias (ok.move (follows ok mem x)) (ok.move (follows ok mem y))

end Production.Standard.Graph
