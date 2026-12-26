import P3Graph

/- Reason from the actual pointer fields of each read. The frontier
   may contain repetitions. The saved graph must never contain two
   copies of a cell, even when a back-edge is the next item of work. -/
namespace Production.Standard.Graph
open PartC
set_option autoImplicit false

def image (h : Heap) (size : Nat) (r : Ref) : Option Value := do
  let (block,off) ← readable h (view size r) 0 size
  return bytesAt 8 block off size "record"

def children (v : Value) := (Authority.handles v).map origin
def keys (cs : Cells) := cs.map Prod.fst

variable {h : Heap} {size : Nat} {root x : Ref} {t : Scan} {cs : Cells}

inductive Path (h : Heap) (size : Nat) (root : Ref) : Ref → Prop where
  | here : Path h size root root
  | next {r v c} : Path h size root r → image h size r = some v →
      c ∈ children v → Path h size root c

def Seen (t : Scan) (r : Ref) := r ∈ t.pending ∨ r ∈ keys t.saved

structure Border (h : Heap) (size : Nat) (root : Ref) (t : Scan) : Prop where
  distinct : (keys t.saved).Nodup
  started : Seen t root
  reached : ∀ r, Seen t r → Path h size root r
  captured : ∀ r v, (r,v) ∈ t.saved → image h size r = some v
  linked : ∀ r v, (r,v) ∈ t.saved → ∀ c ∈ children v, Seen t c

theorem first (h size root) : Border h size root ⟨[root],[]⟩ := by
  refine ⟨by simp [keys],.inl List.mem_cons_self,?_,by simp,by simp⟩
  intro r mem
  simp [Seen,keys] at mem
  exact mem.symm ▸ Path.here

theorem found (xs : Cells) (r : Ref) :
    (xs.lookup r).isSome ↔ r ∈ keys xs := by
  simp only [List.lookup_isSome_iff,beq_iff_eq,keys,List.mem_map]
  exact ⟨fun ⟨p,a,b⟩ => ⟨p,a,b.symm⟩,fun ⟨p,a,b⟩ => ⟨p,a,b.symm⟩⟩

theorem Border.skip {rs} (ok : Border h size root ⟨x::rs,cs⟩)
    (hit : (cs.lookup x).isSome) : Border h size root ⟨rs,cs⟩ := by
  have old := (found cs x).mp hit
  have same (r) : Seen ⟨x::rs,cs⟩ r ↔ Seen ⟨rs,cs⟩ r := by
    simp only [Seen,List.mem_cons]
    exact ⟨fun h => by rcases h with (rfl|m)|m; exact .inr old; exact .inl m; exact .inr m,
      fun h => h.imp_left Or.inr⟩
  exact ⟨ok.distinct,(same _).mp ok.started,fun r m => ok.reached r ((same _).mpr m),
    ok.captured,fun r v mem c child => (same c).mp (ok.linked r v mem c child)⟩

theorem Border.load {rs v} (ok : Border h size root ⟨x::rs,cs⟩)
    (miss : cs.lookup x = none) (got : image h size x = some v) :
    Border h size root ((Scan.mk rs cs).remember x v) := by
  have newKey : x ∉ keys cs := by rw [← found,miss]; simp
  have traced := ok.reached x (.inl List.mem_cons_self)
  have eq (r) : Seen ((Scan.mk rs cs).remember x v) r ↔
      r ∈ children v ∨ Seen ⟨x::rs,cs⟩ r := by
    simp only [Seen,Scan.remember,keys,children,List.map_cons,List.mem_append,List.mem_cons]
    grind
  refine ⟨List.nodup_cons.mpr ⟨newKey,ok.distinct⟩,(eq _).mpr (.inr ok.started),?_,?_,?_⟩
  · intro r mem
    rcases (eq _).mp mem with edge | prior
    · exact .next traced got edge
    · exact ok.reached _ prior
  · intro r w mem
    rcases List.mem_cons.mp mem with same | saved
    · cases same; exact got
    · exact ok.captured _ _ saved
  · intro r w mem c edge
    rcases List.mem_cons.mp mem with same | saved
    · cases same; exact (eq _).mpr (.inl edge)
    · exact (eq _).mpr (.inr (ok.linked _ _ saved c edge))

-- This biconditional rules out both forgetting a live edge and
-- traversing unrelated memory while copying or freeing a cycle.
theorem exactReach (ok : Border h size root ⟨[],cs⟩) (r : Ref) :
    r ∈ keys cs ↔ Path h size root r := by
  refine ⟨fun m => ok.reached r (.inr m),?_⟩
  have saved {a} (yes : Seen ⟨[],cs⟩ a) : a ∈ keys cs :=
    yes.resolve_left (by simp)
  intro path
  induction path with
  | here => exact saved ok.started
  | @next a v c _ read edge ih =>
    obtain ⟨⟨name,value⟩,mem,eq⟩ := List.mem_map.mp ih
    change name = a at eq
    subst name
    have same := Option.some.inj ((ok.captured _ _ mem).symm.trans read)
    subst value
    exact saved (ok.linked _ _ mem c edge)

end Production.Standard.Graph
