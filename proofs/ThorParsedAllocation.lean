import ThorParsedHeap

/- One monotonically issued slot for each actual block, across function
   activations and staged reconstructions. Retired slots still count. -/
namespace ThorParsedAllocation
open ThorPermitOwners
open ThorPlaceMemory (Cells)
open ThorParsedHeap (Instr series)
open ThorStageMaterial (build)
open ThorStageSnapshot (Frozen)
open ThorParsedFrame (Frame)
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def Next (s : State) := ∀ i ∈ s.issued, i < s.issued.length

def valid (s : State) := Good s ∧ Next s

theorem initial : valid {} := by simp [valid,Good,State.ids,Next]

def requests (site : Option ThorTyped.Site) : Nat → List Cells → List Instr
  | _,[] => []
  | n,x::xs => .act (.acquire n .bytes x site)::requests site (n+1) xs

def enter (native : Bool) (s : State) (site : Option ThorTyped.Site) (blocks : List Cells) :=
  series native s (requests site s.issued.length blocks)

theorem fresh {s} (ok : valid s) (site blocks) :
    ∃ t, enter false s site blocks = some t ∧ enter true s site blocks = some t ∧
      valid t ∧ t.issued.length = s.issued.length + blocks.length ∧
      ∀ i data, blocks[i]? = some data →
        find t (s.issued.length+i) =
          some ⟨⟨s.issued.length+i,0,.bytes,0,data.length,true⟩,data,site⟩ := by
  have source {s : State} (inv : valid s) (xs : List Cells) :
      ∃ t, enter false s site xs = some t ∧ valid t ∧
        t.issued.length = s.issued.length + xs.length ∧
        (∀ i, i < s.issued.length → find t i = find s i) ∧
        ∀ i data, xs[i]? = some data →
          find t (s.issued.length+i) =
            some ⟨⟨s.issued.length+i,0,.bytes,0,data.length,true⟩,data,site⟩ := by
    induction xs generalizing s with
    | nil => exact ⟨s,rfl,inv,rfl,fun _ _ => rfl,by simp⟩
    | cons x xs ih =>
      let mid : State := ⟨s.issued.length::s.issued,
        ⟨⟨s.issued.length,0,.bytes,0,x.length,true⟩,x,site⟩::s.live⟩
      have stepOk : step s (.acquire s.issued.length .bytes x site) = some mid := by
        have no : s.issued.length ∉ s.issued := fun h => Nat.lt_irrefl _ (inv.2 _ h)
        simp [step,no,mid]
      have bounds : Next mid := by
        intro i mem
        change i < s.issued.length+1
        rcases List.mem_cons.mp mem with rfl|old
        · omega
        · exact Nat.lt_succ_of_lt (inv.2 i old)
      obtain ⟨t,h,v,len,keep,newSlots⟩ := ih ⟨preservation inv.1 stepOk,bounds⟩
      have advance : mid.issued.length = s.issued.length+1 := rfl
      refine ⟨t,Option.bind_eq_some_iff.mpr ⟨mid,stepOk,h⟩,v,by simp; omega,?_,?_⟩
      · intro i lt
        rw [keep i (by omega)]
        simp [mid,find,Nat.ne_of_gt lt]
      · intro i data atIdx
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at atIdx
          subst data
          rw [keep _ (by omega)]
          simp [find,mid]
        | succ i =>
          have slot := newSlots i data atIdx
          rw [advance,Nat.add_right_comm] at slot
          exact slot
  obtain ⟨t,h,v,len,_,found⟩ := source ok blocks
  exact ⟨t,h,(ThorParsedHeap.sequence ok.1 h).1,v,len,found⟩

def material (native : Bool) (s : State) (v : Frozen) : Option (Cells × State) := do
  guard v.valid
  let body := build v.shape v.data s.issued.length
  let t ← enter native s none body.blocks
  return (body.result,t)

def memory (s : State) : ThorStageSnapshot.Heap :=
  fun i => (find s i).map Block.data

theorem backing {s v} (ok : valid s) (fits : Frozen.valid v) :
    ∃ data t, material false s v = some (data,t) ∧ material true s v = some (data,t) ∧
      valid t ∧ t.issued.length = s.issued.length + ThorStageSnapshot.count v.shape ∧
      ∀ i row, (build v.shape v.data s.issued.length).blocks[i]? = some row →
        memory t (s.issued.length+i) = some row ∧ (s.issued.length+i) ∉ s.issued := by
  obtain ⟨t,a,b,inv,len,newSlots⟩ := fresh ok none (build v.shape v.data s.issued.length).blocks
  refine ⟨(build v.shape v.data s.issued.length).result,t,by simp [material,guard,fits,a],by simp [material,guard,fits,b],inv,
    by simpa only [ThorStageMaterial.blocks] using len,?_⟩
  intro i row slot
  exact ⟨by simp [memory,newSlots _ _ slot],fun mem => by have := ok.2 _ mem; omega⟩

-- Frames split the named parameter/result area and return snapshot.
-- Unnamed outputs reserve space even when no local name refers to them.
def invoke (native : Bool) (s : State) (f : Frame) (args : Cells) : Option State := do
  guard (args.length == f.2.2.1.1.cells)
  enter native s none [args,List.replicate f.2.2.2.1.cells 0]

theorem entered {s f args} (ok : valid s) (len : List.length args = (f : Frame).2.2.1.1.cells) :
    ∃ t, invoke false s f args = some t ∧ invoke true s f args = some t ∧ valid t ∧
      memory t s.issued.length = some args ∧
      memory t (s.issued.length+1) = some (List.replicate f.2.2.2.1.cells 0) := by
  obtain ⟨t,a,b,inv,_,rows⟩ := fresh ok none [args,List.replicate f.2.2.2.1.cells 0]
  exact ⟨t,by simp [invoke,guard,len,a],by simp [invoke,guard,len,b],inv,
    by exact congrArg (Option.map Block.data) (rows 0 args rfl),
    by exact congrArg (Option.map Block.data) (rows 1 (List.replicate f.2.2.2.1.cells 0) rfl)⟩
end ThorParsedAllocation
