import ThorStageSnapshot

/- Each execution instantiates a frozen value in the caller's heap.
   Tables contain initialized cells only. Capacity is part of the typed
   descriptor, not permission to inspect an uninitialized suffix. -/
namespace ThorStageMaterial
open ThorStageSnapshot
open ThorPlaceMemory (Cells)
set_option maxHeartbeats 3200000

structure Made where
  result : Cells
  blocks : List Cells
  deriving DecidableEq

def build : Shape → Cells → Nat → Made
  | .raw _,xs,_ => ⟨ThorPayload.initialized xs,[]⟩
  | .pair a b,xs,i =>
    let x := build a (xs.take (size a)) i
    let y := build b (xs.drop (size a)) (i+x.blocks.length)
    ⟨x.result ++ y.result,x.blocks ++ y.blocks⟩
  | .ref m t,xs,i =>
    if m.nil then ⟨m.header (-1) 0 true,[]⟩
    else
      let y := build t xs (i+1)
      ⟨m.header i 0 true,y.result::y.blocks⟩

def table (pool : List Cells) : Heap := fun i => pool[i]?

theorem blocks (t xs i) : (build t xs i).blocks.length = count t := by
  induction t generalizing xs i with
  | raw => rfl
  | pair a b ha hb => simp [build,count,ha,hb]
  | ref m t ih => cases h : m.nil <;> simp [build,count,h,ih,Nat.add_comm]

theorem extent (t xs i) (h : List.length xs = size t) :
    (build t xs i).result.length = width t := by
  induction t generalizing xs i with
  | raw => simpa [build,ThorPayload.filled,width,size] using h
  | pair a b ha hb =>
    simp only [build,List.length_append,width]
    rw [ha _ _ (by simp [h,size]),hb _ _ (by simp [h,size])]
  | ref m t ih => cases h : m.nil <;> simp [build,h,Meta.header,width] <;> omega

theorem get (pre post : List Cells) (m : Meta) (xs : Cells)
    (live : m.nil = false) (n : xs.length = m.len*m.stride) :
    view (table (pre ++ xs::post)) m (m.header pre.length 0 true) = some xs := by
  simp [view,Meta.header,guard,live,table,← n]

theorem restore (t xs) (ok : well t) (n : List.length xs = size t) (pre post : List Cells) :
    let v := build t xs pre.length
    capture (table (pre ++ (v.blocks ++ post))) t v.result = some xs := by
  induction t generalizing xs pre post with
  | raw k => simp [build,capture,ThorPayload.filled,n,size]
  | pair a b ha hb =>
    simp only [well,Bool.and_eq_true] at ok
    let x := build a (xs.take (size a)) pre.length
    let y := build b (xs.drop (size a)) (pre.length+x.blocks.length)
    have na : (xs.take (size a)).length = size a := by simp [n,size]
    have nb : (xs.drop (size a)).length = size b := by simp [n,size]
    have l := ha _ ok.1 na pre (y.blocks ++ post)
    have r := hb _ ok.2 nb (pre ++ x.blocks) post
    have span : x.result.length = width a := extent a _ _ na
    change capture (table (pre ++ ((x.blocks ++ y.blocks) ++ post))) (.pair a b)
      (x.result ++ y.result) = some xs
    have cut : (x.result ++ y.result).take (width a) = x.result := by rw [← span]; simp
    have skip : (x.result ++ y.result).drop (width a) = y.result := by rw [← span]; simp
    simp only [List.length_append,List.append_assoc] at r
    simp only [capture,cut,skip,List.append_assoc]
    change capture (table (pre ++ (x.blocks ++ (y.blocks ++ post)))) a x.result = _ at l
    change capture (table (pre ++ (x.blocks ++ (y.blocks ++ post)))) b y.result = _ at r
    simp [l,r]
  | ref m t ih =>
    simp only [well,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at ok
    cases nil : m.nil with
    | true =>
      have eq : t = .raw 0 := by grind
      subst t
      simp [size] at n
      subst xs
      simp [build,nil,capture,view,Meta.header,guard]
    | false =>
      let v := build t xs (pre.length+1)
      have left : v.result.length = m.len*m.stride := (extent t xs (pre.length+1) n).trans ok.1.1.1.2
      have r := ih xs ok.1.1.2 n (pre ++ [v.result]) post
      simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at r
      simp only [build,nil,Bool.false_eq_true,ite_false,List.cons_append,capture]
      rw [get _ _ _ _ nil left]
      exact r


def allocate (v : Frozen) (pool : List Cells) :=
  let x := build v.shape v.data pool.length
  (x.result,pool ++ x.blocks)

def issued (v : Frozen) (pool : List Cells) :=
  List.range' pool.length (build v.shape v.data pool.length).blocks.length

theorem fresh (v : Frozen) (pre post : List Cells) (ok : v.valid) :
    capture (table ((allocate v pre).2 ++ post)) v.shape (allocate v pre).1 = some v.data ∧
    (allocate v pre).2.length = pre.length + count v.shape ∧
    (∀ i ∈ issued v pre, pre.length ≤ i ∧ i < (allocate v pre).2.length) ∧
    ∀ j, j < pre.length → table ((allocate v pre).2 ++ post) j = table pre j := by
  have h : well v.shape ∧ v.data.length = size v.shape := by simpa [Frozen.valid] using ok
  refine ⟨?_,by simp [allocate,blocks],?_,?_⟩
  · simpa [allocate,List.append_assoc] using restore v.shape v.data h.1 h.2 pre post
  · simp only [issued,List.mem_range',allocate,List.length_append]
    rintro i ⟨j,lt,rfl⟩
    omega
  · intro j hj
    simp [table,allocate,List.getElem?_append_left hj,List.append_assoc]

theorem independent (v w : Frozen) (pre) :
    let next := (allocate v pre).2
    (issued v pre ++ issued w next).Nodup := by
  simp only [issued,allocate,blocks,List.length_append]
  have join := List.range'_append (s := pre.length) (m := count v.shape) (n := count w.shape) (step := 1)
  rw [Nat.one_mul] at join
  rw [join]
  exact List.nodup_range' 1 (by decide)

theorem survives {i j : Nat} (v w : Frozen) (pre)
    (a : i ∈ issued v pre) (b : j ∈ issued w (allocate v pre).2) :
    ∀ h : Heap, (fun r => if r = i then none else h r) j = h j := by
  simp only [issued,List.mem_range',allocate,List.length_append] at a b
  have ne : j ≠ i := by omega
  simp [ne]

-- The runtime representation contains no heap for static literals.
-- Replaying a constructor runs it again, against the current allocator.
inductive Output where
  | literal (v : Frozen)
  | constructor (v : Frozen)
  deriving DecidableEq

def emit (constant : Bool) (v : Frozen) : Option Output :=
  if !v.valid then none
  else if constant then if static v.shape then some (.literal v) else none
  else if count v.shape == 0 then some (.literal v) else some (.constructor v)

def execute (pre : List Cells) : Output → Option Frozen × List Cells
  | .literal v => (some v,pre)
  | .constructor v =>
    let (buf,pool) := allocate v pre
    ((capture (table pool) v.shape buf).map (fun xs => {v with data := xs}),pool)

theorem materialized {constant v out} (ok : emit constant v = some out) (pre) :
    (execute pre out).1 = some v ∧
    (execute pre out).2.length = pre.length + (if constant then 0 else count v.shape) := by
  cases h : v.valid with
  | false => simp [emit,h] at ok
  | true =>
    have f := fresh v pre [] h
    simp only [List.append_nil] at f
    cases c : constant
    · by_cases z : count v.shape = 0
      · simp [emit,h,c,z] at ok; subst out; simp [execute,z]
      · simp [emit,h,c,z] at ok; subst out; simp [execute,f.1,f.2.1]
    · cases t : static v.shape <;> simp [emit,h,c,t] at ok
      subst out
      simp [execute]

theorem constant (v : Frozen) : emit true v = some (.literal v) ↔ v.valid ∧ static v.shape := by
  cases h : v.valid <;> cases t : static v.shape <;> simp [emit,h,t]

end ThorStageMaterial
