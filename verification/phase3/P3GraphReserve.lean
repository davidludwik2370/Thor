import P3GraphWalk

/- Entry keys are source allocation bases. Every reservation extends the
   map with the generation actually issued by the shared heap. No arithmetic
   relation between the generations of source and target is presumed. -/
namespace Production.Standard.Graph
open PartC Blocks
set_option autoImplicit false

structure Separate (m : Moved) (lo hi : Nat) : Prop where
  range : ∀ entry ∈ m, lo ≤ entry.2.generation ∧ entry.2.generation < hi ∧ entry.2.offset = 0
  reverse : ∀ x ∈ m, ∀ y ∈ m, x.2.generation = y.2.generation → x.1 = y.1

variable {m : Moved} {lo hi : Nat} {r a b u v : Ref}

theorem Separate.more (ok : Separate m lo hi) (old slot) (h : lo ≤ hi) :
    Separate ((old,⟨slot,hi,0⟩)::m) lo (hi+1) := by
  constructor
  · intro p inside
    rcases List.mem_cons.mp inside with rfl | past
    · exact ⟨h,Nat.lt_succ_self _,rfl⟩
    · obtain ⟨low,high,off⟩ := ok.range _ past
      exact ⟨low,Nat.lt_succ_of_lt high,off⟩
  · intro x mx y my eq
    rcases List.mem_cons.mp mx with rfl | x1 <;> rcases List.mem_cons.mp my with rfl | y1
    · rfl
    · exact (Nat.ne_of_lt (ok.range _ y1).2.1 eq.symm).elim
    · exact (Nat.ne_of_lt (ok.range _ x1).2.1 eq).elim
    · exact ok.reverse _ x1 _ y1 eq

theorem address (hit : relocate m r = some u) :
    ∃ p, (origin r,p) ∈ m ∧ p.generation = u.generation ∧ u.offset = r.offset := by
  obtain ⟨p,got,same⟩ := Option.bind_eq_some_iff.mp hit
  cases same
  exact ⟨p,visible got,rfl,rfl⟩

theorem Separate.alias (ok : Separate m lo hi)
    (x : relocate m a = some u) (y : relocate m b = some v) :
    u = v ↔ a = b := by
  constructor
  · rintro rfl
    obtain ⟨p,one,pg,po⟩ := address x
    obtain ⟨q,two,qg,qo⟩ := address y
    have eq : origin a = origin b := ok.reverse _ one _ two (pg.trans qg.symm)
    cases a; cases b
    simp only [origin,Ref.mk.injEq] at eq
    grind
  · rintro rfl
    exact Option.some.inj (x.symm.trans y)

theorem Separate.fresh (ok : Separate m lo hi) {h : Heap}
    (watermark : h.next = lo) (initial : Fresh h) (x : relocate m r = some u) :
    ¬live h.shared u := by
  obtain ⟨_,saved,gen,_⟩ := address x
  rintro ⟨obj,was,_,same⟩
  have lower := (ok.range _ saved).1
  have upper := initial obj was
  simp only at lower
  omega

def Reserve (script : Script) (f : Frame) (root : Ref) (dst : Nat) (cs : Cells)
    (h : Heap) (remaining : Cells) (m : Moved) :=
  runAt script h f (.reserve root dst cs remaining m)

theorem allocate (script : Script) (f : Frame) (root : Ref) (dst : Nat) (cs : Cells)
    (remaining : Cells) (h : Heap) (m : Moved) (lo : Nat)
    (ready : lo ≤ h.next) (earlier : Separate m lo h.next) :
    ∃ k m', Steps (Flow.motion (machine script)) (Reserve script f root dst cs h remaining m)
        [] (Reserve script f root dst cs k [] m') ∧
      Separate m' lo k.next ∧ k.next = h.next + remaining.length ∧
      (∀ x, x ∈ m'.map Prod.fst ↔ x ∈ keys remaining ∨ x ∈ m.map Prod.fst) := by
  induction remaining generalizing h m with
  | nil =>
    exact ⟨h,m,.nil _,earlier,rfl,by simp [keys]⟩
  | cons head tail ih =>
    obtain ⟨r,value⟩ := head
    let next := claim h dst dst (node f.size 0)
    let table := (r,next.1.base)::m
    have one : Flow.motion (machine script) (Reserve script f root dst cs h ((r,value)::tail) m)
        (.advance none (Reserve script f root dst cs next.2 tail table)) := by
      let e : Flow.Move (machine script) := ⟨f.site,none,none,
        Reserve script f root dst cs next.2 tail table⟩
      refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
      · change Flow.perform (machine script) h
          (step (f.resume.again (.reserve root dst cs ((r,value)::tail) m))) = _
        rw [issued]; rfl
      · intro a eq; contradiction
    obtain ⟨k,m',run,separate,count,entries⟩ := ih next.2 table
      (Nat.le_succ_of_le ready) (earlier.more r dst ready)
    refine ⟨k,m',.cons one run,separate,?_,?_⟩
    · change k.next = h.next+1+tail.length at count
      rw [count,List.length_cons]; omega
    · intro x
      rw [entries]
      simp only [table,keys,List.map_cons,List.mem_cons]
      grind

theorem reserved (script : Script) (f : Frame) (root : Ref) (dst : Nat) (cs : Cells)
    (h : Heap) :
    ∃ k m, Steps (Flow.motion (machine script)) (Reserve script f root dst cs h cs [])
        [] (Reserve script f root dst cs k [] m) ∧
      Separate m h.next k.next ∧ k.next = h.next + cs.length ∧
      (∀ x, x ∈ m.map Prod.fst ↔ x ∈ keys cs) := by
  obtain ⟨k,m',ran,valid,count,entries⟩ := allocate script f root dst cs cs h [] h.next
    (Nat.le_refl _) ⟨by simp,by simp⟩
  exact ⟨k,m',ran,valid,count,by simpa using entries⟩

end Production.Standard.Graph
