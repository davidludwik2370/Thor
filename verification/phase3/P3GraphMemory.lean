import P3GraphTopology

/- Execute the remaining stores or frees from the issued work items.
   Final claims include the heap transition, not just a comparison of
   returned values. No read is needed after the first release. -/
namespace Production.Standard.Graph
open PartC Blocks
set_option autoImplicit false

def releaseCells (h : Heap) (cs : Cells) : Heap :=
  {h with shared := (keys cs).foldl release h.shared}

def storeCell (size : Nat) (h : Heap) (cell : Ref × Value) :=
  (writeWindow 8 h (view size cell.1) 0 cell.2).getD h

variable (s : Script) (f : Frame)

def Fails (start : Flow.Config (machine s)) :=
  ∃ q, Steps (Flow.motion (machine s)) start [] q ∧ Flow.Fault (machine s) q

variable {s} in
theorem Fails.before {x y : Flow.Config (machine s)}
    (failure : Fails s y) (reached : Steps (Flow.motion (machine s)) x [] y) : Fails s x := by
  obtain ⟨q,tail,bad⟩ := failure
  exact ⟨q,stepsTrans reached tail,bad⟩

theorem frees (h : Heap) (cs : Cells) :
    Fails s (runAt s h f (.free cs)) ∨
    Steps (Flow.motion (machine s)) (runAt s h f (.free cs)) []
      (releaseCells h cs,f.rest) := by
  let m := machine s
  induction cs generalizing h with
  | nil =>
    let e : Flow.Move m := ⟨f.site,none,none,h,f.rest⟩
    refine .inr (.cons (out := none) ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩ (.nil _))
    · change Flow.perform m h (step (f.resume.again (.free []))) = _
      rw [issued]; rfl
    · intro a eq; contradiction
  | cons item more ih =>
    obtain ⟨r,v⟩ := item
    let e : Flow.Move m := ⟨f.site,some (.release (owner f.size r)),none,
      runAt s (retire h r) f (.free more)⟩
    have occurs : Flow.Tried m (runAt s h f (.free ((r,v)::more))) e := by
      refine ⟨0,?_⟩
      change Flow.perform m h (step (f.resume.again (.free ((r,v)::more)))) = _
      rw [issued]; rfl
    by_cases yes : Flow.Allowed (runAt s h f (.free ((r,v)::more))) e
    · have edge : Flow.motion m (runAt s h f (.free ((r,v)::more)))
          (.advance none (runAt s (retire h r) f (.free more))) := ⟨e,occurs,yes,rfl,rfl⟩
      rcases ih (retire h r) with fault | rest
      · exact .inl (fault.before (.cons edge (.nil _)))
      · exact .inr (.cons edge rest)
    · exact .inl ⟨_,.nil _,e,occurs,yes⟩

theorem deepfree (h : Heap) (root : Ref) (base : origin root = root) :
    Fails s (scanAt s h f root .dispose ⟨[root],[]⟩) ∨
    ∃ heap, Steps (Flow.motion (machine s)) (scanAt s h f root .dispose ⟨[root],[]⟩) []
        (heap,f.rest) ∧
      ∀ a, live heap.shared a ↔ live h.shared a ∧
        ∀ r, Path h f.size root r → ¬sameAllocation r a := by
  rcases finite s h f root .dispose base with bad | ⟨cells,border,search⟩
  · exact .inl bad
  rcases frees s f h cells with bad | done
  · exact .inl (bad.before search)
  refine .inr ⟨_,stepsTrans search done,fun a => ?_⟩
  change live ((keys cells).foldl release h.shared) a ↔ _
  rw [forwardedOwner]
  simp only [exactReach border]

theorem fill (h : Heap) (root : Ref) (dst : Nat) (cs : Cells) :
    Fails s (runAt s h f (.fill root dst cs)) ∨
    Steps (Flow.motion (machine s)) (runAt s h f (.fill root dst cs)) []
      (cs.foldl (storeCell f.size) h,f.resume.bind dst (some root)) := by
  let m := machine s
  induction cs generalizing h with
  | nil =>
    let e : Flow.Move m := ⟨f.site,none,none,h,f.resume.bind dst (some root)⟩
    refine .inr (.cons (out := none) ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩ (.nil _))
    · change Flow.perform m h (step (f.resume.again (.fill root dst []))) = _
      rw [issued]; rfl
    · intro a eq; contradiction
  | cons item more ih =>
    obtain ⟨r,v⟩ := item
    let next := storeCell f.size h (r,v)
    let e : Flow.Move m := ⟨f.site,some (.write (view f.size r) 0 v.bits.length),none,
        runAt s next f (.fill root dst more)⟩
    have occurs : Flow.Tried m (runAt s h f (.fill root dst ((r,v)::more))) e := by
      refine ⟨0,?_⟩
      change Flow.perform m h (step (f.resume.again (.fill root dst ((r,v)::more)))) = _
      rw [issued]; rfl
    by_cases yes : Flow.Allowed (runAt s h f (.fill root dst ((r,v)::more))) e
    · have edge : Flow.motion m (runAt s h f (.fill root dst ((r,v)::more)))
          (.advance none (runAt s next f (.fill root dst more))) := ⟨e,occurs,yes,rfl,rfl⟩
      rcases ih next with fault | rest
      · exact .inl (fault.before (.cons edge (.nil _)))
      · exact .inr (.cons edge rest)
    · exact .inl ⟨_,.nil _,e,occurs,yes⟩

theorem copy (h : Heap) (root : Ref) (dst : Nat) (base : origin root = root) :
    Fails s (scanAt s h f root (.copy dst) ⟨[root],[]⟩) ∨
    ∃ cs k m, Border h f.size root ⟨[],cs⟩ ∧ Closed cs m ∧ Separate m h.next k.next ∧
      k.next = h.next + cs.length ∧
      Steps (Flow.motion (machine s)) (Reserve s f root dst cs h cs []) []
        (Reserve s f root dst cs k [] m) ∧
      Steps (Flow.motion (machine s)) (scanAt s h f root (.copy dst) ⟨[root],[]⟩) []
        ((rewriteCells m cs).foldl (storeCell f.size) k,f.resume.bind dst (some (moved m root))) := by
  rcases finite s h f root (.copy dst) base with bad | ⟨cs,border,search⟩
  · exact .inl bad
  obtain ⟨k,m,reserve,sep,count,keysOk⟩ := reserved s f root dst cs h
  have ok := close base border keysOk
  have movedRoot := ok.member ((exactReach border root).mpr .here)
  have patchStep : Flow.motion (machine s) (Reserve s f root dst cs k [] m)
      (.advance none (runAt s k f (.fill (moved m root) dst (rewriteCells m cs)))) := by
    let e : Flow.Move (machine s) := ⟨none,none,none,
        runAt s k f (.fill (moved m root) dst (rewriteCells m cs))⟩
    refine ⟨e,⟨0,?_⟩,?_,rfl,rfl⟩
    · change Flow.perform (machine s) k (step (f.resume.again (.reserve root dst cs [] m))) = _
      rw [issued,issue.eq_def]
      simp only [movedRoot,ok.materialized]
      rfl
    · intro a eq; contradiction
  have through := stepsTrans (stepsTrans search reserve) (.cons patchStep (.nil _))
  rcases fill s f k (moved m root) dst (rewriteCells m cs) with bad | done
  · exact .inl (bad.before through)
  exact .inr ⟨cs,k,m,border,ok,sep,count,reserve,stepsTrans through done⟩

end Production.Standard.Graph
