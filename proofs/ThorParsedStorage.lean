import ThorParsedAllocation
/- Storage at the parsed boundary. No initial heap, layout table,
   generation oracle or assumed promotion plan. -/
namespace ThorParsedStorage
open ThorParsedFrame (frames Frame)
open ThorParsedHost (interpret cold)
open ThorParsedHeap (series)
open ThorParsedAllocation (valid initial material)
open ThorPermitOwners
open ThorStorage (promote flatten roots)
open ThorStageMaterial (Output)
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

abbrev Index := List Frame × ThorStageSchedule.Stream

def prepare (native : Bool) (img : ThorFrontDiscovery.Image) (root : String)
    (flags : ThorFrontFiles.Flags) (fuel limit : Nat) (o : ThorParsedJobs.Settings)
    (h : ThorParsedHost.History) : Option Index := do
  let layouts ← frames native img root flags fuel limit
  let work ← interpret native img root flags fuel limit o h
  return (layouts,work)

theorem same (img root flags fuel limit o h) :
    prepare true img root flags fuel limit o h =
      prepare false img root flags fuel limit o cold := by
  simp only [prepare,ThorParsedFrame.project,ThorParsedHost.program]

theorem constructor {img root flags fuel limit o h xs vs site value s}
    (ok : prepare true img root flags fuel limit o h = some (xs,vs))
    (ready : (site,ThorStageExecute.Result.ready (.constructor value)) ∈ vs)
    (live : valid s) :
    ∃ data t, material true s value = some (data,t) ∧ material false s value = some (data,t) ∧
      valid t ∧ t.issued.length = s.issued.length + ThorStageSnapshot.count value.shape ∧
      ∀ i row, (ThorStageMaterial.build value.shape value.data s.issued.length).blocks[i]? = some row →
        ThorParsedAllocation.memory t (s.issued.length+i) = some row ∧ (s.issued.length+i) ∉ s.issued := by
  obtain ⟨_,_,jobs⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp jobs
  cases eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,_,_,e,_⟩ := ThorParsedMaterial.available done ready
  have fits : value.valid := by
    unfold ThorStageMaterial.emit at e
    split at e <;> try contradiction
    rename_i good
    split at e
    · split at e <;> cases e
    · split at e <;> cases e
      simpa using good
  obtain ⟨data,t,a,b,inv,len,all⟩ := ThorParsedAllocation.backing live fits
  exact ⟨data,t,b,a,inv,len,all⟩

def returned (native : Bool) (s : State) (r : Returned) (first : Nat) := do
  let (vs,t) ← collect s r
  guard (paid s vs)
  let tree ← if native then unpack s (untag r) else some t
  return promote (fun _ => true) tree first

theorem exit {ops s r vs t} (ran : series false {} ops = some s)
    (out : collect s r = some (vs,t)) (done : paid s vs) (first) :
    series true {} ops = some s ∧
    ∃ layout, returned true s r first = some layout ∧ returned false s r first = some layout ∧
      flatten layout = t ∧ detached layout ∧ (roots layout).Nodup ∧
      (roots layout).length = vs.length := by
  obtain ⟨same,inv⟩ := ThorParsedHeap.sequence initial.1 ran
  obtain ⟨shape,eq,sep,unique,len,_⟩ := promotion inv out done first
  refine ⟨same,promote (fun _ => true) t first,?_,?_,eq,sep,unique,len⟩ <;>
    simp [returned,guard,out,done,untagged inv shape]

theorem notOwner (s v children rest first native) :
    returned native s (.node (.borrow v) children rest) first = none := by
  simp [returned,collect,current]

theorem destroyed (s v alias w) (same : alias.slot = v.slot) :
    usable (remove s v) alias w = false := expired s v alias w same
end ThorParsedStorage
