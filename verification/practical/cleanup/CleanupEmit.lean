import CleanupMachine

namespace Practical.Cleanup.Program
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Standard.Flow Lifetime Order Publication

abbrev Occurrence := Publication.Path × Window

-- Follow saved field tickets, never a fresh ticket inferred from the
-- terminal heap. Every ancestor occupies a separate physical cell.
def collect (s : Store) (h : Heap) : Nat → List Ref → Publication.Path → Handle → Option (List Occurrence)
  | 0,_,_,_ => none
  | fuel+1,anc,p,v => do
    let w := v.window
    guard (v.epoch == w.owner && endable h w && !anc.contains w.base)
    let raw ← cell h w.base
    let nested ← raw.references.zipIdx.mapM fun ((off,r),i) => do
      let saved ← s.edges.lookup (w.base,off)
      guard (saved.window.base == r)
      collect s h fuel (w.base::anc) (i::p) saved
    return (p,w)::nested.flatten

def encodings (s : Store) (h : Heap) (xs : List Result) : Option (List Occurrence) := do
  let all ← xs.zipIdx.mapM fun (x,i) => match x with
    | .scalar _ => some []
    | .allocation v => collect s h h.shared.objects.length [] [i,0] v
  return all.flatten

def send (copy : Bool) (n : Nat) (item : Occurrence × Nat) : Link :=
  let ((p,w),i) := item
  let dst := if copy then {w with base := {w.base with generation := n+i}} else w
  ⟨p,⟨w,dst⟩⟩

def remap (ls : Links) (idx : Nat → Publication.Path) (v : Value) : Option Value := do
  let refs ← v.references.zipIdx.mapM fun ((off,_),j) => do
    let l ← ls.find? (fun l => l.path == idx j)
    return (off,l.sent.published.base)
  return {v with references := refs}

-- Rebuild the caller from its original objects plus the chosen
-- occurrences. This removes the unreturned anonymous scratch cells.
def make (copy : Bool) (entry h : Heap) (s : Store) (vs : List Value) : Option Proposal := do
  let roots ← results s
  let xs ← encodings s h roots
  let ls := xs.zipIdx.map (send copy h.next)
  let values ← vs.zipIdx.mapM fun (v,i) => remap ls (fun j => [i,j]) v
  let fresh ← ls.mapM fun l => do
    let v ← cell h l.sent.original.base
    let body ← remap ls (fun j => j::l.path) v
    return (l.sent.published.base,body)
  let tickets ← ls.mapM fun l => do
    let t ← l.sent.published.owner
    return (l.sent.published.base,t)
  let shared := {entry.shared with
    objects := fresh ++ entry.shared.objects
    owners := tickets ++ entry.shared.owners}
  return ⟨ls,⟨shared,if copy then h.next + ls.length else h.next⟩,values⟩

def plan (entry : Heap) (copy : Bool) : Review.Plan machine where
  labels := labels
  fork := fork
  covers := complete
  output q vs := make copy entry q.1 (show State from q.2).data vs

def beginAt (h : Heap) (s : Store) (c : Cmd) : Config machine :=
  (h,show State from ⟨.run [c] [] [],s,[]⟩)

def validates (h : Heap) (s : Store) (copy : Bool) (n : Nat) (c : Cmd) : Bool :=
  Review.check (plan h copy) h n (beginAt h s c) []

-- Any successful whole-program certificate now supplies the hypotheses
-- for the source model's named settlement theorem.
theorem activation {h s copy n c} (ok : validates h s copy n c) :
    Safety.Checked labels (fun q => q = beginAt h s c) (Review.produces (plan h copy)) :=
  Review.checked (p := plan h copy) (start := beginAt h s c) (fuel := n) ok

theorem beforeExit {h s copy n c log last} (ok : validates h s copy n c)
    (ran : Safety.Recorded labels (beginAt h s c) log last) {e} (hit : Tried machine last e) :
    (∀ a, e.access = some a → Vetting.legal last.1 a) ∧
      ∀ a ∈ resolve last e, a.current last.1 :=
  Review.attempted (p := plan h copy) (start := beginAt h s c) ok ran hit

theorem keep (n p w i) : (send false n ((p,w),i)).sent.published = w := rfl

theorem independent (n p q x y i j) (ne : i ≠ j) :
    ¬sameAllocation (send true n ((p,x),i)).sent.published.base
      (send true n ((q,y),j)).sent.published.base :=
  fun eq => ne (Nat.add_left_cancel eq.2)

end Practical.Cleanup.Program
