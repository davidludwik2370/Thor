import MsTarget

namespace Practical.Memory.Bundle
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Publication

-- Generate each object together with its authority record, without
-- publishing any scratch heap entries that are absent from the result.
def gather {α β γ : Type} (left : α → Option β) (right : α → Option γ) :
    List α → Option (List β × List γ)
  | [] => some ([],[])
  | x::xs => do
    let a ← left x
    let b ← right x
    let (as',bs) ← gather left right xs
    return (a::as',b::bs)

theorem paired {α β γ : Type} (left : α → Option β) (right : α → Option γ) (items : List α) :
    gather left right items = (do
      let objects ← items.mapM left
      let owners ← items.mapM right
      return (objects,owners)) := by
  induction items with
  | nil => rfl
  | cons a xs ih =>
    rw [gather,ih,List.mapM_cons,List.mapM_cons]
    cases left a <;> cases right a <;> cases xs.mapM left <;> cases xs.mapM right <;> rfl

def publish (copy : Bool) (entry h : Heap) (s : Program.Store) (vs : List Value) :
    Option Proposal := do
  let roots ← results s
  let paths ← encodings s h roots
  let links := paths.zipIdx.map (send copy h.next)
  let values ← vs.zipIdx.mapM fun (v,i) => remap links (fun j => [i,j]) v
  let (objects,tickets) ← gather (fun l => do
      let raw ← cell h l.sent.original.base
      let patched ← remap links (fun j => j::l.path) raw
      return (l.sent.published.base,patched))
    (fun l => do return (l.sent.published.base,← l.sent.published.owner)) links
  let heap := {entry.shared with objects := objects ++ entry.shared.objects, owners := tickets ++ entry.shared.owners}
  return ⟨links,⟨heap,if copy then h.next+links.length else h.next⟩,values⟩

theorem installed (copy entry h s vs) : publish copy entry h s vs = Program.make copy entry h s vs := by
  simp only [publish,paired,Program.make,bind_assoc,pure_bind]

end Practical.Memory.Bundle
