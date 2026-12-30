import CleanupInvariant
import CleanupRows
import StorageOperations
import P3GeneralFormatDelivery

namespace Practical.Cleanup.Values
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Flow Lifetime Spec
open Practical.Storage
set_option autoImplicit false
variable {m : Machine} {p : Review.Plan m} {q k : Config m}
  {xs : Safety.Trace} {n : Nat}

-- A read of the original temporary, even as the last operand of a larger
-- expression, requires every preceding step to preserve that generation.
theorem operand (pass : Review.check p q.1 n q []) (fresh : Fresh q.1)
    (ran : Safety.Recorded p.labels q xs k) {a : AccessPath} (before : active q.1 a)
    {e} (tried : Tried m k e) (route : a ∈ p.labels.paths k e)
    {i len} (read : e.access = some (.read a.allocation i len)) (fit : i+len ≤ a.allocation.size) :
    a.read k.1 i len ∧ History.preserved a.allocation.base (xs.map Prod.fst) := by
  obtain ⟨allowed,current⟩ := Review.attempted pass ran tried
  have used := And.intro (current a route) (allowed _ read)
  exact ⟨used,(Trace.captured (Safety.segment ran) fresh before fit (fun _ _ _ => false)).1.mp used⟩

theorem repeated {ctx s count k out} {k' : Config m}
    (legal : Operators.repetition ctx s count k = some out)
    (slots : Nat) (fits : k.toNat < 2^slots)
    (ran : Safety.Recorded p.labels q xs k') (fresh : Fresh q.1)
    {temp : AccessPath} (before : active q.1 temp) (len : s.bytes.length = temp.allocation.size)
    (kept : History.preserved temp.allocation.base (xs.map Prod.fst)) :
    temp.read k'.1 0 s.bytes.length ∧ ThorValues.allowed true Constants.limit s.bytes.length k ∧
    scaled s.bytes.length k.toNat Constants.limit = some out.bytes.length ∧
    Practical.Expr.emit slots k.toNat s.bytes [] = out.bytes := by
  have fit : 0+s.bytes.length ≤ temp.allocation.size := by simp [len]
  exact ⟨(Trace.captured (Safety.segment ran) fresh before fit (fun _ _ _ => false)).1.mpr kept,
         Operations.repetition legal slots fits⟩

open Publication

-- The allocating path for strings and pointer-free numeric backing.
-- Reconstruct the published bytes from the actual callee image.
theorem bytes {entry h vs ds c} (pass : accepts entry h vs ds c) {l} (sent : l ∈ c.links)
    {data} (raw : Formatting.Delivery.owned h data (some l.sent.original)) :
    Formatting.Delivery.published entry c.caller data (some l.sent.published) := by
  have good := ready pass
  obtain ⟨x,y,hx,hy,eq⟩ := bodies (good.deep l sent)
  obtain ⟨own,z,hz,same,noRefs,size⟩ := raw
  obtain ⟨fresh,out⟩ := good.paid.outside _ (List.mem_map_of_mem (f := Link.sent) sent)
  unfold cell at hx hy
  rw [Storage.root_eq own,hz] at hx
  rw [Storage.root_eq out] at hy
  cases Option.some.inj hx
  obtain ⟨_,bits,links⟩ := Publication.preserved eq
  rw [noRefs] at links
  have nil : y.references = [] := by
    generalize y.references = ys at links ⊢
    cases links
    rfl
  refine ⟨⟨out,y,hy,bits.symm.trans same,nil,size⟩,?_⟩
  intro w eq
  rw [← Option.some.inj eq]
  exact fresh

-- An internal generation that was not published has neither payload nor
-- ticket left in the caller, even if scratch survived up to the return.
theorem scratchGone {entry h vs ds c} (pass : accepts entry h vs ds c)
    (r : Ref) (new : entry.next ≤ r.generation)
    (absent : ∀ path, ¬ Safety.At c.caller c.results path r) :
    r ∉ c.caller.shared.objects.map Prod.fst ∧ r ∉ c.caller.shared.owners.map Prod.fst := by
  have away : ¬(r ∈ c.caller.shared.objects.map Prod.fst ∨ r ∈ c.caller.shared.owners.map Prod.fst) := by
    intro present
    obtain ⟨path,hit⟩ := survivor pass new present
    exact absent path hit
  exact not_or.mp away

end Practical.Cleanup.Values
