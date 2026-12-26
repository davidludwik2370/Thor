import P3GeneralTraceRowHeader

namespace Production.Standard.General.History.SourcePlace.Calls.Rows
open PartC Control Lifetime Resolved.Core Resolved.Core.Transfer.Lists Origins.Storage Origins.Storage.Growth
set_option autoImplicit false

variable {r : Row} {old fresh : Window} {xs : List Window} {v out : Value}

-- Even a correct receipt and a current row ticket cannot grant access
-- through the old list cell once the list allocation has been replaced.
theorem retired (move : Resize r old fresh xs v out) (dst : Site) (i t : Nat)
    (receipt : Transfer.Receipt) :
    backing r.after (frozen dst old i t) receipt = none := by
  cases hit : backing r.after (frozen dst old i t) receipt with
  | none => rfl
  | some got =>
    obtain ⟨raw,read,_⟩ := Option.bind_eq_some_iff.mp hit
    have present := (Transfer.Binding.atEntry.mp read).2.2.1
    let key := Production.origin (descriptor (frozen dst old i t)).part.base
    have mem : (key,raw) ∈ r.after.shared.objects := by
      change r.after.shared.objects.lookup key = some raw at present
      obtain ⟨l,tail,eq,_⟩ := List.lookup_eq_some_iff.mp present
      rw [eq]
      simp
    exact (move.expired key ⟨rfl,rfl⟩ ⟨_,mem,rfl,rfl⟩).elim

theorem relocated (move : Resize r old fresh xs v out) (dst : Site)
    {i : Nat} {w} (rowAt : xs[i]? = some w) :
    readAt r.after dst old i w = none ∧
      ∃ a b, readAt r.before dst old i w = some a ∧
        readAt r.after dst fresh i w = some b ∧
        a = b ∧ a.current r.after ∧ a.allocation.base = w.base ∧
        a.epoch = w.owner ∧ a.allocation.owner = none ∧
        a.path = [.backing,.item i,.backing] := by
  obtain ⟨a,left,_,path,epoch,_,base,_,owner,_,first⟩ := obtained move.before rowAt dst
  obtain ⟨b,right,_,_,_,live,_,_,_,_,second⟩ := obtained move.after rowAt dst
  have same := first.trans second.symm
  refine ⟨?_,a,b,left,right,same,same.symm ▸ live,base,epoch,owner,path⟩
  cases answer : readAt r.after dst old i w with
  | none => rfl
  | some data =>
    obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp answer
    obtain ⟨u,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,via,_⟩ := Option.bind_eq_some_iff.mp rest
    rw [retired move] at via
    contradiction

end Production.Standard.General.History.SourcePlace.Calls.Rows
