import P3GeneralRowCallBinding

namespace Production.Standard.General.History.Origins.Storage.Source
open PartC (Site)
open Contracts.Rows Contracts.Rows.Caller
set_option autoImplicit false

def choose (hs : Helpers) (a : Call) (site src dst : Site) (w : Window) : Option Instance := do
  let [x] := hs.filterMap (fun h => bind a site src dst w h.2) | none
  return x

theorem chose {hs a site src dst w x} (ok : choose hs a site src dst w = some x) :
    ∃ h ∈ hs, bind a site src dst w h.2 = some x := by
  unfold choose at ok
  split at ok <;> try contradiction
  rename_i _ eq
  cases ok
  have m : x ∈ hs.filterMap (fun h => bind a site src dst w h.2) := by simp [eq]
  exact List.mem_filterMap.mp m

structure Delivery where
  call : Call
  selected : Instance

def link (program : Program) (depth : Nat) (code : List Op) (entry : Row × Origins.Names) :
    Option (List Delivery) := do
  let some (.transfer w) := entry.1.op | return []
  let [(dst,_)] := entry.2 | none
  let [a] := entry.1.routes | none
  let site ← entry.1.site
  let some i ← subscript code site a.localSlot dst | return []
  let src := a.localSlot.declared.1
  guard (a = direct src w [])
  let application ← caller program.body code depth site src dst i
  let x ← choose program.helpers application site src dst w
  return [⟨application,x⟩]

theorem linked {program depth code r dst next w a p i xs}
    (ok : link program depth code (r,[(dst,next)]) = some xs)
    (move : r.op = some (.transfer w)) (route : r.routes = [a]) (whereAt : r.site = some p)
    (idx : subscript code p a.localSlot dst = some (some i)) :
    ∃ app x, xs = [⟨app,x⟩] ∧ a = direct a.localSlot.declared.1 w [] ∧
      caller program.body code depth p a.localSlot.declared.1 dst i = some app ∧
      choose program.helpers app p a.localSlot.declared.1 dst w = some x := by
  unfold link at ok
  simp only [move,route,whereAt] at ok
  obtain ⟨_,same,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases same
  obtain ⟨_,pick,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [idx] at pick
  cases pick
  obtain ⟨_,good,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨app,fromCaller,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact ⟨app,x,rfl,by simpa [guard,failure] using good,fromCaller,body⟩

end Production.Standard.General.History.Origins.Storage.Source
