import ThorParsedCalls

/- Closing a callback through actual origins. Never admit a formal just
   because it has a matching type. Follow the selected formal position
   through each applicable caller. Cyclic chains with no finite
   derivation have no certificate here. -/
namespace ThorParsedClosed
open ThorParsedGraph (Entry)
open ThorFrontFlow (summary fetch Origin)
open ThorFrontApply (Use)
open ThorFrontExpr (Indirect)
open ThorFrontCatalog (World)
open ThorParsedMandatory (fixed)
open ThorFrontFiles (Location)
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def callers (es : List Entry) (k : ThorFrontApply.Key) :=
  es.flatMap fun e => e.2.1.uses.filterMap fun u =>
    if ThorFrontApply.next e.1 u == k then some (e,u) else none

def passed (limit : Nat) (w : World) (callee : Entry) (slot : Location) (src : Entry × Use) :
    Option (List Origin) := do
  guard (slot.1 == callee.1.proc.1)
  let b ← w.bodies.find? (·.start == callee.1.proc)
  let ((_,field),i) ← b.fields.zipIdx.find? (·.1.1 == slot.2)
  guard ((b.handlers.lookup field.name).isSome)
  let u := src.2
  let [g] := u.winner.groups.filter (fun x => x.field.name == field.name) | none
  -- FrontExpr records direct arguments by formal index even for a
  -- permuted named call. Indirect sites retain written order.
  guard (g.given.length == 1 || (g.given.isEmpty && b.captures.any fun lit =>
    field.mode == .fallback lit.handler.site))
  let s ← summary limit src.1.2.1.flow
  let os := fetch s (.argument u.call.pos i)
  guard (!os.isEmpty)
  return os

def accepts (limit : Nat) (w : World) (es : List Entry) (fnFlag : Bool) :
    Nat → Entry → Origin → Bool
  | 0,_,_ => false
  | _+1,_,.fixed k => es.any fun e => e.1.proc == k &&
    (!fnFlag || e.2.2.origin.overlays.contains (.syntaxForm .overlay "PureFunction"))
  | d+1,e,.formal slot =>
    let sources := callers es e.1
    !sources.isEmpty && sources.all fun src =>
      (passed limit w e slot src).any fun os => !os.isEmpty && os.all (accepts limit w es fnFlag d src.1)

def all (limit : Nat) (w : World) (es : List Entry) (e : Entry) :=
  (summary limit e.2.1.flow).any fun s => e.2.1.via.all fun v =>
    let os := fetch s (.call v.observed.callSite)
    !os.isEmpty && os.all (accepts limit w es v.handler.pureFn (es.length+1) e)

theorem incoming {limit w es pureFn d e slot}
    (ok : accepts limit w es pureFn (d+1) e (.formal slot)) :
    callers es e.1 ≠ [] ∧ ∀ caller ∈ es, ∀ u ∈ caller.2.1.uses,
      ThorFrontApply.next caller.1 u = e.1 →
      ∃ os, passed limit w e slot (caller,u) = some os ∧ os ≠ [] ∧
        ∀ x ∈ os, accepts limit w es pureFn d caller x := by
  have yes := Bool.and_eq_true_iff.mp ok
  refine ⟨by simpa using yes.1,?_⟩
  intro caller mem u hit eq
  have m : (caller,u) ∈ callers es e.1 :=
    List.mem_flatMap.mpr ⟨_,mem,List.mem_filterMap.mpr ⟨u,hit,by simp [eq]⟩⟩
  have c := List.all_eq_true.mp yes.2 _ m
  simp only [Option.any_eq_true,Bool.and_eq_true] at c
  obtain ⟨os,p,ne,each⟩ := c
  exact ⟨os,p,by simpa using ne,List.all_eq_true.mp each⟩

theorem reaches {limit w es e v exit xs o} (ok : all limit w es e)
    (useSite : v ∈ e.2.1.via) (run : ThorFrontFlow.Runs e.2.1.flow [] exit xs)
    (normal : exit = .normal ∨ exit = .done)
    (reaches : (.call v.observed.callSite,o) ∈ xs) :
    accepts limit w es v.handler.pureFn (es.length+1) e o := by
  simp only [all,Option.any_eq_true] at ok
  obtain ⟨s,h,r⟩ := ok
  have each := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp r v useSite)
  exact List.all_eq_true.mp each.2 o
    (ThorFrontFlow.member.mpr (ThorFrontFlow.covered h run normal reaches))

end ThorParsedClosed
