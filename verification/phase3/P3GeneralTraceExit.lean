import P3GeneralTraceDebts

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Agreement Agreement.Activation
set_option autoImplicit false

variable {p : Project Datum}

abbrev Config (p : Project Datum) := Flow.Config p.machine

-- The caller's continuation starts at the return marker. The marker
-- is still on the stack when the outputs are read.
def splitExit (outer : Nat) :
    List (Point p) → Option (List Row × Config p × List Row)
  | [] => none
  | (q,e)::tail => do
    if (Stack.exiting (α := Datum) outer q.2).isSome then
      return ([],q,((q,e)::tail).map fun z => (event p z).1)
    let (xs,t,ys) ← splitExit outer tail
    return (row (paths p) q e::xs,t,ys)

theorem segment {zs} {q k : Config p} (ran : Steps p q zs k) :
    Segment (paths p) q (zs.map fun z => (event p z).1) k := by
  simpa [labels,List.map_map,Function.comp_def] using Safety.segment (extracted ran)

variable {x : Stack.SiteOf} {d : Profile} {q t k : Config p} {zs} {xs ys : List Row}

theorem firstExit (ran : Steps p q zs k)
    (cut : splitExit (p := p) x.outer zs = some (xs,t,ys)) :
    Until (paths p) (fun u => (view p d x).returned u = some x.id) q xs t ∧
      Segment (paths p) t ys k ∧
      xs ++ ys = zs.map (fun z => (event p z).1) := by
  induction ran generalizing xs with
  | done => contradiction
  | @next q e rest last next legal tail ih =>
    rw [splitExit] at cut
    split at cut
    · rename_i hit
      cases cut
      obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp hit
      exact ⟨.stop (by simp [view,Stack.scope,ok]),segment (.next next legal tail),rfl⟩
    · rename_i miss
      obtain ⟨⟨a,b,c⟩,restCut,cut⟩ := Option.bind_eq_some_iff.mp cut
      cases cut
      obtain ⟨steps,later,same⟩ := ih restCut
      have no : Stack.exiting (α := Datum) x.outer q.2 = none := by simpa using miss
      refine ⟨.step (by simp [view,Stack.scope,no]) next legal steps,later,?_⟩
      simp only [List.cons_append,List.map_cons,same]
      rfl

def identify (q : Config p) : Option Stack.SiteOf :=
  match (show State Datum from q.2) with
  | ⟨.call key site _,stack,n⟩ => some ⟨key,⟨site,n⟩,Stack.depth stack⟩
  | _ => none

theorem begins (found : identify (p := p) q = some x) :
    (view p d x).entered q = some x.id := by
  rcases q with ⟨h,st⟩
  change State Datum at st
  rcases st with ⟨current,fs,n⟩
  cases current <;> try contradiction
  cases found
  simp [view,Stack.scope,Stack.start]

theorem activation {pkg : Package} {fuel receipt i tail e}
    {zs : List (Point (project pkg))} {q t : Config (project pkg)}
    (whole : history pkg fuel = some receipt)
    (trace : walk (project pkg) fuel (beginAt pkg) = some (zs,receipt.answer))
    (atCall : zs.drop i = (q,e)::tail) (found : identify (p := project pkg) q = some x)
    (cut : splitExit (p := project pkg) x.outer ((q,e)::tail) = some (xs,t,ys)) :
    ∃ last, Activation.Run (view (project pkg) d x) x.id q t last xs ys ∧
      xs ++ ys = (receipt.events.drop i).map Prod.fst := by
  obtain ⟨zs',_,computed,events,_,_,_,_,_⟩ := historyOf whole
  rw [computed] at trace
  cases trace
  obtain ⟨_,last,steps,_⟩ := walked computed
  obtain ⟨mid,left,right⟩ := splitAt steps i
  rw [atCall] at right
  have eq : mid = q := by cases right; rfl
  subst mid
  obtain ⟨front,back,same⟩ := firstExit (x := x) (d := d) right cut
  refine ⟨last,⟨⟨_,reachable (segment left) (.start (reached pkg))⟩,
    begins found,front,back⟩,?_⟩
  rw [events,← List.map_drop,atCall,List.map_map]
  exact same

end Production.Standard.General.History.SourcePlace.Calls.Replay
