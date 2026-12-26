import P3GeneralProductHistory

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

open Agreement Agreement.Activation
variable {p : Program} {x : Stack.SiteOf} {d : Ports} {q t k : Config p}
  {zs : List (Point p)} {xs ys : List Row}

theorem boundary (ran : Replay.Steps (project p) q zs k)
    (cut : Replay.splitExit (p := project p) x.outer zs = some (xs,t,ys)) :
    Until (paths (project p)) (fun u => (scope p d x).returned u = some x.id) q xs t ∧
      Segment (paths (project p)) t ys k ∧
      xs ++ ys = zs.map (fun z => (Replay.event (project p) z).1) := by
  induction ran generalizing xs with
  | done => contradiction
  | @next q e rest last next legal tail ih =>
    rw [Replay.splitExit] at cut
    split at cut
    · rename_i hit
      cases cut
      obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp hit
      exact ⟨.stop (by simp [scope,Stack.scope,ok]),Replay.segment (.next next legal tail),rfl⟩
    · rename_i miss
      obtain ⟨⟨a,b,c⟩,restCut,cut⟩ := Option.bind_eq_some_iff.mp cut
      cases cut
      obtain ⟨steps,later,same⟩ := ih restCut
      have no : Stack.exiting (α := Datum) x.outer q.2 = none := by simpa using miss
      refine ⟨.step (by simp [scope,Stack.scope,no]) next legal steps,later,?_⟩
      simp only [List.cons_append,List.map_cons,same]
      rfl

theorem entrance (hit : Replay.identify (p := project p) q = some x) :
    (scope p d x).entered q = some x.id := by
  rcases q with ⟨h,st⟩
  change State Datum at st
  rcases st with ⟨current,fs,n⟩
  cases current <;> try contradiction
  cases hit
  simp [scope,Stack.scope,Stack.start]

def Recovered (p : Program) (rows : List Row) (z : Visit) : Prop :=
  choose p z.site.declaration = some z.unit ∧
  ∃ q t k xs ys vs locals outs,
    Activation.Run (scope p z.unit.ports z.site) z.site.id q t k xs ys ∧
    Stack.exiting (α := Datum) z.site.outer t.2 = some vs ∧
    frameAt z.unit.ports z.site.id.serial (Stack.args (α := Datum) q.2.current) = some locals ∧
    placed z.unit.ports.outputs vs = some outs ∧
    z.frame = observe (scope p z.unit.ports z.site) z.site.id q t xs ys ∧ xs ++ ys = rows

theorem measured {n a i z}
    (ran : Replay.walk (project p) n (beginAt p) = some (zs,a))
    (hit : measure p zs i = some z) :
    Recovered p ((zs.drop i).map (fun w => (Replay.event (project p) w).1)) z := by
  obtain ⟨_,last,steps,_⟩ := Replay.walked ran
  obtain ⟨mid,left,right⟩ := Replay.splitAt steps i
  unfold measure at hit
  cases atCall : zs.drop i with
  | nil => rw [atCall] at hit; contradiction
  | cons pair tail =>
    rw [atCall] at right hit
    obtain ⟨q,e⟩ := pair
    have midEq : mid = q := by cases right; rfl
    subst mid
    obtain ⟨site,entry,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,decl,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨xs,t,ys⟩,cut,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨vs,exitAtSite,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨locals,actual,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨outs,output,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    obtain ⟨first,after,order⟩ := boundary (x := site) (d := u.ports) right cut
    exact ⟨decl,q,t,last,xs,ys,vs,locals,outs,⟨⟨_,reachable (Replay.segment left) (.start (reached p))⟩,entrance entry,first,after⟩,
      exitAtSite,actual,output,rfl,order⟩

end Production.Standard.General.History.SourcePlace.Calls.Products
