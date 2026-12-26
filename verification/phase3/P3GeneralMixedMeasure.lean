import P3GeneralMixedBoundary
import P3GeneralMixedSelection
import P3GeneralDebtCalls

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Agreement.Activation

def libraryAt (p : Program) (target : Callee) : Replay.Package :=
  ⟨p.lib.declarations.map Prod.snd,target⟩

def implementation (p : Program) (target : Callee) :=
  Replay.choose (libraryAt p target) target

def selectedUnit (p : Program) (u : Replay.UnitDef) (x : Stack.SiteOf) :=
  (∃ name, (name,u) ∈ p.lib.declarations) ∧
  u.sig.head.key = x.declaration ∧
  p.lib.project.table x.declaration = some (define u.sig (Replay.procedure u)).activate

theorem belongs {p} {x : Stack.SiteOf} {u} (hit : implementation p x.declaration = some u) :
    selectedUnit p u x := by
  obtain ⟨found,mem,key⟩ := Replay.chosen hit
  obtain ⟨⟨name,body⟩,inside,eq⟩ := List.mem_map.mp mem
  change body = u at eq
  subst body
  refine ⟨⟨name,inside⟩,key,?_⟩
  have atKey : p.lib.project.table x.declaration =
      (Linking.table (Replay.modules (libraryAt p x.declaration)) x.declaration).or
        (p.lib.additional x.declaration) := by
    simp [Library.project,Replay.modules,libraryAt,List.map_map,Function.comp_def]
  rw [atKey,Linking.table,found]
  rfl

variable {p : Program}

def measure (zs : List (Point p)) (i : Nat) : Option Replay.Sample := do
  let (q,e)::tail := zs.drop i | none
  let x ← invocation q
  let u ← implementation p x.declaration
  let (xs,t,ys) ← divide x ((q,e)::tail)
  guard (Replay.verify u.sig (actuals q) ((exitPack x.outer t).getD []))
  return ⟨x,u,observe (scope p u.sig x) x.id q t xs ys⟩

def calls (zs : List (Point p)) :=
  (List.range zs.length).filter fun i =>
    (zs[i]?.bind (fun z => invocation z.1)).isSome

def Recovered (p : Program) (rows : List Row) (z : Replay.Sample) : Prop :=
  selectedUnit p z.unit z.site ∧
  ∃ q t k xs ys,
    Agreement.Activation.Run (scope p z.unit.sig z.site) z.site.id q t k xs ys ∧
    Fits z.unit.sig (actuals (p := p) q) ((exitPack z.site.outer t).getD []) ∧
    z.frame = observe (scope p z.unit.sig z.site) z.site.id q t xs ys ∧
    xs ++ ys = rows

theorem measured {n code log i z} {j : Nat}
    (chosen : p.plans[j]? = some code)
    (ran : walk p n (beginAt p code) = some log)
    (hit : measure (positions p n (beginAt p code)) i = some z) :
    Recovered p ((log.events.map Prod.fst).drop i) z := by
  obtain ⟨same,last,path,_⟩ := indexedRun ran
  obtain ⟨mid,left,right⟩ := divided path i
  obtain ⟨_,start⟩ := reached chosen
  have arrives := reachable (segment left) start
  rw [← same,← List.map_drop]
  unfold measure at hit
  cases atCall : (positions p n (beginAt p code)).drop i with
  | nil => rw [atCall] at hit; contradiction
  | cons pair tail =>
    rw [atCall] at right hit
    obtain ⟨q,e⟩ := pair
    have midEq : mid = q := by cases right; rfl
    subst mid
    obtain ⟨x,entry,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,decl,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨xs,t,ys⟩,cut,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,types,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    obtain ⟨body,later,order⟩ := boundary (d := u.sig) right cut
    exact ⟨belongs decl,q,t,last,xs,ys,⟨⟨_,arrives⟩,entered entry,body,later⟩,
      Replay.fitted (by simpa [guard,failure] using types),rfl,order⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed
