import P3GeneralMixedPositions

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

open Agreement.Activation

variable {p : Program}

def stateAt (q : Place p) : Option (State Datum) :=
  match (show Mode from q.2) with
  | .active _ st => some st
  | _ => none

def invocation (q : Place p) : Option Stack.SiteOf :=
  (stateAt q).bind fun st => Replay.identify (p := p.lib.project) (q.1,st)

def actuals (q : Place p) : List Datum :=
  ((stateAt q).map fun st => Stack.args st.current).getD []

def exitPack (depth : Nat) (q : Place p) : Option (List Datum) :=
  (stateAt q).bind (Stack.exiting depth)

def scope (p : Program) (d : Profile) (x : Stack.SiteOf) : Scope (machine p) where
  paths := routes p
  starts := Flow.Entry (machine p)
  entered q := (stateAt (p := p) q).bind (Stack.start x)
  returned q := (exitPack x.outer q).map (fun _ => x.id)
  inputs q _ := (incoming d x.id.serial (actuals q)).getD []
  outputs t := outgoing d ((exitPack x.outer t).getD [])
  flag t := (exitPack x.outer t).bind (outcome d)

-- A return at a different depth belongs to another activation. A
-- return from a subsequent invocation cannot fill an earlier gap.
def divide (x : Stack.SiteOf) :
    List (Point p) → Option (List Row × Place p × List Row)
  | [] => none
  | (q,e)::tail => do
    guard (stateAt q).isSome
    if (exitPack x.outer q).isSome then
      return ([],q,((q,e)::tail).map (projectRow p))
    let (xs,t,ys) ← divide x tail
    return (row (routes p) q e::xs,t,ys)

variable {d : Profile} {x : Stack.SiteOf} {q t k : Place p} {zs xs ys}

theorem entered (found : invocation q = some x) :
    (scope p d x).entered q = some x.id := by
  obtain ⟨st,yes,hit⟩ := Option.bind_eq_some_iff.mp found
  have atEntry := Replay.begins (p := p.lib.project) (q := (q.1,st)) (d := d) hit
  change (stateAt q).bind (Stack.start x) = _
  rw [yes]
  exact atEntry

theorem boundary (ran : Chain p q zs k) (cut : divide x zs = some (xs,t,ys)) :
    Until (routes p) (fun u => (scope p d x).returned u = some x.id) q xs t ∧
      Segment (routes p) t ys k ∧ xs ++ ys = zs.map (projectRow p) := by
  induction ran generalizing xs with
  | nil => contradiction
  | @cons q e rest last tried legal tail ih =>
    rw [divide] at cut
    obtain ⟨_,_,cut⟩ := Option.bind_eq_some_iff.mp cut
    split at cut
    · rename_i hit
      cases cut
      obtain ⟨v,ok⟩ := Option.isSome_iff_exists.mp hit
      exact ⟨.stop (by simp [scope,ok]),segment (.cons tried legal tail),rfl⟩
    · rename_i miss
      obtain ⟨⟨a,b,c⟩,suffix,cut⟩ := Option.bind_eq_some_iff.mp cut
      cases cut
      obtain ⟨steps,later,same⟩ := ih suffix
      have no : exitPack x.outer q = none := by simpa using miss
      refine ⟨.step (by simp [scope,no]) tried legal steps,later,?_⟩
      simp only [List.cons_append,List.map_cons,same]
      rfl

end Production.Standard.General.History.SourcePlace.Calls.Mixed
