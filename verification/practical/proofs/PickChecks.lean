import PickQuery
import GenChecks

namespace Practical.Pick.Checks
open PartC Production.Standard.General Spec Application
open Practical.Generic.Checks
set_option autoImplicit false

def right : Callable.Header :=
  {hd with key := (mark 3,[]),outputs := [⟨int,none⟩,⟨.native "bool",some ("done",mark 5)⟩]}

def ranked (a : Selection.Input) (cost : Nat) : Selection.Input :=
  {a with group := {a.group with
    declaration := fun _ => a.group.declaration hd.key
    scheme := fun _ => a.group.scheme hd.key
    native := fun k => ⟨[.actual (if k.1 == mark 3 then cost else 0)],0⟩}}

theorem distance (a : Selection.Input) :
    Selection.best (ranked a 1) [right,hd] = [hd] ∧
    Selection.best (ranked a 1) [hd,right] = [hd] ∧
    Selection.best (ranked a 0) [hd,right] = [hd,right] ∧
    Selection.best (ranked a 0) [] = [] := by
  simp [Selection.best,ranked,Source.Sequence.Fold.Ranking.score,
    Source.Sequence.Fold.Ranking.total,Source.Sequence.Fold.Ranking.Grade.points,
    Source.Sequence.Fold.Ranking.weight,right,hd,mark]

theorem named_query :
    query right.outputs = some (.aggregate "struct" [("v0",int),("done",.native "bool")]) ∧
    query right.outputs ≠ query right.outputs.reverse ∧ query hd.outputs = none := by
  refine ⟨rfl,?_,rfl⟩
  intro same
  have bad : "v0" = "done" := by
    change some (Ground.aggregate _ ((_ , _)::_)) = some (Ground.aggregate _ ((_,_)::_)) at same
    injection same with eq
    injection eq with _ list
    injection list with x
    exact congrArg Prod.fst x
  contradiction

def facts : Selection.ConstantsAt :=
  ⟨fun _ p => if p == mark 0 then some (.constantBool false) else none,
    fun _ p => if p == mark 1 then some int else some (.native "bool"),
    fun _ _ => none,fun _ =>
    ⟨fun _ _ _ => false,fun b => ⟨"",[if b then 1 else 0],[]⟩,
      fun vs => vs.head?.any (fun x => x.bits == [1]),by intro b; cases b <;> rfl⟩⟩

theorem constraint :
    let env : Conditions.Env := ⟨[],[],hd.key⟩
    Selection.allowed facts env [.nativeBool (mark 2)] = none ∧
    Selection.allowed facts env [.nativeBool (mark 0),.nativeBool (mark 2)] = some false ∧
    Selection.allowed facts env [.types true (mark 1) [mark 2]] = some true ∧
    Selection.allowed facts env [.types false (mark 1) [mark 2]] = some false := by
  simp [Selection.allowed,Selection.holds,facts,mark,Collection.constraint,int]

end Practical.Pick.Checks
